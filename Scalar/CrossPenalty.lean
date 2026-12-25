import Scalar.PenaltyGrowth
import Scalar.PenaltyPolynomial

/-! A penalty on a scaled lattice for a *unique* natural tuple.
One coordinate stores the time, another fixes the scale π. The constant
L is an independent coordinate when estimating polynomial growth. -/
noncomputable section
namespace Scalar.Cross
open Real Penalty

abbrev Slots (ι : Type) := Option (Option ι)
abbrev Space (ι : Type) := Option (Slots ι)

variable {ι : Type} [Fintype ι]
def pack (L : ℕ) (x : Slots ι → ℝ) : Space ι → ℝ
  | none => L
  | some i => x i

def point (a : ℕ) (k : ι → ℕ) : Slots ι → ℝ
  | none => π * a
  | some i => lattice k i

def index (L e : ℕ) (k : ι → ℕ) := L + e + ∑ i, k i ^ 2

def clock (e : ℕ) (X : Space ι → ℝ) : ℝ :=
  X (some none) * X (some (some none)) -
    ((X none + e) * X (some (some none))^2 + ∑ i, X (some (some (some i)))^2)

def base (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Space ι → ℝ) : ℝ :=
  (2 * (X (some (some none)) - 3))^2 + (2 * clock e X)^2 +
  (2 * F e (fun i => X (some (some i))))^2

def steep (ι : Type) [Fintype ι] := 100 * (Fintype.card ι + 1)
def gate (K : ℕ) (v : ℝ) := 8 * (1 + Real.exp (K * (v + 1)))⁻¹

def score (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Space ι → ℝ) : ℝ :=
  base F e X + ∑ i, gate (steep ι) (X (some (some (some i))))

theorem base_ring {F : ℕ → (Option ι → ℝ) → ℝ} (hF : SineRing F) :
    SineRing (base F) := by
  have hc : SineRing (clock (ι := ι)) :=
    ((SineRing.coord _).mul (.coord _)).sub
      ((((SineRing.coord _).add .param).mul ((SineRing.coord _).pow 2)).add
        (SineRing.sum (F := fun i _ (x : Space ι → ℝ) => x (some (some (some i)))^2)
          Finset.univ fun i _ => (SineRing.coord _).pow 2))
  have h₂ : SineRing (fun _ (_ : Space ι → ℝ) => 2) := by simpa using SineRing.natCast 2
  have h₃ : SineRing (fun _ (_ : Space ι → ℝ) => 3) := by simpa using SineRing.natCast 3
  exact (((h₂.mul ((SineRing.coord _).sub h₃)).pow 2).add ((h₂.mul hc).pow 2)).add
    ((h₂.mul (hF.subst (g := fun i _ X => X (some (some i))) fun i => .coord _)).pow 2)

theorem gate_pos (K : ℕ) (v : ℝ) : 0 < gate K v := by unfold gate; positivity

theorem gate_diff (K : ℕ) : Differentiable ℝ (gate K) := by
  unfold gate
  have hp : ∀ x : ℝ, 1 + Real.exp (K * (x + 1)) ≠ 0 := by intro; positivity
  fun_prop (disch := exact hp _)

theorem gate_lip (K : ℕ) (v w : ℝ) :
    |gate K v - gate K w| ≤ (8 * K) * |v-w| := by
  have h (x : ℝ) : ‖deriv (gate K) x‖ ≤ 8 * (K:ℝ) := by
    have h₁ := (((hasDerivAt_id' x).add_const 1).const_mul (K:ℝ)).exp
    have h₂ := ((h₁.const_add 1).inv (by positivity)).const_mul (8:ℝ)
    unfold gate
    erw [h₂.deriv, Real.norm_eq_abs]
    simp only [mul_one, abs_mul, abs_neg, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K), abs_of_pos (by norm_num : (0:ℝ) < 8),
      abs_of_nonneg (sq_nonneg (1 + exp (K * (x + 1))))]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hx := Real.exp_pos (K * (x+1))
    have hb := mul_le_mul_of_nonneg_left
      (show Real.exp (K * (x+1)) ≤ (1 + Real.exp (K * (x+1)))^2 by nlinarith)
      (show 0 ≤ 8 * (K:ℝ) by positivity)
    linarith
  simpa [Real.norm_eq_abs] using
    (convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ => gate_diff K x)
      (fun x _ => h x) (Set.mem_univ w) (Set.mem_univ v))

theorem score_lip {F : ℕ → (Option ι → ℝ) → ℝ} (hF : SineRing F) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, PolyLip (score F) C d := by
  obtain ⟨C,hc,d,h⟩ := (base_ring hF).polynomial_lipschitz
  let K := 8 * (steep ι : ℝ)
  refine ⟨C + (Fintype.card ι : ℝ)*K, by dsimp [K]; positivity, d, ?_⟩
  intro e X Y
  simp only [score, add_sub_add_comm, ← Finset.sum_sub_distrib]
  apply (abs_add_le _ _).trans
  rw [add_mul, add_mul]
  refine add_le_add (h e X Y) ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, K * ‖X-Y‖ := by
      apply Finset.sum_le_sum
      intro i _
      refine (gate_lip _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (X-Y) (some (some (some i)))
    _ = (Fintype.card ι : ℝ) * K * ‖X-Y‖ := by simp [mul_assoc]
    _ ≤ _ := by
      have hb : 1 ≤ 1 + (e:ℝ) + ‖X‖ + ‖Y‖ := by
        linarith [norm_nonneg X, norm_nonneg Y, Nat.cast_nonneg (α := ℝ) e]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by dsimp [K]; positivity)
        (one_le_pow₀ hb)) (by positivity)


variable {F : ℕ → (Option ι → ℝ) → ℝ} {e L a : ℕ} {x : Slots ι → ℝ}

theorem nonneg (F : ℕ → (Option ι → ℝ) → ℝ) (e : ℕ) (X : Space ι → ℝ) :
    0 ≤ score F e X :=
  add_nonneg (by unfold base; positivity)
    (Finset.sum_nonneg fun _ _ => (gate_pos _ _).le)

theorem small (h : score F e (pack L x) ≤ 3) :
    2 ≤ x (some none) ∧ x (some none) ≤ 4 ∧
    |clock e (pack L x)| ≤ 1 ∧ |F e (fun i => x (some i))| < 1 ∧
    (∀ i, -1 ≤ x (some (some i))) := by
  let s (i : ι) := gate (steep ι) (x (some (some i)))
  let z := x (some none)
  let c := clock e (pack L x)
  let f := F e (fun i => x (some i))
  change (2 * (z-3))^2 + (2*c)^2 + (2*f)^2 + ∑ i, s i ≤ 3 at h
  have hs : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => (gate_pos _ _).le
  have hb : (z-3)^2 < 1 ∧ c^2 < 1 ∧ f^2 < 1 := by
    have hz := sq_nonneg (z-3)
    have hc := sq_nonneg c
    have hf := sq_nonneg f
    constructor
    · linarith
    constructor <;> linarith
  change 2 ≤ z ∧ z ≤ 4 ∧ |c| ≤ 1 ∧ |f| < 1 ∧ _
  refine ⟨by nlinarith [hb.1], by nlinarith [hb.1], abs_le.mpr ?_, abs_lt.mpr ?_, ?_⟩
  · constructor <;> nlinarith [hb.2.1]
  · constructor <;> nlinarith [hb.2.2]
  intro i
  have hi : s i ≤ ∑ j, s j :=
    Finset.single_le_sum (f := s) (fun i _ => (gate_pos _ _).le) (Finset.mem_univ i)
  have hi' : s i ≤ 3 := by linarith [sq_nonneg (2 * (z-3)), sq_nonneg (2*c), sq_nonneg (2*f)]
  by_contra! hn
  have harg : (steep ι : ℝ) * (x (some (some i)) + 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have hu := Real.exp_le_one_iff.mpr harg
  unfold s gate at hi'
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hi'
  linarith


theorem box (hL : 100 ≤ (L:ℝ)) (h : score F e (pack L x) ≤ 3) :
    (L:ℝ) + e ≤ x none ∧ ∀ i, |x i| ≤ x none := by
  obtain ⟨hz,hz',hc,-,-⟩ := small h
  let z := x (some none)
  let t := x none
  let S := ∑ i : ι, x (some (some i)) ^ 2
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h₁ := (abs_le.mp hc).1
  change -1 ≤ t*z - (((L:ℝ)+e)*z^2 + S) at h₁
  have h₂ : 100 ≤ (L:ℝ) + e := by linarith [Nat.cast_nonneg (α := ℝ) e]
  have h₃ : (L:ℝ)+e ≤ t := by
    have : z + 1 ≤ z^2 := by change 2 ≤ z at hz; nlinarith
    nlinarith only [h₁, hs, mul_le_mul_of_nonneg_left this
      (show 0 ≤ (L:ℝ)+e by positivity), h₂, show 0 < z by exact lt_of_lt_of_le (by norm_num) hz]
  have ht : 100 ≤ t := h₂.trans h₃
  refine ⟨h₃,?_⟩
  rintro (_|(_|i))
  · exact le_of_eq (abs_of_pos (by change 0 < t; linarith))
  · rw [abs_le]; change -t ≤ z ∧ z ≤ t; change 2 ≤ z at hz; change z ≤ 4 at hz'
    constructor <;> linarith
  · have hi : x (some (some i)) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun j => x (some (some j))^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    have : S ≤ 4*t+1 := by
      change z ≤ 4 at hz'
      nlinarith only [h₁, mul_le_mul_of_nonneg_left hz' (show 0 ≤ t by linarith),
        show 0 ≤ ((L:ℝ)+e)*z^2 by positivity]
    apply abs_le_of_sq_le_sq _ (by change 0 ≤ t; linarith)
    change _ ≤ t^2
    nlinarith

theorem clock_point (L e a : ℕ) (k : ι → ℕ) :
    clock e (pack L (point a k)) = π^2 * ((a:ℝ) - index L e k) := by
  simp only [clock, pack, point, Penalty.lattice, index, Nat.cast_add, Nat.cast_sum, Nat.cast_pow,
    mul_pow, ← Finset.mul_sum]
  ring

theorem recover {k : ι → ℕ} (h : score F e (pack L (point a k)) ≤ 3) :
    a = index L e k ∧ |F e (lattice k)| < 1 := by
  obtain ⟨-,-,hc,hf,-⟩ := small h
  refine ⟨?_,hf⟩
  rw [clock_point,abs_mul,abs_of_pos (by positivity : 0 < π^2)] at hc
  have h₁ : |(a:ℝ) - index L e k| < 1 := by
    by_contra! hn
    nlinarith [one_le_mul_of_one_le_of_one_le (show 1 ≤ π^2 by nlinarith [pi_gt_three]) hn,
      le_mul_of_one_le_right (sq_nonneg π) hn, pi_gt_three]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h₁
  have h₃ : a < index L e k + 1 := by exact_mod_cast (show (a:ℝ) < index L e k + 1 by linarith)
  have h₄ : index L e k < a + 1 := by exact_mod_cast (show (index L e k:ℝ) < a + 1 by linarith)
  omega

theorem low_point {k : ι → ℕ} (h : F e (lattice k) = 0) (L : ℕ) :
    score F e (pack L (point (index L e k) k)) ≤ 1/4 := by
  let K := steep ι
  have hb : (K:ℝ) = 100 * ((Fintype.card ι:ℝ) + 1) := by simp [K, steep]
  have hk : (0:ℝ) < K := by rw [hb]; positivity
  have hg : ∑ i, gate K (π * k i) ≤ 1/10 := by
    calc
      _ ≤ ∑ _i : ι, 8 / (K:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [gate, ← div_eq_mul_inv]
        have : (K:ℝ) ≤ 1 + exp (K * (π * k i + 1)) := by
          linarith [Real.add_one_le_exp ((K:ℝ) * (π * k i + 1)),
            show 0 ≤ (K:ℝ) * (π * k i) by positivity]
        gcongr
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hk]
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  unfold score base
  rw [clock_point, sub_self, mul_zero]
  change (2 * (π-3))^2 + (2 * 0)^2 + (2 * F e (lattice k))^2 +
    ∑ i, gate K (π * k i) ≤ 1/4
  rw [h]
  nlinarith [pi_gt_three, pi_lt_d2]

end Scalar.Cross
