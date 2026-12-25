import Scalar.RecurrenceJoint

/-!
# Rational certificates of angular coverage

The grid samples a cube of side eight, containing a full turn in every
coordinate. The witnesses permit extra displacement by one mesh width.
-/

noncomputable section
namespace Scalar.Tail
open Filter Real Numeric Set
open scoped Topology

def mesh (N : ℕ) : ℝ := ((N:ℝ) + 1)⁻¹

def grid (N : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.range (8 * (N+1))).flatMap fun i => (grid N n).map (i :: ·)

theorem mem_grid {N n : ℕ} {l : List ℕ} :
    l ∈ grid N n ↔ l.length = n ∧ ∀ i ∈ l, i < 8 * (N+1) := by
  induction n generalizing l with
  | zero => simp [grid]; grind
  | succ n ih =>
    cases l <;> simp [grid,List.mem_flatMap,ih]; grind

def lower (Z : RBox) (j : ℕ) := val (Z.getD j (natQ 0,natQ 0)).1
def upper (Z : RBox) (j : ℕ) := val (Z.getD j (natQ 0,natQ 0)).2

theorem box_iff {n : ℕ} {z : Vec n} {Z : RBox} :
    inBox (List.ofFn z) Z ↔
      Z.length = n ∧ ∀ j : Fin n, lower Z j.val < z j ∧ z j < upper Z j.val := by
  rw [inBox,List.forall₂_iff_get]
  constructor
  · rintro ⟨he,h⟩
    rw [List.length_ofFn] at he
    refine ⟨he.symm,fun j => ?_⟩
    have hj : j.val < Z.length := by rw [← he]; exact j.isLt
    simpa [lower,upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj] using
      h j.val (by simp) hj
  · rintro ⟨he,h⟩
    refine ⟨by rw [List.length_ofFn,he],fun j hj hj' => ?_⟩
    simpa [lower,upper,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'] using
      h ⟨j,by omega⟩

def cell (N : ℕ) (l : List ℕ) (j : ℕ) := (l.getD j 0 : ℝ) * mesh N
def clearance (H ε ρ : QCode) (N : ℕ) := val ε * val H + val ρ + mesh N

def Hit (Z : RBox) (p : List QCode) (H ε ρ : QCode) (N : ℕ)
    (l : List ℕ) (τ : QCode) (j : ℕ) (m : ℤ) : Prop :=
  let y := cell N l j + val τ * val (p.getD j (natQ 0)) - 2 * π * m
  lower Z j + clearance H ε ρ N < y ∧ y + clearance H ε ρ N < upper Z j

def GridCover (n : ℕ) (Z : RBox) (p : List QCode) (H ε ρ : QCode) (N : ℕ) : Prop :=
  Z.length = n ∧ ∀ l ∈ grid N n, ∃ τ : QCode, 0 < val τ ∧ val τ < val H ∧
    ∀ j ∈ List.range n, ∃ m : ℤ, Hit Z p H ε ρ N l τ j m

private theorem nearest (x : ℝ) (N : ℕ) :
    ∃ i : ℕ, i < 8*(N+1) ∧ ∃ k : ℤ, |x - 2*π*k - i * mesh N| ≤ mesh N := by
  let k := ⌊x/(2*π)⌋
  let y := x - 2*π*k
  have hπ : 0 < 2*π := by positivity
  have hn : 0 ≤ y := by
    have h : (k:ℝ) ≤ x/(2*π) := Int.floor_le _
    unfold y
    linarith [(le_div_iff₀ hπ).mp h]
  have hm : y < 8 := by
    have h : x/(2*π) < (k:ℝ)+1 := Int.lt_floor_add_one _
    unfold y
    linarith [(div_lt_iff₀ hπ).mp h,Real.pi_lt_four]
  let i := ⌊y * ((N:ℝ)+1)⌋₊
  have hi : (i:ℝ) ≤ y * ((N:ℝ)+1) := Nat.floor_le (by positivity)
  have hi' : y * ((N:ℝ)+1) < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hN : 0 < (N:ℝ) + 1 := by positivity
  have hbound := hi.trans_lt (mul_lt_mul_of_pos_right hm hN)
  refine ⟨i,by exact_mod_cast hbound,k,?_⟩
  change |y - (i:ℝ)*((N:ℝ)+1)⁻¹| ≤ ((N:ℝ)+1)⁻¹
  rw [← div_eq_mul_inv,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN).mpr hi))]
  rw [sub_le_iff_le_add,← one_div,← add_div,le_div_iff₀ hN,add_comm (1:ℝ)]
  exact hi'.le

theorem GridCover.angular {n : ℕ} {Z : RBox} {p : List QCode} {H ε ρ : QCode} {N : ℕ}
    (hc : GridCover n Z p H ε ρ N) :
    AngularCover Z (center n p) (val H) (val ε) (val ρ) := by
  intro x
  choose i hi k hk using fun j => nearest (x j) N
  let l := List.ofFn i
  have hl : l ∈ grid N n := by
    refine mem_grid.mpr ⟨List.length_ofFn,fun u hu => ?_⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hu
    exact hi j
  obtain ⟨τ,hτ,hτ',ht⟩ := hc.2 l hl
  choose m hm using fun j : Fin n => ht j.val (List.mem_range.mpr j.isLt)
  refine ⟨val τ,⟨hτ,hτ'.le⟩,m+k,fun y hy => box_iff.mpr ⟨hc.1,fun j => ?_⟩⟩
  have he : cell N l j.val = (i j : ℝ) * mesh N := by
    simp [cell,l,List.getD_eq_getElem?_getD]
  have h1 := hm j
  simp only [Hit,he,clearance] at h1
  rw [dist_eq_norm] at hy
  have h2 := (norm_le_pi_norm _ j).trans hy
  simp only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    center,period,Int.cast_add] at h2
  obtain ⟨h₁,h₂⟩ := abs_le.mp h2
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hk j)
  constructor <;> linarith

end Scalar.Tail
