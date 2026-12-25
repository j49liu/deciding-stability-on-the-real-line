import Scalar.CurveApprox
import Scalar.PenaltyData
import Scalar.Ring

/-!
# Controlling the zeros of a single real expression

The curve construction for Theorem 5.1 in *Deciding stability on the real line*.
The scale uses a free integer multiplier. This allows a fixed factor comparison
of nearby polynomial bounds in place of an asymptotic ratio estimate.
-/

noncomputable section
namespace Scalar

open Set Real

theorem finite_zeros_of_analytic_bounded {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f univ) (h0 : f 0 ≠ 0)
    {B : ℝ} (hb : ∀ t, f t = 0 → |t| ≤ B) : {t | f t = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc (a := -B) (b := B)) (fun t ht => abs_le.mp (hb t ht))
  have heq : f = fun _ => 0 := hf.eq_of_frequently_eq (fun _ _ => analyticAt_const)
    (accPt_iff_frequently_nhdsNE.mp hacc)
  exact h0 (congrFun heq 0)

namespace PenaltyData
variable {ι : Type} [Fintype ι] {U : ℕ → ℕ → Prop} {zidx : ι}

private def scale (M b e : ℕ) (X : ι → ℝ) : ℝ :=
  M * (1 + (e:ℝ) + ∑ i, X i ^ 2)^b

private theorem scale_pos {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ) (X : ι → ℝ) :
    0 < scale M b e X := by
  unfold scale
  positivity

private theorem norm_sq_le_sum_sq (Y : ι → ℝ) : ‖Y‖ ^ 2 ≤ ∑ i, Y i ^ 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (f := fun j => Y j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem compare_scale {X Y : ι → ℝ} (e : ℕ) (h : ‖Y-X‖ ≤ 1) :
    2 + (e:ℝ) + 2 * ‖X‖ + ‖X‖^2 ≤ 8 * (1 + (e:ℝ) + ∑ i, Y i ^ 2) := by
  have hXY : ‖X‖ ≤ ‖Y‖ + 1 := by
    have h' := norm_sub_norm_le X Y
    rw [norm_sub_rev] at h'
    linarith
  have hsq : ‖X‖^2 ≤ (‖Y‖ + 1)^2 := by gcongr
  nlinarith [norm_sq_le_sum_sq Y, sq_nonneg (‖X‖-1), sq_nonneg (‖Y‖-1),
    Nat.cast_nonneg (α := ℝ) e, sq_nonneg ‖Y‖]

/-- Choose a starting time depending on the witness, but a multiplier and
exponent independent of both the parameter and the witness. -/
private theorem sufficient_scale (p : PenaltyData U zidx) {C : ℝ} (hC : 1 ≤ C) :
    ∃ M b : ℕ, 0 < (M:ℝ) ∧ ∀ e n, U e n →
      ∃ (X : ι → ℝ) (T : ℝ), 1 ≤ T ∧ ‖X‖ ≤ T ∧ π * max 1 (n:ℝ) ≤ T ∧
        ∀ Y, ‖Y-X‖ ≤ C / T → p.H e Y ≤ 1/2 ∧ 2 * (T+C) ≤ scale M b e Y := by
  obtain ⟨B, hB, d, hBnd⟩ := p.hbound
  have hC₀ : 0 < C := by linarith
  let K := 1 + C + 4*B*C
  have hK : 1 ≤ K := by dsimp [K]; nlinarith
  have hK₀ : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (4 * K * 8^(d+1))
  refine ⟨M, d+1, lt_of_lt_of_le (by positivity) hM, ?_⟩
  intro e n hu
  obtain ⟨X, hx, hn⟩ := p.hlarge e n hu
  let A := 2 + (e:ℝ) + 2 * ‖X‖ + ‖X‖^2
  have he : 0 ≤ (e:ℝ) := by positivity
  have hx₀ := norm_nonneg X
  have hA : 1 ≤ A := by dsimp [A]; nlinarith
  have hA₀ : 0 < A := by linarith
  let T := K * A^(d+1)
  have hAT : A ≤ T :=
    calc
      A = 1 * A^1 := by simp
      _ ≤ K * A^(d+1) := by gcongr; omega
  have hT : 1 ≤ T := hA.trans hAT
  have hT₀ : 0 < T := by linarith
  have hCT : C ≤ T := calc
    C ≤ K := by dsimp [K]; nlinarith
    _ = K * 1 := by ring
    _ ≤ T := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) hK₀.le
  refine ⟨X, T, hT, le_trans ?_ hAT, hn.trans (le_trans ?_ hAT), ?_⟩
  · dsimp [A]; nlinarith
  · dsimp [A]; linarith
  intro Y hy
  have hy₁ : ‖Y-X‖ ≤ 1 := hy.trans ((div_le_one hT₀).2 hCT)
  have hY : 1 + (e:ℝ) + ‖Y‖ + ‖X‖ ≤ A := by
    dsimp [A]; nlinarith [norm_sub_norm_le Y X]
  constructor
  · have hdiff : |p.H e Y - p.H e X| ≤ 1/4 := calc
      _ ≤ _ := hBnd e Y X
      _ ≤ B * A^d * (C / T) := by gcongr
      _ = (B * A^d * C) / T := by ring
      _ ≤ 1/4 := by
        apply (div_le_iff₀ hT₀).2
        have hk : B * C ≤ K / 4 := by dsimp [K]; linarith
        calc
          _ = B * C * A^d := by ring
          _ ≤ (K/4) * A^(d+1) := by gcongr; omega
          _ = _ := by dsimp [T]; ring
    linarith [(le_abs_self _).trans hdiff]
  · let G := 1 + (e:ℝ) + ∑ i, Y i ^ 2
    have hG : A ≤ 8 * G := compare_scale e hy₁
    calc
      _ ≤ 4 * T := by linarith
      _ = 4 * K * A^(d+1) := by dsimp [T]; ring
      _ ≤ 4 * K * (8 * G)^(d+1) := by gcongr
      _ = 4 * K * 8^(d+1) * G^(d+1) := by rw [mul_pow]; ring
      _ ≤ scale M (d+1) e Y := mul_le_mul_of_nonneg_right hM (by dsimp [G]; positivity)

/-- Restrict the search along the trigonometric curve by penalizing elapsed
time. A small penalty can only outweigh this cost in a bounded range for
each discrete witness. -/
private def curve (p : PenaltyData U zidx) (k : ι → ℕ) (M b e : ℕ) (t : ℝ) : ℝ :=
  let Y := fun i => harmonic (k i) t
  t^2 + (p.H e Y - 1) * scale M b e Y ^ 2

private theorem curve_sine (p : PenaltyData U zidx) (hs : SineRing p.H)
    (k : ι → ℕ) (M b : ℕ) :
    SineRing (fun e (x : Unit → ℝ) => p.curve k M b e (x ())) := by
  let g := fun (i : ι) (_ : ℕ) (x : Unit → ℝ) => harmonic (k i) (x ())
  have hg : ∀ i, SineRing (g i) := fun i =>
    (SineRing.coord ()).mul (((SineRing.coord ()).pow (2 * k i + 1)).sin)
  have hsum := SineRing.sum (ι := Unit) (Finset.univ : Finset ι)
    (F := fun i e x => (g i e x)^2) (fun i _ => (hg i).pow 2)
  have hscl := (SineRing.natCast M).mul (((SineRing.one.add SineRing.param).add hsum).pow b)
  exact ((SineRing.coord ()).pow 2).add
    (((hs.subst hg).sub SineRing.one).mul (hscl.pow 2))

private theorem curve_even (p : PenaltyData U zidx) (k : ι → ℕ) (M b e : ℕ) (t : ℝ) :
    p.curve k M b e (-t) = p.curve k M b e t := by
  simp only [curve, harmonic_even, neg_sq]

private theorem curve_gt_sq (p : PenaltyData U zidx) (k : ι → ℕ)
    {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ) (t : ℝ)
    (h : 1 < p.H e (fun i => harmonic (k i) t)) :
    t^2 < p.curve k M b e t :=
  lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h) (sq_pos_of_pos (scale_pos hM b e _)))

private theorem curve_pos (p : PenaltyData U zidx) (k : ι → ℕ)
    {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ) (t : ℝ)
    (h : 1 < p.H e (fun i => harmonic (k i) t)) :
    0 < p.curve k M b e t :=
  (sq_nonneg _).trans_lt (p.curve_gt_sq k hM b e t h)

private theorem curve_finite (p : PenaltyData U zidx) (hs : SineRing p.H)
    (k : ι → ℕ) {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ)
    (hu : {n | U e n}.Finite) : {t | p.curve k M b e t = 0}.Finite := by
  have hana : AnalyticOnNhd ℝ (p.curve k M b e) univ := by
    intro t _
    have hdiag : AnalyticAt ℝ (fun s : ℝ => fun _ : Unit => s) t :=
      AnalyticAt.pi (f := fun _ => id) (fun _ => analyticAt_id)
    exact ((p.curve_sine hs k M b).analytic e (fun _ => t) (mem_univ _)).comp hdiag
  have h0 : 0 < p.curve k M b e 0 :=
    p.curve_pos k hM b e 0 (p.hzero e _ (by simp [harmonic]))
  obtain ⟨B, hB⟩ := p.hfinite e hu
  refine finite_zeros_of_analytic_bounded hana h0.ne'
    (B := (M:ℝ) * (1 + (e:ℝ) + ∑ _i : ι, B^2)^b) ?_
  intro t ht
  let Y := fun i => harmonic (k i) t
  have hy : p.H e Y ≤ 1 := by
    by_contra! hn
    exact (p.curve_pos k hM b e t hn).ne' ht
  have hY := hB Y hy
  have hcoord (i : ι) : Y i ^ 2 ≤ B^2 := by
    have : |Y i| ≤ B := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm Y i).trans hY
    exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
  have hscl : |t| ≤ scale M b e Y := by
    change t^2 + (p.H e Y - 1) * scale M b e Y ^ 2 = 0 at ht
    apply (sq_le_sq₀ (abs_nonneg _) (scale_pos hM b e Y).le).mp
    rw [sq_abs]
    linarith [mul_nonneg (p.hnonneg e Y) (sq_nonneg (scale M b e Y))]
  apply hscl.trans
  dsimp [scale]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => hcoord i))) b) hM.le

private theorem curve_root (p : PenaltyData U zidx) (hs : SineRing p.H)
    (k : ι → ℕ) {M : ℕ} (hM : 0 < (M:ℝ)) (b e : ℕ)
    {t : ℝ} (ht : 1 ≤ t) (hy : p.H e (fun i => harmonic (k i) t) ≤ 1/2)
    (hscl : 2 * t ≤ scale M b e (fun i => harmonic (k i) t)) :
    ∃ r, t ≤ r ∧ p.curve k M b e r = 0 := by
  let Y := fun i => harmonic (k i) t
  have hneg : p.curve k M b e t ≤ 0 := by
    have hsq : (2*t)^2 ≤ scale M b e Y ^ 2 :=
      pow_le_pow_left₀ (by linarith) hscl 2
    have hmul := mul_le_mul_of_nonneg_right
      (show p.H e Y - 1 ≤ -(1/2) by change p.H e Y ≤ 1/2 at hy; linarith)
      (sq_nonneg (scale M b e Y))
    change t^2 + (p.H e Y - 1) * scale M b e Y ^ 2 ≤ 0
    nlinarith
  obtain ⟨v, hv, heq⟩ := harmonic_interpolate ht
    (show |(0:ℝ)| ≤ t by rw [abs_zero]; linarith) (k zidx)
  have hpos : 0 < p.curve k M b e v :=
    p.curve_pos k hM b e v (p.hzero e _ heq)
  have hc : Continuous (p.curve k M b e) := by
    have hcont := ((p.curve_sine hs k M b).analytic e).continuousOn
    exact (continuousOn_univ.mp hcont).comp
      (show Continuous (fun s : ℝ => fun _ : Unit => s) by fun_prop)
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hv.1 hc.continuousOn
    (show 0 ∈ Icc (p.curve k M b e t) (p.curve k M b e v) from ⟨hneg, hpos.le⟩)
  exact ⟨r, hr.1, hz⟩

/-- The bounded-search construction of Theorem 5.1. Each accepted label
is witnessed by a zero at least as large as its prescribed scale. -/
theorem exists_curve_strong (p : PenaltyData U zidx) (hs : SineRing p.H) :
    ∃ Q : ℕ → ℝ → ℝ, SineRing (fun e (x : Unit → ℝ) => Q e (x ())) ∧
       (∀ e t, Q e (-t) = Q e t) ∧
       (∀ e, (∀ n, ¬U e n) → ∀ t, t^2 < Q e t) ∧
       (∀ e, (Set.Finite {n | U e n}) → Set.Finite {t | Q e t = 0}) ∧
       (∀ e n, U e n → ∃ t, Real.pi * max 1 (n:ℝ) ≤ t ∧ Q e t = 0) := by
  let k := fun i => (Fintype.equivFin ι i).val
  have hk : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin ι).injective
  obtain ⟨C, hC, hapo⟩ := approximate_harmonics k hk (Fintype.card ι)
    (fun i => (Fintype.equivFin ι i).isLt)
  obtain ⟨M, b, hM, hscale⟩ := p.sufficient_scale hC
  refine ⟨p.curve k M b, p.curve_sine hs k M b, p.curve_even k M b, ?_,
    p.curve_finite hs k hM b, ?_⟩
  · exact fun e hu t => p.curve_gt_sq k hM b e t (p.hempty e hu _)
  · intro e n hu
    obtain ⟨X, T, hT, hX, hn, h⟩ := hscale e n hu
    obtain ⟨t, ht, hy⟩ := hapo X T hT hX
    obtain ⟨h₁, h₂⟩ := h _ hy
    obtain ⟨r, hr, hz⟩ := p.curve_root hs k hM b e (hT.trans ht.1) h₁
      (le_trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) h₂)
    exact ⟨r, hn.trans (ht.1.trans hr), hz⟩

/-- A consequence of Theorem 5.1 retaining only positivity on empty sections. -/
theorem exists_curve (p : PenaltyData U zidx) (hs : SineRing p.H) :
    ∃ Q : ℕ → ℝ → ℝ, SineRing (fun e (x : Unit → ℝ) => Q e (x ())) ∧
       (∀ e t, Q e (-t) = Q e t) ∧
       (∀ e, (∀ n, ¬U e n) → ∀ t, 0 < Q e t) ∧
       (∀ e, (Set.Finite {n | U e n}) → Set.Finite {t | Q e t = 0}) ∧
       (∀ e n, U e n → ∃ t, Real.pi * max 1 (n:ℝ) ≤ t ∧ Q e t = 0) := by
  obtain ⟨Q, hQ, he, hp, hf, hl⟩ := p.exists_curve_strong hs
  exact ⟨Q, hQ, he, fun e hu t => (sq_nonneg t).trans_lt (hp e hu t), hf, hl⟩

end PenaltyData
end Scalar
