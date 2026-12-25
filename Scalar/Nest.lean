import Mathlib

/-!
# Nested sine coordinates

Each inverse branch is centered at a prescribed zero of sine. Composing
the branches backwards gives an initial value depending continuously on
the scale parameter. A fixed point makes the initial value equal to that
parameter.
-/

noncomputable section
namespace Scalar.Nest

open Real Set

/-- Successive coordinates of the nested sine curve, starting at the parameter. -/
def step (D : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | i+1 => fun t => t^D * sin (step D i t)

theorem continuous_step (D i : ℕ) : Continuous (step D i) := by
  induction i with
  | zero => exact continuous_id
  | succ i ih => rw [step]; fun_prop

theorem small_sin {x : ℝ} (h : |x| ≤ π / 2) : |x| ≤ 2 * |sin x| := by
  have h₁ : 1 / 2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_le_four])
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)).trans (mul_abs_le_abs_sin h)
  linarith

private theorem sin_dist {x a : ℝ} (ha : sin a = 0) (h : |x - a| ≤ π / 2) :
    |x - a| ≤ 2 * |sin x| := by
  have hd := small_sin h
  rw [sin_sub, ha, mul_zero, sub_zero, abs_mul] at hd
  exact hd.trans (by nlinarith [abs_cos_le_one a, abs_nonneg (sin x)])

theorem sin_close {x a : ℝ} (ha : sin a = 0) (h : |x - a| ≤ 1) :
    |x - a| ≤ 2 * |sin x| :=
  sin_dist ha (h.trans (by linarith [pi_gt_three]))

theorem round_sin (x : ℝ) : ∃ n : ℤ, |x - (n : ℝ)*π| ≤ 2 * |sin x| := by
  refine ⟨round (x / π), sin_dist (sin_int_mul_pi _) ?_⟩
  have hr := abs_sub_round (x / π)
  rw [← div_mul_cancel₀ x pi_ne_zero]
  simp only [mul_div_cancel_right₀ _ pi_ne_zero]
  rw [← sub_mul, abs_mul, abs_of_pos pi_pos]
  exact (mul_le_mul_of_nonneg_right hr pi_pos.le).trans_eq (by ring)

private theorem branch {D : ℕ} {t x y : ℝ} (ht : 0 < t) (hs : sin x = 0)
    (hy : 4 * |y| ≤ t^D) :
    let p := x + arcsin (cos x * y / t^D)
    |p - x| ≤ 1/2 ∧ t^D * sin p = y := by
  have htd : 0 < t^D := by positivity
  have hq : |cos x * y / t^D| ≤ 1/4 := by
    rw [abs_div, abs_of_pos htd, abs_mul, div_le_iff₀ htd]
    nlinarith [abs_nonneg y, abs_cos_le_one x]
  have ha := sin_arcsin' (show cos x * y / t^D ∈ Icc (-1 : ℝ) 1 from
    abs_le.mp (hq.trans (by norm_num)))
  constructor
  · rw [add_sub_cancel_left]
    have hb := small_sin (abs_le.mpr (arcsin_mem_Icc (cos x * y / t^D)))
    rw [ha] at hb
    linarith
  · have hc : cos x ^ 2 = 1 := by rw [cos_sq', hs]; norm_num
    rw [sin_add, hs, zero_mul, zero_add, ha]
    field_simp
    linear_combination y * hc

private theorem large_power {D : ℕ} (hD : 5 ≤ D) {T t : ℝ}
    (hT : 100 ≤ T) (ht : T - 1/2 ≤ t) : 4 * (T + 1/2) ≤ t^D := by
  have h1 : 1 ≤ t := by linarith
  exact le_trans (show 4 * (T + 1/2) ≤ t^2 by nlinarith [sq_nonneg (t - 10)])
    (pow_le_pow_right₀ h1 (by omega))

/-- Solve in reverse order, before imposing the initial condition. -/
private theorem inverse_chain {D : ℕ} (hD : 5 ≤ D) (m : ℕ)
    {T : ℝ} (hT : 100 ≤ T) (X : ℕ → ℝ)
    (hs : ∀ i < m, sin (X i) = 0) (hb : ∀ i < m, |X i| ≤ T) :
    let I := Icc (T - 1/2) (T + 1/2)
    ∃ y : ℕ → ℝ → ℝ, ContinuousOn (y 0) I ∧
      (∀ t ∈ I, y m t = 0) ∧
      ∀ i < m, ∀ t ∈ I, |y i t - X i| ≤ 1/2 ∧ y (i+1) t = t^D * sin (y i t) := by
  induction m generalizing X with
  | zero =>
    exact ⟨fun _ _ => 0, continuousOn_const, fun _ _ => rfl, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨y, hc, hz, hy⟩ := ih (fun i => X (i+1))
      (fun i hi => hs (i+1) (by omega)) (fun i hi => hb (i+1) (by omega))
    let F (t : ℝ) := X 0 + arcsin (cos (X 0) * y 0 t / t^D)
    let Y (i : ℕ) : ℝ → ℝ := Nat.casesOn i F y
    refine ⟨Y, ?_, hz, ?_⟩
    · change ContinuousOn F _
      unfold F
      refine continuousOn_const.add (continuous_arcsin.comp_continuousOn ?_)
      apply (continuousOn_const.mul hc).div (by fun_prop)
      intro t ht
      exact pow_ne_zero _ (show t ≠ 0 by linarith [ht.1])
    intro i hi t ht
    cases i with
    | zero =>
      have ht₀ : 0 < t := by linarith [ht.1]
      have hbound : |y 0 t| ≤ T + 1/2 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [hz t ht, abs_zero]; linarith
        · have h := (hy 0 hm t ht).1
          have h1 := hb 1 (by omega)
          linarith [abs_sub_abs_le_abs_sub (y 0 t) (X 1)]
      have h := branch ht₀ (hs 0 hi)
        ((mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 4)).trans
          (large_power hD hT ht.1))
      exact ⟨h.1, h.2.symm⟩
    | succ i => exact hy i (by omega) t ht

/-- Every finite list of zeros of sine in the prescribed range is hit
within a half unit in each coordinate, with last output exactly zero. -/
theorem hit {D m : ℕ} (hD : 5 ≤ D) (hm : 0 < m) (X : ℕ → ℝ) (hT : 100 ≤ X 0)
    (hs : ∀ i < m, sin (X i) = 0) (hb : ∀ i < m, |X i| ≤ X 0) :
    ∃ t, (∀ i < m, |step D i t - X i| ≤ 1/2) ∧ step D m t = 0 := by
  obtain ⟨y, hc, hz, hy⟩ := inverse_chain hD m hT X hs hb
  let l := X 0 - 1/2
  let r := X 0 + 1/2
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  have hl := (abs_le.mp (hy 0 hm l ⟨le_rfl, hlr⟩).1).1
  have hr := (abs_le.mp (hy 0 hm r ⟨hlr, le_rfl⟩).1).2
  have hzero : (0:ℝ) ∈ Icc (y 0 r - r) (y 0 l - l) := by
    dsimp [l, r] at *
    constructor <;> linarith
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc' hlr
    (f := fun t => y 0 t - t) (hc.sub continuousOn_id) hzero
  have heq (i : ℕ) (hi : i ≤ m) : step D i t = y i t := by
    induction i with
    | zero => exact (sub_eq_zero.mp ht').symm
    | succ i ih =>
      change t^D * sin (step D i t) = _
      rw [ih (by omega), (hy i (by omega) t ht).2]
  refine ⟨t, fun i hi => ?_, (heq m le_rfl).trans (hz t ht)⟩
  rw [heq i hi.le]
  exact (hy i hi t ht).1

end Scalar.Nest
