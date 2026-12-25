import Scalar.Nest

/-!
# Expansion along an inverse branch

On a common branch, changes of earlier coordinates are small compared
with the change of the last one. The estimate includes the effect of
varying the scale parameter itself.
-/

noncomputable section
namespace Scalar.Nest

open Real Filter

private theorem pow_diff {v w : ℝ} (hv : 0 ≤ v) (hw : |w| ≤ 2 * v) (D : ℕ) :
    v * |v^D - w^D| ≤ 3^D * v^D * |v - w| := by
  induction D with
  | zero => simp
  | succ D ih =>
    calc
      _ = v * |v^D * (v - w) + (v^D-w^D) * w| := by
        rw [pow_succ v, pow_succ w]
        ring_nf
      _ ≤ v * (|v^D * (v-w)| + |(v^D-w^D) * w|) := by
        gcongr; exact abs_add_le _ _
      _ = 1 * v^(D+1) * |v-w| + v * |v^D-w^D| * |w| := by
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hv, pow_succ]
        ring
      _ ≤ 3^D * v^(D+1) * |v-w| + (3^D * v^D * |v-w|) * (2*v) := by
        have h₁ : (1 : ℝ) ≤ 3^D := one_le_pow₀ (by norm_num)
        gcongr
      _ = _ := by rw [pow_succ 3, pow_succ v]; ring

private theorem sin_diff {a b : ℝ} (hd : |a-b| ≤ 1) (ha : |sin a| ≤ 1/4) :
    |a-b| ≤ 4 * |sin a - sin b| := by
  have h := small_sin (hd.trans (by linarith [pi_gt_three]))
  have hcos := Real.abs_cos_sub_cos_le b a
  rw [abs_sub_comm b a] at hcos
  have hs : |sin (a-b)| ≤ |sin a-sin b| + 1/4 * |a-b| := by
    calc
      _ = |(sin a - sin b) * cos a + sin a * (cos b - cos a)| := by
        rw [sin_sub]; ring_nf
      _ ≤ |(sin a - sin b) * cos a| + |sin a * (cos b - cos a)| := abs_add_le _ _
      _ ≤ |sin a - sin b| * 1 + 1/4 * |a-b| := by
        rw [abs_mul, abs_mul]
        have hc := abs_cos_le_one a
        gcongr
      _ = _ := by ring
  linarith

private theorem scale_diff {D : ℕ} {v w : ℝ}
    (hv : 100 ≤ v) (hD : 8 * 3^D ≤ v) (hd : |v-w| ≤ 2) :
    |v^D - w^D| ≤ v^D / 8 * |v-w| := by
  have hv₀ : 0 < v := by linarith
  have hw : |w| ≤ 2 * v := by
    have h := abs_sub_abs_le_abs_sub w v
    rw [abs_sub_comm w v, abs_of_pos hv₀] at h
    linarith
  apply le_of_mul_le_mul_left _ hv₀
  calc
    _ ≤ 3^D * v^D * |v-w| := pow_diff hv₀.le hw D
    _ ≤ v/8 * v^D * |v-w| := by
      have : 3^D ≤ v/8 := by linarith
      gcongr
    _ = _ := by ring

private theorem scale_step {D : ℕ} {v w a b : ℝ}
    (hv : 100 ≤ v) (hD : 5 ≤ D) (hp : |v^D - w^D| ≤ v^D / 8 * |v-w|)
    (hab : |a-b| ≤ 1) (ha : |v^D * sin a| ≤ 10*v) (hl : |v-w| ≤ |a-b|) :
    v^D * |a-b| ≤ 8 * |v^D * sin a - w^D * sin b| := by
  have hv₀ : 0 < v := by linarith
  have hvp : 0 < v^D := by positivity
  have hsa : |sin a| ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hvp
    rw [abs_mul, abs_of_pos hvp] at ha
    have hsq : v^2 ≤ v^D := pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  have hsd := mul_le_mul_of_nonneg_left (sin_diff hab hsa) hvp.le
  have hs : v^D * |sin a - sin b| ≤ |v^D * sin a - w^D * sin b| + v^D/8 * |a-b| := by
    calc
      _ = |(v^D * sin a - w^D * sin b) + (w^D - v^D) * sin b| := by
        conv_lhs => lhs; rw [← abs_of_pos hvp]
        rw [← abs_mul]
        ring_nf
      _ ≤ |v^D * sin a - w^D * sin b| + |(w^D - v^D) * sin b| := abs_add_le _ _
      _ ≤ |v^D * sin a - w^D * sin b| + (v^D/8 * |a-b|) * 1 := by
        rw [abs_mul, abs_sub_comm (w^D) (v^D)]
        have hab' := hp.trans (mul_le_mul_of_nonneg_left hl (show 0 ≤ v^D / 8 by positivity))
        have hs' := abs_sin_le_one b
        gcongr
      _ = _ := by ring
  linarith

/-- The last coordinate expands distances by at least a factor of
`v^D / 8` relative to each earlier coordinate on a common branch. -/
theorem expand {D : ℕ} (hD : 5 ≤ D) :
    ∀ᶠ v : ℝ in atTop, ∀ (w : ℝ) (m : ℕ), |v - w| ≤ 2 →
      (∀ i < m, |step D i v - step D i w| ≤ 1) →
      (∀ i ≤ m, |step D i v| ≤ 10*v) →
      ∀ i < m, |step D i v - step D i w| ≤ 8 / v^D * |step D m v - step D m w| := by
  filter_upwards [eventually_ge_atTop (100:ℝ), eventually_ge_atTop (8 * 3^D : ℝ)]
    with v hv hpow
  intro w m hd hs hb
  have hp := scale_diff hv hpow hd
  have hvp : 8 ≤ v^D := by
    calc
      _ ≤ v^1 := by rw [pow_one]; linarith
      _ ≤ v^D := pow_le_pow_right₀ (by linarith) (by omega)
  let d (i : ℕ) := |step D i v - step D i w|
  have h (n : ℕ) (hn : n ≤ m) :
      |v-w| ≤ d n ∧ ∀ i < n, v^D * d i ≤ 8 * d n := by
    induction n with
    | zero => exact ⟨le_rfl, fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨hn₀, hn₁⟩ := ih (by omega)
      have hstep : v^D * d n ≤ 8 * d (n+1) :=
        scale_step hv hD hp (hs n hn) (hb (n+1) hn) hn₀
      have hn₂ : d n ≤ d (n+1) := by
        have hdn : 0 ≤ d n := abs_nonneg _
        linarith [mul_le_mul_of_nonneg_right hvp hdn]
      refine ⟨hn₀.trans hn₂, fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hlt
      · exact hstep
      · exact (hn₁ i hlt).trans (by gcongr)
  intro i hi
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < v^D), mul_comm]
  exact (h m le_rfl).2 i hi

end Scalar.Nest
