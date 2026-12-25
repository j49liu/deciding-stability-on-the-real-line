import Scalar.FiveBasic

/-!
# Smoothness of the correction to the common linear jet

A punctured exponential with exponent at most 1 - x⁻⁴ absorbs the
amplitudes obtained by differentiating the five-equilibrium formula.
-/
open Filter Topology Polynomial
open scoped ContDiff

namespace Scalar
noncomputable section
namespace FiveAmp
variable {f g : ℝ → ℝ}

theorem derivative (hf : FiveAmp f) :
    ∃ g, FiveAmp g ∧ ∀ x : ℝ, x ≠ 0 → HasDerivAt f (g x) x := by
  induction hf with
  | base h =>
    obtain ⟨_, hg, hd⟩ := h.derivative
    exact ⟨_, .base hg, hd⟩
  | add _ _ ih ik =>
    obtain ⟨_, hg, h⟩ := ih
    obtain ⟨_, hj, k⟩ := ik
    exact ⟨_, hg.add hj, fun x hx => (h x hx).add (k x hx)⟩
  | mul hf hg ih ik =>
    obtain ⟨_, ha, h⟩ := ih
    obtain ⟨_, hb, k⟩ := ik
    exact ⟨_, (ha.mul hg).add (hf.mul hb), fun x hx => (h x hx).mul (k x hx)⟩
  | sin hf ih =>
    obtain ⟨_, ha, h⟩ := ih
    exact ⟨_, hf.cos.mul ha, fun x hx => (h x hx).sin⟩
  | cos hf ih =>
    obtain ⟨_, ha, h⟩ := ih
    exact ⟨_, hf.sin.neg.mul ha, fun x hx => (h x hx).cos⟩
  | @logistic f hf ih =>
    obtain ⟨a, ha, h⟩ := ih
    refine ⟨_, ((hf.logistic.pow 2).sub hf.logistic).mul ha, fun x hx => ?_⟩
    have hd := ((h x hx).exp.const_add 1).inv (by dsimp; positivity)
    convert hd using 1
    have hn : 1 + Real.exp (f x) ≠ 0 := by positivity
    field_simp
    ring

theorem majorant (hf : FiveAmp f) :
    ∃ p : ℝ[X], ∀ x : ℝ, |x| ≤ 1 → |f x| ≤ p.eval ((x ^ 4)⁻¹) := by
  induction hf with
  | base h => exact h.majorant
  | add _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    refine ⟨p + q, fun x hx => ?_⟩
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hp x hx) (hq x hx))
  | mul _ _ ih ik =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := ik
    refine ⟨p * q, fun x hx => ?_⟩
    rw [eval_mul, abs_mul]
    exact mul_le_mul (hp x hx) (hq x hx) (abs_nonneg _) ((abs_nonneg _).trans (hp x hx))
  | sin _ _ => exact ⟨1, fun x _ => by rw [eval_one]; exact Real.abs_sin_le_one _⟩
  | cos _ _ => exact ⟨1, fun x _ => by rw [eval_one]; exact Real.abs_cos_le_one _⟩
  | @logistic f _ _ =>
    refine ⟨1, fun x _ => ?_⟩
    rw [eval_one, abs_of_pos (by positivity : 0 < (1 + Real.exp (f x))⁻¹)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)

end FiveAmp

def fiveDamp (g f : ℝ → ℝ) (x : ℝ) :=
  if x = 0 then 0 else f x * Real.exp (g x)

@[simp] theorem fiveDamp_zero (g f : ℝ → ℝ) : fiveDamp g f 0 = 0 := ite_eq_left rfl

/-- Exponent bound sufficient for a smooth flat extension. -/
structure FiveDecay (g : ℝ → ℝ) : Prop where
  amp : FiveAmp g
  bound : ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → g x ≤ 1 - (x ^ 4)⁻¹

namespace FiveDecay
variable {g f : ℝ → ℝ}

theorem tendsto (hg : FiveDecay g) (hf : FiveAmp f) :
    Tendsto (fiveDamp g f) (𝓝 0) (𝓝 0) := by
  obtain ⟨p, hp⟩ := hf.majorant
  have ht : Tendsto (fun x : ℝ => x ^ 4) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 4
  have hu := (expNegInvGlue.tendsto_polynomial_inv_mul_zero (p * C (Real.exp 1))).comp ht
  have hle : ∀ᶠ x in 𝓝 (0 : ℝ),
      |fiveDamp g f x| ≤ (p * C (Real.exp 1)).eval ((x ^ 4)⁻¹) * expNegInvGlue (x ^ 4) := by
    filter_upwards [hg.bound, Metric.ball_mem_nhds (0 : ℝ) one_pos] with x h hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    by_cases hne : x = 0
    · simp [hne, expNegInvGlue.zero]
    rw [fiveDamp, ite_eq_right hne, abs_mul, abs_of_pos (Real.exp_pos _), eval_mul, eval_C,
      mul_assoc, expNegInvGlue, ite_eq_right (not_le.mpr (by positivity : 0 < x ^ 4)),
      ← Real.exp_add, ← sub_eq_add_neg]
    exact mul_le_mul (hp x hx.le) (Real.exp_le_exp.mpr (h hne)) (Real.exp_pos _).le
      ((abs_nonneg _).trans (hp x hx.le))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hu.neg) hu
    (hle.mono fun _ h => (abs_le.mp h).1) (hle.mono fun _ h => (abs_le.mp h).2)

theorem derivative (hg : FiveDecay g) (hf : FiveAmp f) :
    ∃ h, FiveAmp h ∧ ∀ x, HasDerivAt (fiveDamp g f) (fiveDamp g h x) x := by
  obtain ⟨a,ha,da⟩ := hf.derivative
  obtain ⟨b,hb,db⟩ := hg.amp.derivative
  refine ⟨_, ha.add (hf.mul hb), fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [fiveDamp_zero, hasDerivAt_iff_tendsto_slope]
    refine ((hg.tendsto (hf.mul .recip)).mono_left inf_le_left).congr fun y => ?_
    by_cases hy : y = 0
    · simp [hy]
    simp [slope_def_field, fiveDamp, hy, div_eq_mul_inv, mul_right_comm]
  · rw [fiveDamp, ite_eq_right hx]
    convert ((da x hx).mul (db x hx).exp).congr_of_eventuallyEq _ using 1
    · ring
    · filter_upwards [eventually_ne_nhds hx] with y hy
      exact ite_eq_right hy

theorem smooth (hg : FiveDecay g) (hf : FiveAmp f) : ContDiff ℝ ∞ (fiveDamp g f) := by
  apply contDiff_all_iff_nat.2 (fun n => ?_) ⊤
  induction n generalizing f with
  | zero =>
    obtain ⟨h, _, hd⟩ := hg.derivative hf
    exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  | succ n ih =>
    obtain ⟨h, hh, hd⟩ := hg.derivative hf
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fiveDamp g f) = fiveDamp g h from funext fun x => (hd x).deriv]
    exact ih hh

theorem flat (hg : FiveDecay g) (hf : FiveAmp f) (n : ℕ) :
    iteratedDeriv n (fiveDamp g f) 0 = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨h, hh, hd⟩ := hg.derivative hf
    rw [iteratedDeriv_succ', show deriv (fiveDamp g f) = fiveDamp g h from funext fun x => (hd x).deriv]
    exact ih hh

end FiveDecay
end
end Scalar
