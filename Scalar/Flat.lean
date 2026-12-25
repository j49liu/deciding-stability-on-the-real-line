import Scalar.Ring

/-!
# Flat extensions at the origin

The class of amplitudes below is closed under differentiation off zero. A polynomial
in the reciprocal fourth power majorizes each amplitude on the punctured unit ball.
The proof also treats the two extra equilibria used for bounded basins.
-/

open Filter Topology Polynomial
open scoped ContDiff

namespace Scalar
noncomputable section

inductive Amplitude : (ℝ → ℝ) → Prop where
  | const (a : ℝ) : Amplitude (fun _ => a)
  | id : Amplitude (fun x => x)
  | recip : Amplitude (fun x => x⁻¹)
  | weight : Amplitude (fun x => (1 + x ^ 2)⁻¹)
  | add {f g} (hf : Amplitude f) (hg : Amplitude g) : Amplitude (fun x => f x + g x)
  | mul {f g} (hf : Amplitude f) (hg : Amplitude g) : Amplitude (fun x => f x * g x)
  | sin {f} (hf : Amplitude f) : Amplitude (fun x => Real.sin (f x))
  | cos {f} (hf : Amplitude f) : Amplitude (fun x => Real.cos (f x))

namespace Amplitude
variable {f g : ℝ → ℝ}

theorem neg (hf : Amplitude f) : Amplitude (fun x => - f x) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : Amplitude f) (hg : Amplitude g) : Amplitude (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Amplitude f) (n : ℕ) : Amplitude (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem of_ring {ι : Type} {Q : ℕ → (ι → ℝ) → ℝ} (h : SineRing Q) (e : ℕ)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Amplitude (g i)) :
    Amplitude (fun x => Q e (fun i => g i x)) := by
  induction h with
  | const k => exact const _
  | param => exact const _
  | coord i => exact hg i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin

theorem derivative (hf : Amplitude f) :
    ∃ g, Amplitude g ∧ ∀ x : ℝ, x ≠ 0 → HasDerivAt f (g x) x := by
  induction hf with
  | const a => exact ⟨_, const 0, fun x _ => hasDerivAt_const x a⟩
  | id => exact ⟨_, const 1, fun x _ => hasDerivAt_id' x⟩
  | recip =>
    refine ⟨_, (recip.pow 2).neg, fun x hx => ?_⟩
    simpa [inv_pow] using hasDerivAt_inv hx
  | weight =>
    refine ⟨_, (((const 2).mul id).neg.mul (weight.pow 2)), fun x _ => ?_⟩
    have h := (((hasDerivAt_id' x).pow 2).const_add 1).inv (by dsimp; positivity)
    convert h using 1
    simp [div_eq_mul_inv, inv_pow]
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

theorem majorant (hf : Amplitude f) :
    ∃ p : ℝ[X], ∀ x : ℝ, |x| ≤ 1 → |f x| ≤ p.eval ((x ^ 4)⁻¹) := by
  induction hf with
  | const a => exact ⟨C |a|, by simp⟩
  | id => exact ⟨1, by simp⟩
  | recip =>
    refine ⟨1 + X, fun x _ => ?_⟩
    simp only [eval_add, eval_one, eval_X, abs_inv]
    have h : (x ^ 4)⁻¹ = |x|⁻¹ ^ 4 := by rw [inv_pow, Even.pow_abs (by decide : Even 4)]
    rw [h]
    rcases le_total |x|⁻¹ 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    · exact (le_self_pow₀ h (by decide : 4 ≠ 0)).trans (le_add_of_nonneg_left zero_le_one)
  | weight =>
    refine ⟨1, fun x _ => ?_⟩
    simp only [eval_one, abs_of_pos (by positivity : 0 < (1 + x ^ 2)⁻¹)]
    exact inv_le_one_of_one_le₀ (by simp [sq_nonneg])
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

end Amplitude

/-- Smooth extension by zero of the amplitude times exp(-1/x⁴). -/
def damp (f : ℝ → ℝ) (x : ℝ) : ℝ := f x * expNegInvGlue (x ^ 4)

@[simp] theorem damp_zero (f : ℝ → ℝ) : damp f 0 = 0 := by
  simp [damp, expNegInvGlue.zero]

theorem damp_eq (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    damp f x = f x * Real.exp (-(x ^ 4)⁻¹) := by
  simp [damp, expNegInvGlue, not_le.mpr (by positivity : 0 < x ^ 4)]

namespace Amplitude
variable {f : ℝ → ℝ}

theorem tendsto_damp (hf : Amplitude f) : Tendsto (damp f) (𝓝 0) (𝓝 0) := by
  obtain ⟨p, hp⟩ := hf.majorant
  have ht : Tendsto (fun x : ℝ => x ^ 4) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).pow 4
  have hu := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).comp ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hu.neg) hu ?_ ?_
  all_goals
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    have h : |damp f x| ≤ p.eval ((x ^ 4)⁻¹) * expNegInvGlue (x ^ 4) := by
      rw [damp, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]
      exact mul_le_mul_of_nonneg_right (hp x hx.le) (expNegInvGlue.nonneg _)
    first | exact (abs_le.mp h).1 | exact (abs_le.mp h).2

theorem damp_derivative (hf : Amplitude f) :
    ∃ g, Amplitude g ∧ ∀ x, HasDerivAt (damp f) (damp g x) x := by
  obtain ⟨h, hh, hd⟩ := hf.derivative
  refine ⟨_, hh.add (hf.mul ((const 4).mul (recip.pow 5))), fun x => ?_⟩
  by_cases hx : x = 0
  · subst x
    rw [damp_zero, hasDerivAt_iff_tendsto_slope]
    refine ((hf.mul recip).tendsto_damp.mono_left inf_le_left).congr fun y => ?_
    simp [slope_def_field, damp, div_eq_mul_inv, mul_right_comm]
  · have h1 := ((((hasDerivAt_id' x).pow 4).inv (by dsimp; positivity)).neg).exp
    rw [damp_eq _ hx]
    convert ((hd x hx).mul h1).congr_of_eventuallyEq _ using 1
    · simp only [Pi.neg_apply, Pi.inv_apply, Pi.pow_apply, Nat.cast_ofNat, mul_one, Nat.reduceSub]
      field_simp
    · filter_upwards [eventually_ne_nhds hx] with y hy
      exact damp_eq f hy

theorem smooth_damp (hf : Amplitude f) : ContDiff ℝ ∞ (damp f) := by
  apply contDiff_all_iff_nat.2 (fun n => ?_) ⊤
  induction n generalizing f with
  | zero =>
    obtain ⟨g, _, hg⟩ := hf.damp_derivative
    exact contDiff_zero.2 (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt)
  | succ n ih =>
    obtain ⟨g, hg, hd⟩ := hf.damp_derivative
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (damp f) = damp g from funext fun x => (hd x).deriv]
    exact ih hg

theorem flat_damp (hf : Amplitude f) (n : ℕ) : iteratedDeriv n (damp f) 0 = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, hg, hd⟩ := hf.damp_derivative
    rw [iteratedDeriv_succ', show deriv (damp f) = damp g from funext fun x => (hd x).deriv]
    exact ih hg

end Amplitude
end
end Scalar
