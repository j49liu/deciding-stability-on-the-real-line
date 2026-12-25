import Scalar.FiveFlat
import Scalar.Phase

/-!
# Realizing the level crossings as hyperbolic equilibria

Take t = 1/x. The exponent (1−t⁴)(H(t)−1) inserts simple zeros at
±1, converts the crossings into equilibria and suppresses every derivative
of the correction to the vector field −x at zero.
-/
open Filter Topology Real
open scoped ContDiff

namespace Scalar
noncomputable section

def fiveExponent (h : ℝ → ℝ) (x : ℝ) := (1 - (x⁻¹)^4) * (h x⁻¹ - 1)

def fiveField (h : ℝ → ℝ) : ℝ → ℝ :=
  (fun x => -x) + fiveDamp (fiveExponent h) (fun x => x)

@[simp] theorem fiveField_zero (h : ℝ → ℝ) : fiveField h 0 = 0 := by
  simp [fiveField]

theorem fiveField_eq (h : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    fiveField h x = x * (exp (fiveExponent h x) - 1) := by
  simp only [fiveField, Pi.add_apply, fiveDamp, ite_eq_right hx]
  ring

private theorem first_factor {x : ℝ} : 1 - (x⁻¹)^4 = 0 ↔ x = 1 ∨ x = -1 := by
  rw [sub_eq_zero, eq_comm, inv_pow, inv_eq_one, show 4 = 2 * 2 by decide, pow_mul,
    pow_eq_one_iff_of_nonneg (sq_nonneg _) (by decide : 2 ≠ 0), sq_eq_one_iff]

theorem fiveField_roots (h : ℝ → ℝ) (x : ℝ) :
    fiveField h x = 0 ↔ x = 0 ∨ x = 1 ∨ x = -1 ∨ h x⁻¹ = 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [fiveField_eq h hx, mul_eq_zero, sub_eq_zero, Real.exp_eq_one_iff, fiveExponent,
    mul_eq_zero, first_factor, sub_eq_zero, or_assoc]

namespace FiveData
variable {H : ℕ → ℝ → ℝ} (h : FiveData H)
include h

private theorem near (e : ℕ) :
    ∀ᶠ x in 𝓝 (0 : ℝ), x ≠ 0 → 1 < (x⁻¹)^4 ∧ 2 ≤ H e x⁻¹ := by
  obtain ⟨M,hM⟩ := h.tail e
  have hp : 0 < max 1 M := lt_max_of_lt_left zero_lt_one
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hp)] with x hx hx0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hb := (lt_inv_comm₀ (abs_pos.mpr hx0) hp).mp hx
  rw [← abs_inv] at hb
  refine ⟨?_, hM _ ((le_max_right _ _).trans hb.le)⟩
  rw [← Even.pow_abs (by decide : Even 4)]
  exact one_lt_pow₀ ((le_max_left _ _).trans_lt hb) (by decide)

theorem decay (e : ℕ) : FiveDecay (fiveExponent (H e)) := by
  refine ⟨((FiveAmp.const 1).sub (.pow .recip 4)).mul ((h.amp e).sub (.const 1)), ?_⟩
  filter_upwards [h.near e] with x hx hn
  obtain ⟨hl,hr⟩ := hx hn
  rw [fiveExponent, ← inv_pow]
  simpa using mul_le_mul_of_nonpos_left (show 1 ≤ H e x⁻¹ - 1 by linarith) (sub_nonpos.mpr hl.le)

theorem smooth (e : ℕ) : ContDiff ℝ ∞ (fiveField (H e)) :=
  contDiff_id.neg.add ((h.decay e).smooth .id)

theorem jet (e n : ℕ) :
    iteratedDeriv n (fiveField (H e)) 0 = iteratedDeriv n (fun x : ℝ => -x) 0 := by
  have hs : ContDiff ℝ n (fiveDamp (fiveExponent (H e)) (fun x => x)) :=
    ((h.decay e).smooth .id).of_le (by simp)
  have hl : ContDiff ℝ n (fun x : ℝ => -x) := contDiff_id.neg
  rw [fiveField, iteratedDeriv_add hl.contDiffAt hs.contDiffAt, (h.decay e).flat .id, add_zero]

theorem slope (e : ℕ) : deriv (fiveField (H e)) 0 = -1 := by
  have hh := h.jet e 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at hh
  exact hh.trans (hasDerivAt_id' (0:ℝ)).neg.deriv

theorem lip (e : ℕ) : LocallyLipschitz (fiveField (H e)) :=
  ((h.smooth e).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz

theorem las (e : ℕ) : LAS (fiveField (H e)) := by
  apply (las_iff (h.lip e) (fiveField_zero _)).mpr
  obtain ⟨r,hr,hn⟩ := Metric.eventually_nhds_iff.mp (h.near e)
  refine ⟨r, hr, fun x hx hxr => ?_⟩
  obtain ⟨hl,hu⟩ := hn (y := x) (by simpa [Real.dist_eq] using hxr) hx
  rw [fiveField_eq _ hx, ← mul_assoc, ← sq]
  refine mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx) (sub_neg.mpr (Real.exp_lt_one_iff.mpr ?_))
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hl) (by linarith)

/-- The two factors in the exponent cannot vanish together. -/
private theorem exponent_simple (e : ℕ) {x : ℝ} (hx : x ≠ 0)
    (hz : fiveExponent (H e) x = 0) :
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fiveExponent (H e)) d x := by
  have ha := ((hasDerivAt_inv hx).pow 4).const_sub 1
  by_cases hb : H e x⁻¹ = 1
  · have hs := h.simple e _ hb
    have hd := ((differentiableAt_of_deriv_ne_zero hs).hasDerivAt.comp x
      (hasDerivAt_inv hx)).sub_const 1
    have hne : 1 - (x⁻¹)^4 ≠ 0 := by
      have hbig := h.big e _ hb
      intro he
      rcases first_factor.mp he with rfl|rfl <;> norm_num at hbig
    refine ⟨_, ?_, ha.mul hd⟩
    simp only [hb, sub_self, mul_zero, zero_add, Pi.pow_apply]
    exact mul_ne_zero hne (mul_ne_zero hs (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hx))))
  · obtain ⟨b,_,hd⟩ := (h.amp e).derivative
    have he := (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hb)
    refine ⟨_, ?_, ha.mul ((hd x hx).sub_const 1)⟩
    simp only [Pi.pow_apply, he, zero_mul, add_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero _ (inv_ne_zero hx)))
      (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hx))))) (sub_ne_zero.mpr hb)

theorem hyperbolic (e : ℕ) (x : ℝ) (hz : fiveField (H e) x = 0) :
    deriv (fiveField (H e)) x ≠ 0 := by
  by_cases hx : x = 0
  · rw [hx, h.slope]
    norm_num
  rw [fiveField_eq _ hx, mul_eq_zero] at hz
  have he := hz.resolve_left hx
  obtain ⟨d,hd,hder⟩ := h.exponent_simple e hx
    ((Real.exp_eq_one_iff _).mp (sub_eq_zero.mp he))
  have hdiff := ((hasDerivAt_id' x).mul (hder.exp.sub_const 1)).congr_of_eventuallyEq
    (f₁ := fiveField (H e)) ((eventually_ne_nhds hx).mono fun _ hy => fiveField_eq _ hy)
  rw [hdiff.deriv, he, mul_zero, zero_add]
  exact mul_ne_zero hx (mul_ne_zero (Real.exp_ne_zero _) hd)

theorem count (e : ℕ) :
    ∃ s : Finset ℝ, s.card ≤ 5 ∧ ∀ x, fiveField (H e) x = 0 → x ∈ s := by
  obtain ⟨s,hs,hr⟩ := h.pair e
  let u := s.image (fun t => t⁻¹)
  have hu : u.card ≤ 2 := Finset.card_image_le.trans hs
  refine ⟨insert 0 (insert 1 (insert (-1) u)), ?_, fun x hx => ?_⟩
  · have h1 := Finset.card_insert_le (-1) u
    have h2 := Finset.card_insert_le 1 (insert (-1) u)
    have h3 := Finset.card_insert_le 0 (insert 1 (insert (-1) u))
    omega
  · simp only [Finset.mem_insert]
    exact (fiveField_roots _ _).mp hx |>.imp_right fun hh => hh.imp_right fun hk =>
      hk.imp_right fun ht => Finset.mem_image.mpr ⟨_,hr _ ht,inv_inv _⟩

theorem described : Described (fun e => fiveField (H e)) := by
  have hi := Described.var.inv (by intro _ x hx; exact hx)
  have hd := Described.var.mul
    ((((Described.one.sub (hi.pow 4)).mul (h.desc.sub .one)).exp).sub .one)
  obtain ⟨a,ha,he⟩ := hd
  refine ⟨a,ha, fun e x hx => ?_⟩
  dsimp only
  rw [fiveField_eq _ hx]
  exact he e x hx

end FiveData
end
end Scalar
