import Scalar.Compiler
import Scalar.Encoding
import Scalar.Entire
import Scalar.Hierarchy

/-!
# Uniform hardness of the scalar stability tests

For an arbitrary existential-universal problem we produce a computable
sequence of valid formulas. The phase-line tests apply to actual trajectories.
-/
namespace Scalar
open Real Set
open scoped ContDiff
noncomputable section

def signedField (s : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  damp (fun x => s * x * q x⁻¹ ^ 2)

@[simp] theorem signed_zero (s : ℝ) (q : ℝ → ℝ) : signedField s q 0 = 0 :=
  damp_zero _

variable {U : ℕ → ℕ → Prop} {Q : ℕ → ℝ → ℝ}

namespace Encodes

theorem amplitude (h : Encodes U Q) (e : ℕ) (s : ℝ) :
    Amplitude (fun x => s * x * Q e x⁻¹ ^ 2) := by
  have hq : Amplitude (fun x => Q e x⁻¹) :=
    Amplitude.of_ring h.ring e (g := fun _ => fun x => x⁻¹) (fun _ => .recip)
  exact ((Amplitude.const s).mul .id).mul (hq.pow 2)

theorem smooth (h : Encodes U Q) (e : ℕ) (s : ℝ) : ContDiff ℝ ∞ (signedField s (Q e)) :=
  (h.amplitude e s).smooth_damp

theorem lip (h : Encodes U Q) (e : ℕ) (s : ℝ) : LocallyLipschitz (signedField s (Q e)) :=
  ((h.smooth e s).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz

theorem odd (h : Encodes U Q) (e : ℕ) (s : ℝ) : Function.Odd (signedField s (Q e)) := by
  intro x
  simp [signedField, damp, inv_neg, h.even, Even.neg_pow (by decide : Even 4)]

theorem codes (h : Encodes U Q) (s : ℤ) :
    ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
      ∀ e, (a e).Valid ∧ (a e).field = signedField s (Q e) := by
  have hq : Described (fun e x => Q e x⁻¹) :=
    Described.subst h.ring (u := fun _ _ x => x⁻¹)
      (fun _ => .inv .var (fun _ _ hx => hx))
  have hd : Described (fun e => signedField s (Q e)) :=
    (((Described.int s).mul .var).mul (hq.pow 2)).damped
  exact hd.to_inputs (fun _ => signed_zero _ _) (fun e => h.smooth e _)

theorem isolated_iff (h : Encodes U Q) (e : ℕ) {s : ℝ} (hs : s ≠ 0) :
    Isolated (signedField s (Q e)) ↔ Set.Finite {n | U e n} := by
  constructor
  · rintro ⟨r, hr, hf⟩
    obtain ⟨m, hm⟩ := exists_nat_gt r⁻¹
    refine (Set.finite_Iic m).subset fun n hn => Set.mem_Iic.mpr (le_of_not_gt fun hmn => ?_)
    obtain ⟨t, ht, hz⟩ := h.large e n hn
    have hlt : r⁻¹ < t := by
      refine lt_of_lt_of_le (hm.trans (by exact_mod_cast hmn : (m : ℝ) < n)) ?_
      exact le_trans (le_max_right (1:ℝ) n) ((le_mul_of_one_le_left (by positivity)
        (by linarith [Real.pi_gt_three])).trans ht)
    have ht0 : 0 < t := (inv_pos.mpr hr).trans hlt
    apply hf t⁻¹ (by positivity)
    · rw [abs_of_pos (by positivity : 0 < t⁻¹)]
      exact (inv_lt_comm₀ ht0 hr).mpr hlt
    · simp [signedField, damp, hz]
  · intro hu
    obtain ⟨b, hb⟩ := ((h.finite e hu).image (fun x : ℝ => |x|)).bddAbove
    have hpos : 0 < |b| + 1 := by positivity
    refine ⟨(|b| + 1)⁻¹, by positivity, fun x hx hsx => ?_⟩
    have hq : Q e x⁻¹ ≠ 0 := by
      intro he
      have hbound : |x⁻¹| ≤ b := hb ⟨x⁻¹, he, rfl⟩
      rw [abs_inv] at hbound
      have hh := (lt_inv_comm₀ (abs_pos.mpr hx) hpos).mp hsx
      linarith [le_abs_self b]
    rw [signedField, damp_eq _ hx]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs hx) (pow_ne_zero 2 hq)) (Real.exp_pos _).ne'

theorem las_iff_finite (h : Encodes U Q) (e : ℕ) :
    LAS (signedField (-1) (Q e)) ↔ Set.Finite {n | U e n} := by
  rw [← h.isolated_iff e (by norm_num : (-1 : ℝ) ≠ 0), las_iff (h.lip _ _) (signed_zero _ _)]
  constructor
  · rintro ⟨r, hr, hf⟩
    exact ⟨r, hr, fun x hx hxr hz => by simpa [hz] using hf x hx hxr⟩
  · rintro ⟨r, hr, hf⟩
    refine ⟨r, hr, fun x hx hxr => lt_of_le_of_ne ?_ (mul_ne_zero hx (hf x hx hxr))⟩
    rw [signedField, damp_eq _ hx]
    have hp := Real.exp_pos (-(x ^ 4)⁻¹)
    nlinarith [mul_nonneg (sq_nonneg x) (mul_nonneg (sq_nonneg (Q e x⁻¹)) hp.le)]

theorem ls_iff_infinite (h : Encodes U Q) (e : ℕ) :
    LS (signedField 1 (Q e)) ↔ ¬ Set.Finite {n | U e n} := by
  rw [← h.isolated_iff e one_ne_zero, ls_iff (h.lip _ _) (signed_zero _ _)]
  constructor
  · rintro hls ⟨r, hr, hi⟩
    obtain ⟨x, hx, hxr, hf⟩ := (hls r hr).2
    have hn := hi x hx.ne' (by rwa [abs_of_pos hx])
    have hp := lt_of_le_of_ne hf hn
    rw [signedField, damp_eq _ hx.ne'] at hp
    exact (not_lt.mpr (by positivity)) hp
  · intro hi r hr
    unfold Isolated at hi
    push Not at hi
    obtain ⟨x, hx, hxr, hz⟩ := hi r hr
    have he : signedField 1 (Q e) |x| = 0 := by
      rcases abs_choice x with h₁|h₁
      · rwa [h₁]
      · rw [h₁, h.odd, hz, neg_zero]
    exact ⟨⟨-|x|, neg_lt_neg hxr, neg_neg_of_pos (abs_pos.mpr hx),
      by rw [h.odd, he, neg_zero]⟩, ⟨|x|, abs_pos.mpr hx, hxr, he.le⟩⟩

theorem gas_iff_empty (h : Encodes U Q) (e : ℕ) :
    GAS (signedField (-1) (Q e)) ↔ ∀ n, ¬ U e n := by
  rw [gas_iff (h.lip _ _) (signed_zero _ _)]
  constructor
  · intro hg n hn
    obtain ⟨t, ht, hz⟩ := h.large e n hn
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    simpa [signedField, damp, hz] using hg t⁻¹ (by positivity)
  · intro hu x hx
    have hp := (sq_nonneg _).trans_lt (h.empty e hu x⁻¹)
    rw [signedField, damp_eq _ hx]
    nlinarith [mul_pos (sq_pos_of_ne_zero hx)
      (mul_pos (sq_pos_of_ne_zero hp.ne') (Real.exp_pos (-(x ^ 4)⁻¹)))]

end Encodes
end
end Scalar
