import Scalar.FiveField
import Scalar.BasinDegree

/-!
# The nearest competing equilibria in the five-equilibrium family

The negative boundary is fixed. The right boundary separates
nonhalting inputs from halting inputs and bounds the first halting time.
-/
open Set

namespace Scalar
noncomputable section

/-- All equilibria are hyperbolic, and even the complete Taylor series
of the field at the origin is prescribed. -/
def FiveSink (a : Expr) : Prop :=
  BoundedSink a ∧ (∀ x, a.field x = 0 → deriv a.field x ≠ 0) ∧
    (∃ s : Finset ℝ, s.card ≤ 5 ∧ ∀ x, a.field x = 0 → x ∈ s) ∧
    leftRadius a.field = ((1:ℝ) : EReal) ∧
    ∀ n, iteratedDeriv n a.field 0 = iteratedDeriv n (fun x : ℝ => -x) 0

structure FiveGap (F : ℕ → ℝ → ℝ) (R : ℕ → ℝ) : Prop where
  slope : ∀ e, deriv (F e) 0 = -1
  pos : ∀ e, 0 < R e
  basin : ∀ e, Basin (F e) = Ioo (-1) (R e)
  right : ∀ e, rightRadius (F e) = (R e : EReal)
  nonhalt : ∀ e, ¬Machine.Predicate e → R e = 1
  halt : ∀ e n, Machine.First e n → R e < 1/3 ∧ (n:ℝ) * R e ≤ 1

namespace FiveData
variable {H : ℕ → ℝ → ℝ} (h : FiveData H)
include h

theorem left (e : ℕ) : leftRadius (fiveField (H e)) = ((1:ℝ) : EReal) := by
  unfold leftRadius
  apply le_antisymm
  · exact rightRadius_le one_pos (by simp [reflectField, fiveField_roots])
  apply le_rightRadius
  intro x hx hz
  have he : fiveField (H e) (-x) = 0 := by simpa [reflectField] using hz
  rcases (fiveField_roots _ _).mp he with h0|h1|hm|ht
  · linarith
  · linarith
  · linarith
  · have hl := h.big e _ ht
    rw [inv_neg] at hl
    linarith [inv_pos.mpr hx]

theorem gap : ∃ R, FiveGap (fun e => fiveField (H e)) R := by
  let R e := (rightRadius (fiveField (H e))).toReal
  have hp (e : ℕ) : 0 < rightRadius (fiveField (H e)) :=
    ((h.las e).isolated (h.lip e) (fiveField_zero _)).rightRadius_pos
  have hu (e : ℕ) : rightRadius (fiveField (H e)) ≤ ((1:ℝ) : EReal) :=
    rightRadius_le one_pos (by simp [fiveField_roots])
  have he (e : ℕ) : rightRadius (fiveField (H e)) = (R e : EReal) :=
    (EReal.coe_toReal (ne_of_lt ((hu e).trans_lt (EReal.coe_lt_top _)))
      (ne_of_gt (bot_lt_of_lt (hp e)))).symm
  refine ⟨R, h.slope, fun e => EReal.coe_pos.mp ((he e) ▸ hp e),
    fun e => basin_eq_Ioo_of_radii (h.lip e) (fiveField_zero _) (h.las e) (h.left e) (he e),
    he, ?_, ?_⟩
  · intro e hne
    rw [← EReal.coe_eq_coe_iff, ← he]
    refine le_antisymm (hu e) (le_rightRadius ?_)
    intro y hy hz
    rcases (fiveField_roots _ _).mp hz with h0|h1|hm|ht
    · linarith
    · linarith
    · linarith
    · exact (h.nonhalt e hne _ ht).elim
  · intro e n hn
    obtain ⟨t,htn,ht⟩ := h.halt e n hn
    have ht3 := h.big e t ht
    have ht0 : 0 < t := by linarith
    have hy := rightRadius_le (inv_pos.mpr ht0)
      ((fiveField_roots (H e) t⁻¹).mpr (Or.inr (Or.inr (Or.inr (by rwa [inv_inv])))))
    rw [he, EReal.coe_le_coe_iff] at hy
    rw [← one_div] at hy
    refine ⟨hy.trans_lt (one_div_lt_one_div_of_lt (by norm_num) ht3), ?_⟩
    have hp' : 0 < R e := EReal.coe_pos.mp ((he e) ▸ hp e)
    exact (mul_le_mul_of_nonneg_right htn hp'.le).trans (by
      rw [mul_comm]; exact (le_div_iff₀ ht0).mp hy)

/-- This is a reduction into actual finite formula codes, with the
basin gap and the five-equilibrium promise certified on every input. -/
theorem reduction :
    ∃ (a : ℕ → Expr) (R : ℕ → ℝ), Computable (fun e => (a e).code) ∧
      (∀ e, FiveSink (a e)) ∧ FiveGap (fun e => (a e).field) R := by
  obtain ⟨R,hr⟩ := h.gap
  obtain ⟨a,ha,he⟩ := h.described.to_inputs (fun e => fiveField_zero _) h.smooth
  refine ⟨a,R,ha,?_,?_⟩
  · intro e
    unfold FiveSink BoundedSink
    rw [(he e).2]
    refine ⟨⟨(he e).1, h.las e, ?_⟩, h.hyperbolic e, h.count e, h.left e, h.jet e⟩
    rw [hr.basin]
    exact isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  · rw [show (fun e => (a e).field) = (fun e => fiveField (H e)) from funext fun e => (he e).2]
    exact hr

end FiveData

namespace FiveGap
variable {F : ℕ → ℝ → ℝ} {R : ℕ → ℝ} (h : FiveGap F R)
include h

theorem small {e : ℕ} (he : Machine.Predicate e) : R e < 1/3 := by
  obtain ⟨n,hn⟩ := (Machine.halts_iff_first e).mp he
  exact (h.halt e n hn).1

theorem half_iff (e : ℕ) : (1/2 : ℝ) ∈ Basin (F e) ↔ ¬Machine.Predicate e := by
  rw [h.basin, mem_Ioo]
  constructor
  · intro hm he
    linarith [hm.2,h.small he]
  · intro he
    rw [h.nonhalt e he]
    norm_num

theorem side (e : ℕ) : sideRadius (F e) 0 = R e := by
  simp [sideRadius, h.right]

end FiveGap
end
end Scalar
