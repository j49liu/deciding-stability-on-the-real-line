import Scalar.Compiler
import Scalar.Encoding
import Scalar.Basin

/-! The negative conclusions of Theorem 8.3 on the actual finite inputs. -/

namespace Scalar
open Set

def BoundedSink (a : Expr) : Prop :=
  a.Valid ∧ LAS a.field ∧ Bornology.IsBounded (Basin a.field)

/-- A fixed family of admissible fields with a computable map into syntax. -/
theorem basin_reduction :
    ∃ (a : ℕ → Expr) (R : ℕ → ℝ), Computable (fun e => (a e).code) ∧
      (∀ e, BoundedSink (a e)) ∧ BasinGap (fun e => (a e).field) R := by
  obtain ⟨Q, h⟩ := encode_relation Machine.first_enumerable
  obtain ⟨R, hr⟩ := basin_gap h.ring h.even h.empty h.finite h.large
  have hi : Described (fun e x => Q e x⁻¹) :=
    Described.subst h.ring (u := fun _ _ x => x⁻¹)
      (fun _ => .inv .var (fun _ _ hx => hx))
  have hw : Described (fun _ (x : ℝ) => (1 + x ^ 2)⁻¹) :=
    (Described.one.add (.pow .var 2)).inv (by intro _ x _; dsimp; positivity)
  have hd : Described (fun e => basinField (Q e)) :=
    ((Described.var.neg.mul (hi.pow 2)).mul
      (((Described.one.sub (.pow .var 2)).mul hw).pow 2)).damped
  obtain ⟨a, ha, he⟩ := hd.to_inputs hr.zero hr.smooth
  refine ⟨a, R, ha, ?_, ?_⟩
  · intro e
    refine ⟨(he e).1, ?_⟩
    rw [(he e).2, hr.basin]
    exact ⟨hr.las e, isCompact_Icc.isBounded.subset Ioo_subset_Icc_self⟩
  · rw [show (fun e => (a e).field) = (fun e => basinField (Q e)) from
      funext fun e => (he e).2]
    exact hr

theorem no_half_membership :
    ¬ Solves BoundedSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨a, R, ha, hd, h⟩ := basin_reduction
  exact fun hs => h.half_not_computable (hs.pullback ha hd)

/-- A partial recursive rational output routine only has to return one
witness on each valid input and need not halt elsewhere. -/
def RationalProcedure (D : Expr → Prop) (P : Expr → ℝ → Prop) : Prop :=
  ∃ c : ℕ →. ℕ × ℕ × ℕ, Partrec c ∧ ∀ a : Expr, D a →
    ∃ q, q ∈ c a.code ∧ P a (BasinGap.rationalValue q)

theorem no_inner_radius :
    ¬ RationalProcedure BoundedSink (fun a r => 0 < r ∧ Ioo (-r) r ⊆ Basin a.field) := by
  obtain ⟨a, R, ha, hd, h⟩ := basin_reduction
  rintro ⟨c, hc, hp⟩
  choose b hb hv using fun e => hp (a e) (hd e)
  apply h.no_rational_inner b ((hc.comp ha).of_eq_tot hb)
  intro e
  refine ⟨(hv e).1, le_of_not_gt fun hn => ?_⟩
  have hm := (hv e).2 (show R e ∈ Ioo _ _ from ⟨by linarith [h.pos e, (hv e).1], hn⟩)
  have hm' : R e ∈ Ioo (-(R e)) (R e) := (h.basin e) ▸ hm
  exact lt_irrefl _ hm'.2

theorem no_quarter_approximation :
    ¬ RationalProcedure BoundedSink (fun a r =>
      ∀ R : ℝ, 0 < R → Basin a.field = Ioo (-R) R → |r - R| ≤ 1/4) := by
  obtain ⟨a, R, ha, hd, h⟩ := basin_reduction
  rintro ⟨c, hc, hp⟩
  choose b hb hv using fun e => hp (a e) (hd e)
  exact h.no_rational_approx b ((hc.comp ha).of_eq_tot hb)
    (fun e => hv e (R e) (h.pos e) (h.basin e))

end Scalar
