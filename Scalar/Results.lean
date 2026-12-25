import Scalar.Lower
import Scalar.BasinUpper
import Scalar.AnalyticBasic

/-! The classifications on the promised finite input language. -/
namespace Scalar

/-- Membership of a promise problem requires a witness in the class on all
natural codes which agrees with the answer on admissible codes. -/
def CompleteFor (C : (ℕ → Prop) → Prop) (D P : Expr → Prop) : Prop :=
  (∃ p : ℕ → Prop, C p ∧ ∀ a : Expr, D a → (p a.code ↔ P a)) ∧ HardFor C D P

theorem isolation_complete (h : CompactFailures) :
    CompleteFor SigmaTwo Expr.Valid (fun a => Isolated a.field) :=
  ⟨h.isolation, fun p hp => (isolation_hard p hp).weaken fun _ hv => hv.1⟩

theorem las_complete (h : CompactFailures) :
    CompleteFor SigmaTwo Expr.Valid (fun a => LAS a.field) :=
  ⟨h.las, fun p hp => (las_hard p hp).weaken fun _ hv => hv.1⟩

theorem ls_complete (h : CompactFailures) :
    CompleteFor PiTwo Expr.Valid (fun a => LS a.field) :=
  ⟨h.ls, fun p hp => (ls_hard p hp).weaken fun _ hv => hv.1⟩

theorem gas_complete (h : CompactFailures) :
    CompleteFor PiOne Expr.Valid (fun a => GAS a.field) :=
  ⟨h.gas, fun p hp => (gas_flat_hard p hp).weaken fun _ hv => hv.1⟩

theorem gas_fast_complete (h : CompactFailures) :
    CompleteFor PiOne FastEntire (fun a => GAS a.field) := by
  obtain ⟨p,hp,ha⟩ := h.gas
  exact ⟨⟨p,hp,fun a hv => ha a hv.1⟩,gas_entire_hard⟩

theorem half_complete (h : CompactFailures) :
    CompleteFor PiOne BoundedSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨p,hp,ha⟩ := h.half
  exact ⟨⟨p,hp,fun a hv => ha a hv.1⟩,basin_half_hard⟩

/-- No compact-root assumption enters any of the following impossibility results. -/
theorem sigmaTwo_nonhalting : SigmaTwo (fun e => ¬Machine.Predicate e) := by
  refine ⟨fun e _ => Machine.Predicate e, ?_, fun e => by simp⟩
  exact Partrec.comp Machine.predicate_re Computable.fst

theorem no_isolation : ¬ Solves Expr.Valid (fun a => Isolated a.field) := by
  intro hs
  have h := (isolation_hard _ sigmaTwo_nonhalting).weaken (E := Expr.Valid) fun _ h => h.1
  exact Machine.predicate_not_computable (by simpa using (h.pullback hs).not)

theorem no_las : ¬ Solves Expr.Valid (fun a => LAS a.field) := by
  intro hs
  have h := (las_hard _ sigmaTwo_nonhalting).weaken (E := Expr.Valid) fun _ h => h.1
  exact Machine.predicate_not_computable (by simpa using (h.pullback hs).not)

theorem no_ls : ¬ Solves Expr.Valid (fun a => LS a.field) := by
  intro hs
  have h := (ls_hard Machine.Predicate sigmaTwo_nonhalting).weaken (E := Expr.Valid) fun _ h => h.1
  exact Machine.predicate_not_computable (h.pullback hs)

theorem no_gas : ¬ Solves Expr.Valid (fun a => GAS a.field) := by
  rintro ⟨c,hc⟩
  exact no_gas_entire ⟨c,fun a h => hc a h.1⟩


theorem FastEntire.analytic {a : Expr} (h : FastEntire a) : a.AnalyticInput := by
  obtain ⟨F, hd, he⟩ := h.2.1
  refine ⟨h.1.1, ?_⟩
  simpa [he] using (hd.analyticAt ((0 : ℝ) : ℂ)).re_ofReal (x := (0 : ℝ))

theorem gas_analytic_complete (h : CompactFailures) :
    CompleteFor PiOne Expr.AnalyticInput (fun a => GAS a.field) := by
  obtain ⟨p,hp,ha⟩ := h.gas
  exact ⟨⟨p,hp,fun a hv => ha a hv.valid⟩,
    fun p hp => (gas_entire_hard p hp).weaken fun _ hv => hv.analytic⟩

theorem no_gas_analytic : ¬ Solves Expr.AnalyticInput (fun a => GAS a.field) := by
  rintro ⟨c,hc⟩
  exact no_gas_entire ⟨c,fun a h => hc a h.analytic⟩

end Scalar
