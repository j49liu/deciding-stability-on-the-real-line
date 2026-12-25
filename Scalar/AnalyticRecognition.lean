import Scalar.AnalyticQueries

/-!
# Deciding analytic extendibility of scalar expressions

The program terminates by induction on exponential nesting. Once the
test for finite analytic germs is available, division by the free
variable converts the prescribed value zero into that test.
-/
namespace Scalar
namespace Recognition

open Scalar.Germ Scalar.Right Filter Nat.Partrec Nat.Partrec.Code
open scoped Topology

variable {g b c : Code} {a : Expr}

def PoleMachine (b : Code) : Prop := ∀ a : Expr, InBase a → SolvesAt b a.code (Finite a)

theorem compile_eq (a : Expr) : Germ.compile a.code = Germ.expand a.multi := by
  simpa only [Expr.multi_code] using Germ.compile_code a.multi

theorem attempt_complete (hg : Presentation.GermMachine g) (hb : PoleMachine b)
    (ha : a.Regular) (ih : BelowDepth c (depth a.multi)) :
    ∃ t y, y ∈ attempt g b c a.code t := by
  have h := checks_eventually hg ha ih (expand_good ha)
  by_cases hm : InBase a
  · obtain ⟨y,hy,_⟩ := hb a hm
    obtain ⟨n,hn⟩ := evaln_complete.mp hy
    obtain ⟨t,ht,hk⟩ := (h.and (eventually_ge_atTop n)).exists
    have hyes := (all_iff hg ha ih t ht).mpr hm
    refine ⟨t,y,?_⟩
    simp only [attempt,compile_eq,part,ht,hyes,Bool.cond_true]
    exact evaln_mono hk hn
  · obtain ⟨t,ht⟩ := h.exists
    have hno := Bool.eq_false_iff.mpr (mt (all_iff hg ha ih t ht).mp hm)
    refine ⟨t,0,?_⟩
    simp [attempt,compile_eq,part,ht,hno]

theorem attempt_sound (hg : Presentation.GermMachine g) (hb : PoleMachine b)
    (ha : a.Regular) (ih : BelowDepth c (depth a.multi))
    {t y : ℕ} (hy : y ∈ attempt g b c a.code t) :
    y = 1 ↔ Finite a := by
  rw [attempt,compile_eq,part] at hy
  simp only [Bool.cond_eq_ite] at hy
  split at hy
  · rename_i ht
    have hm := all_iff hg ha ih t ht
    split at hy
    · rename_i he
      obtain ⟨u,hu,h⟩ := hb a (hm.mp he)
      rw [Part.mem_unique (evaln_sound hy) hu]
      exact h
    · rename_i he
      have hn : ¬ Finite a := fun hf ↦ he (hm.mpr ⟨ha,((finite_iff ha).mp hf).mem⟩)
      have hy' : y = 0 := (Option.mem_some_iff.mp hy).symm
      simp [hy',hn]
  · exact (Option.not_mem_none _ hy).elim

theorem correct (hg : Presentation.GermMachine g) (hb : PoleMachine b)
    (hc : c.eval = run g b c) (a : Expr) (ha : a.Regular) : SolvesAt c a.code (Finite a) := by
  induction a using WellFounded.induction (measure (fun a : Expr ↦ depth a.multi)).wf with
  | h a ih =>
    have ih' : BelowDepth c (depth a.multi) := ih
    have hd : (c.eval a.code).Dom := by
      rw [hc,run,Nat.rfindOpt_dom]
      exact attempt_complete hg hb ha ih'
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    refine ⟨y,hy,?_⟩
    rw [hc,run] at hy
    obtain ⟨t,ht⟩ := Nat.rfindOpt_spec hy
    exact attempt_sound hg hb ha ih' ht

end Recognition

open Recognition

/-- The right germ extends analytically, with no prescribed value. -/
theorem Schanuel.finite_extension (sc : Schanuel) : Solves Expr.Regular Recognition.Finite := by
  obtain ⟨g,hg⟩ := sc.germ
  obtain ⟨b,hb⟩ := finite_of_base sc
  obtain ⟨c,hc⟩ := Recognition.program g b
  exact ⟨c,fun a ha ↦ Recognition.correct hg hb hc a ha⟩

/-- The input is defined at every nonzero real argument. This procedure
recognizes the analytic promise itself, including the required value zero. -/
theorem Schanuel.analytic_recognition (sc : Schanuel) :
    Solves Expr.Regular Expr.AnalyticInput := by
  apply sc.finite_extension.precompose lower
    (fun x ↦ Expr.Compiler.bin 5 x Expr.var.code)
    ((Expr.Compiler.bin_pr 5).comp .id (.const _)) (fun _ ↦ rfl)
    (fun _ h ↦ lower_regular h) (fun _ h ↦ lower_iff sc h)


/-- Recognition already decides equality of closed constants. The field
obtained by freezing the argument is continuous at the prescribed value
zero exactly when the frozen value vanishes. -/
theorem AnalyticReduction.recognition_implies_zero
    (h : Solves Expr.Regular Expr.AnalyticInput) : ZeroTest := by
  obtain ⟨f,hf,he⟩ := CanBuild.frozen
  apply h.precompose freeze f hf he (fun _ hd x _ ↦ freeze_defined hd x)
  intro a ha
  constructor
  · intro hv
    have hh := Expr.regularInput_iff.mpr ⟨hv,freeze_defined ha 0⟩
    simpa using hh.2
  · intro hz
    exact input_of_defined (freeze_defined ha) (by simpa using hz)

end Scalar
