import Scalar.ChartJetShift

/-!
# Finite tests for charts

A successful test supplies an ordinary expression for positive inputs,
one for the value at zero, and a finite list of angle-only expressions
that must be regular. No threshold for the positive inputs is required.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter
open scoped Topology

def chartEnv {d n : ℕ} (θ : Ang d) (u : Ang n) : MExpr.Point
  | 0 => 0
  | i+1 => if hi : i < d then θ ⟨i,hi⟩ else if hu : i-d < n then u ⟨i-d,hu⟩ else 0

abbrev ChartCode := ℕ × ℕ × ℕ × ℕ × List ℕ

structure ChartTests where
  chartTest : ChartCode → Prop
  re : REPred chartTest
  valid : ∀ {d n a b gs}, chartTest (d,n,a,b,gs) →
    ∃ (A B : MExpr) (g : List MExpr), A.code = a ∧ B.code = b ∧ g.map MExpr.code = gs
  sound : ∀ {d n : ℕ} {a b : MExpr} {gs : List MExpr},
    chartTest (d,n,a.code,b.code,gs.map MExpr.code) → ∀ {c : Ang d},
    (∀ g ∈ gs, g.Defined (aenv c)) →
    b.Defined (aenv c) ∧ ∃ f : FunctionOn d (Fin n), ContinuousAt f (c,0) ∧ f (c,0) = b.eval (aenv c) ∧
       ∀ᶠ y in 𝓝 ((c,0) : Ang d × Ang n), (∀ i, 0 < y.2 i) →
          a.Defined (chartEnv y.1 y.2) ∧ a.eval (chartEnv y.1 y.2) = f y
  complete : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} {c : Ang d} {f : FunctionOn d ι},
    Constructed c f → ∃ (n : ℕ) (e : Fin n ≃ ι) (a b : MExpr) (gs : List MExpr),
       chartTest (d,n,a.code,b.code,gs.map MExpr.code) ∧
       (∀ g ∈ gs, g.Defined (aenv c)) ∧ f (c,0) = b.eval (aenv c) ∧
       ∀ᶠ y in 𝓝 ((c,0) : Ang d × Ang n), (∀ i, 0 < y.2 i) →
          a.Defined (chartEnv y.1 y.2) ∧ a.eval (chartEnv y.1 y.2) = f (y.1,y.2 ∘ e.symm)

end Scalar.Tail.Asymptotic
