import Scalar.AnalyticBasic
namespace Scalar
open Filter Set
open scoped Topology
def Expr.BoundedGerm (a : Expr) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in 𝓝[≠] (0 : ℝ), |a.eval x| ≤ C
def Expr.NonzeroGerm (a : Expr) : Prop :=
  ∀ᶠ x in 𝓝[≠] (0 : ℝ), a.eval x ≠ 0
inductive Expr.Admissible : Expr → Prop where
  | nat (n : ℕ) : Admissible (.nat n)
  | var : Admissible .var
  | add {a b} : Admissible a → Admissible b → Admissible (.add a b)
  | sub {a b} : Admissible a → Admissible b → Admissible (.sub a b)
  | mul {a b} : Admissible a → Admissible b → Admissible (.mul a b)
  | div {a b} : Admissible a → Admissible b → b.NonzeroGerm → Admissible (.div a b)
  | sin {a} : Admissible a → a.BoundedGerm → Admissible (.sin a)
  | exp {a} : Admissible a → a.BoundedGerm → Admissible (.exp a)
def Expr.AdmissibleGerm (a : Expr) : Prop :=
  ∃ b : Expr, b.Admissible ∧ a.eval =ᶠ[𝓝[≠] (0 : ℝ)] b.eval
def AnalyticDescent : Prop := ∀ a : Expr, a.AnalyticInput → a.AdmissibleGerm
end Scalar
