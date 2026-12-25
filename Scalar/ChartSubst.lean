import Scalar.ChartFaces
import Scalar.TubeSyntax

/-! # Effective substitution of values into multivariate expressions -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face
open MExpr Primrec Expr.Compiler
open scoped Tubes

export Tubes (var_pr add_pr sub_pr mul_pr div_pr sin_pr exp_pr)

def paste (l : List MExpr) := Tubes.replace fun i => l.getD i (.nat 0)

theorem paste_pr : Primrec₂ paste :=
  Tubes.replace_pr (v := fun (l : List MExpr) i => l.getD i (.nat 0)) (list_getD _)

def replaceEnv (l : List MExpr) (x : MExpr.Point) : MExpr.Point :=
  fun i => (l.getD i (.nat 0)).eval x

theorem paste_eval (l : List MExpr) (a : MExpr) (x : MExpr.Point) :
    (paste l a).eval x = a.eval (replaceEnv l x) :=
  Tubes.replace_eval _ _ _

theorem paste_defined {l : List MExpr} {x : MExpr.Point} (a : MExpr)
    (hl : ∀ v ∈ l, v.Defined x) :
    (paste l a).Defined x ↔ a.Defined (replaceEnv l x) := by
  have ht (i : ℕ) : (l.getD i (.nat 0)).Defined x := by
    rw [List.getD_eq_getElem?_getD]
    cases he : l[i]? with
    | none => trivial
    | some v => exact hl _ (List.mem_of_getElem? he)
  exact Tubes.replace_defined _ ht

theorem paste_equiv {l : List MExpr} {x y : MExpr.Point} (a : MExpr)
    (hl : ∀ v ∈ l, v.Defined x) (he : replaceEnv l x = y) :
    ((paste l a).Defined x ↔ a.Defined y) ∧ (paste l a).eval x = a.eval y := by
  rw [paste_eval,paste_defined _ hl,he]
  simp

end Scalar.Tail.Asymptotic.Face
