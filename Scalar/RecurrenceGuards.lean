import Scalar.RecurrenceStep
import Scalar.TameDerivative

/-!
# Tube checks

The input consists of three lists of multivariate expressions. The first
list must be defined, the second strictly positive, and the third must tend
uniformly to zero. An accepted smaller box lies inside the requested box.
-/

namespace Scalar.Tail
open Filter Numeric

def Guards (d p o : List MExpr) (c t : ℝ) (w : List ℝ) : Prop :=
  regularOn d t w ∧
  (∀ a ∈ p, a.Defined (point t w) ∧ 0 < a.eval (point t w)) ∧
  (∀ a ∈ o, a.Defined (point t w) ∧ |a.eval (point t w)| < c)

def Joint (d p o : List MExpr) (w : List ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → AtPoint w (Guards d p o c)

def Uniform (d p o : List MExpr) (W : RBox) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ t in atTop, ∀ w, inBox w W → Guards d p o c t w

abbrev GuardCode := List ℕ × List ℕ × List ℕ × RBox × RBox

def guardCode (d p o : List MExpr) (U W : RBox) : GuardCode :=
  (d.map MExpr.code,p.map MExpr.code,o.map MExpr.code,U,W)

/-- Every expression whose nonvanishing is required for evaluation. -/
def denoms : MExpr → List MExpr
  | .nat _ | .var _ => []
  | .add a b | .sub a b | .mul a b => denoms a ++ denoms b
  | .div a b => b :: (denoms a ++ denoms b)
  | .sin a | .exp a => denoms a

def TameExpr (a : MExpr) (w : List ℝ) :=
  ∀ b ∈ a :: denoms a, ∃ h, Asymptotic.Tame w.get h (fun p => b.eval (Asymptotic.env p))

def TameList (g : List MExpr) (w : List ℝ) := ∀ a ∈ g, TameExpr a w

/-- Completeness is required only at the stated generic points. In particular,
the smallness tests at these points must extend to a fixed smaller box. -/
structure TubeChecks where
  Good : List ℝ → Prop
  ok : GuardCode → Prop
  re : REPred ok
  sound : ∀ d p o U W, ok (guardCode d p o U W) → Fits W U ∧ Uniform d p o W
  complete : ∀ w, Good w → ∀ d p o U, inBox w U → Joint d p o w →
    TameList d w → TameList p w → TameList o w →
    ∃ W, inBox w W ∧ ok (guardCode d p o U W)

def PrefixGood (h : TubeChecks) : System → List ℝ → Prop
  | [], _ => True
  | g :: s, w => h.Good (w.take (dim s)) ∧ TameList g (w.take (dim s)) ∧
      PrefixGood h s (w.take (dim s))

end Scalar.Tail
