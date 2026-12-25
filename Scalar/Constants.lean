import Scalar.Germ
import Scalar.AnalyticReduction

/-!
# Deciding equality of closed terms

Substitute the constant zero for the free variable before using the germ
test. This turns equality at a point into identity on a neighborhood,
even when the original value is an isolated zero.
-/

namespace Scalar

open AnalyticReduction

/-- The closed-expression decision in Lemma 3.1. -/
theorem Schanuel.zeroTest (sc : Schanuel) : ZeroTest := by
  obtain ⟨g,hg,hcode⟩ := CanBuild.frozen
  apply (sc.germAt 0).precompose freeze g hg hcode
  · exact fun _ h => freeze_defined h 0
  · intro a _
    simp

end Scalar
