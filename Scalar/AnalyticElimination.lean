import Scalar.RightSyntax
import Scalar.RightLanguage

/-!
# Elimination of singular exponentials

The proof uses the positive interval to obtain a field of fractions.
The final meromorphic identity at zero transfers to both sides by
analytic uniqueness.
-/
namespace Scalar

open _root_.Scalar.Right

theorem analytic_descent : AnalyticDescent := by
  intro a ha
  apply admissibleGerm ha (smooth_eval ha.1)
  exact eliminate B_le_M exp_mem_B I_mem_B X_mem_B ha.1 (analytic_elt ha).mem

end Scalar
