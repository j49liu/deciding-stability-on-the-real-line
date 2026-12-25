import Scalar.Constants
import OAI.NumberTheory.Transcendence.Schanuel

/-!
# Closing the transcendence hypothesis

This is the sole import of the external proof of complex Schanuel. It is
kept out of the independent build of the lower bounds.
-/

namespace Scalar

theorem complex_schanuel : Schanuel :=
  OAI.NumberTheory.Transcendence.schanuel

theorem closed_zero_decidable : ZeroTest := complex_schanuel.zeroTest

end Scalar
