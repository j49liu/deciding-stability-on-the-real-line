import Scalar.Compact
import Scalar.Schanuel

/-!
# A finite certificate of vanishing at a simple zero

The remainder exp(z) - 1 - z has norm at most ‖z‖² for ‖z‖ ≤ 1.
A sum of squared norms absorbs the remainders with small coefficients.
-/

namespace Scalar

open Filter
open scoped Topology

namespace Certificate

noncomputable def value (a : Expr × Expr) (x : ℝ) : ℂ :=
  a.1.eval x + (a.2.eval x : ℂ) * Complex.I

def Regular (a : Expr × Expr) (x : ℝ) := a.1.Defined x ∧ a.2.Defined x

def Exists (F G : Expr) (x : ℝ) : Prop :=
  ∃ (n : ℕ) (L R : Fin n → Expr × Expr) (u : Expr),
    u.Defined x ∧
    (∀ i, Regular (L i) x ∧ Regular (R i) x ∧ value (L i) x = 0 ∧ value (R i) x = 0) ∧
    ∀ᶠ t in 𝓝 x, F.eval t ^ 2 + (∑ i, ‖value (L i) t‖ ^ 2) =
      u.eval t * G.eval t +
        ∑ i, (value (R i) t * (Complex.exp (value (L i) t) - 1 - value (L i) t)).re

end Certificate

def ImplicitCertificates : Prop :=
  ∀ (F G : Expr), F.Everywhere → G.Everywhere → ∀ x,
    G.eval x = 0 → deriv G.eval x ≠ 0 → F.eval x = 0 → Certificate.Exists F G x

end Scalar
