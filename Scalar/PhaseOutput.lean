import Scalar.PhaseWeight
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame
def Output (s : System) (w : List ℝ) (a : MExpr) (L : Term w.length) (x : Stream) (y : List ℝ) :=
  ∃ r u, Tower r u ∧ Rich x (u++y) ∧ ∃ M : Map s w r u, Compatible M ∧
    Comb r u (value a ∘ M.pull) ∧ Safe r u (L ∘ M.pull)

end Scalar.Tail.Insertion
