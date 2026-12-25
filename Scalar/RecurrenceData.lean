import Scalar.Visits
import Scalar.GermSyntax
import Scalar.AnalyticNumerics

/-!
# Triangular systems and pointed admissibility

The most recent block comes first in the list of blocks. Coordinates of
an angle tuple are in chronological order. Index zero of the environment
is time. Missing coordinates have value zero, so a phase sees precisely
the preceding blocks.
-/

namespace Scalar.Tail

open Numeric Filter
open scoped Topology

abbrev System := List (List MExpr)
abbrev RBox := List (QCode × QCode)
abbrev Vec (n : ℕ) := Fin n → ℝ

def dim : System → ℕ
  | [] => 0
  | g :: s => dim s + g.length

def sysCode (s : System) : List (List ℕ) := s.map (List.map MExpr.code)
noncomputable def point (t : ℝ) (w : List ℝ) : MExpr.Point :=
  fun i => ((t :: w)[i]?).getD 0

def inBox (w : List ℝ) (W : RBox) : Prop :=
  List.Forall₂ (fun x q => val q.1 < x ∧ x < val q.2) w W

def onBox (w : List ℝ) (W : RBox) : Prop :=
  List.Forall₂ (fun x q => val q.1 ≤ x ∧ x ≤ val q.2) w W

def Orbit : System → ℝ → List ℝ → Prop
  | [], _, w => w = []
  | g :: s,t,v => ∃ w z : List ℝ, v = w ++ z ∧ Orbit s t w ∧
      List.Forall₂ (fun a y => a.Defined (point t w) ∧
        ∃ m : ℤ, y = a.eval (point t w) - 2*Real.pi*(m:ℝ)) g z

def Visits (s : System) (W : RBox) : Prop :=
  ∀ T : ℝ, ∃ t ≥ T, ∃ w, Orbit s t w ∧ inBox w W

def truncate (n : ℕ) : MExpr → MExpr
  | .var i => if i ≤ n then .var i else .nat 0
  | .nat k => .nat k
  | .add a b => .add (truncate n a) (truncate n b)
  | .sub a b => .sub (truncate n a) (truncate n b)
  | .mul a b => .mul (truncate n a) (truncate n b)
  | .div a b => .div (truncate n a) (truncate n b)
  | .sin a => .sin (truncate n a)
  | .exp a => .exp (truncate n a)

def cosGate (a : MExpr) : MExpr :=
  let s := MExpr.sin (.div a (.nat 2))
  .sub (.nat 1) (.mul (.nat 2) (.mul s s))

def along (v : List MExpr) : MExpr → MExpr
  | .nat _ => .nat 0
  | .var i => ((.nat 1 :: v)[i]?).getD (.nat 0)
  | .add a b => .add (along v a) (along v b)
  | .sub a b => .sub (along v a) (along v b)
  | .mul a b => .add (.mul (along v a) b) (.mul a (along v b))
  | .div a b => .div (.sub (.mul (along v a) b) (.mul a (along v b))) (.mul b b)
  | .sin a => .mul (cosGate a) (along v a)
  | .exp a => .mul (.exp a) (along v a)

def velocity : System → List MExpr
  | [] => []
  | g :: s => velocity s ++ g.map (fun a => truncate (dim s) (along (velocity s) a))

def lastVelocity (s : System) (g : List MExpr) := g.map (along (velocity s))

def clock (V : List MExpr) (i sign : ℕ) :=
  let a := (V[i]?).getD (.nat 0)
  if sign = 0 then a else MExpr.sub (.nat 0) a

noncomputable def vals (g : List MExpr) (t : ℝ) (w : List ℝ) : Vec g.length :=
  fun i => (g.get i).eval (point t w)

noncomputable def rates (s : System) (g : List MExpr) (t : ℝ) (w : List ℝ) : Vec g.length :=
  fun i => (along (velocity s) (g.get i)).eval (point t w)

def regularOn (g : List MExpr) (t : ℝ) (w : List ℝ) :=
  ∀ a ∈ g, a.Defined (point t w)

/-- Joint approach of time to infinity and the lower angles to the point. -/
def approach (w : List ℝ) : Filter (ℝ × Vec w.length) := atTop ×ˢ 𝓝 w.get

def AtPoint (w : List ℝ) (P : ℝ → List ℝ → Prop) : Prop :=
  ∀ᶠ p in approach w, P p.1 (List.ofFn p.2)

/-- The last two conditions express convergence of the normalized last
velocity to v and of all earlier normalized velocities to zero. -/
structure Block (s : System) (g : List MExpr) (w : List ℝ)
    (i sign : ℕ) (v : Vec g.length) : Prop where
  index : i < g.length
  independent : Nonresonant v
  domain : AtPoint w (regularOn g)
  lower : AtPoint w (fun t y => 1/t < (clock (lastVelocity s g) i sign).eval (point t y))
  direction : ∀ ε : ℝ, 0 < ε → AtPoint w (fun t y =>
    ∀ j, |rates s g t y j / (clock (lastVelocity s g) i sign).eval (point t y) - v j| < ε)
  drift : ∀ ε : ℝ, 0 < ε → AtPoint w (fun t y =>
    ∀ a ∈ velocity s, |a.eval (point t y) / (clock (lastVelocity s g) i sign).eval (point t y)| < ε)

def Admissible : System → List ℝ → Prop
  | [], w => w = []
  | g :: s, y => ∃ w z : List ℝ, y = w ++ z ∧ z.length = g.length ∧
      Admissible s w ∧ ∃ i sign v, Block s g w i sign v

end Scalar.Tail
