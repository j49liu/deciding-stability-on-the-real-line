import Scalar.ChartRemove
import Scalar.ChartRows

/-!
# Rules for the finite chart certificates

Each row specifies the dimension, a face, an ordinary formula on the
positive orthant, its formula on the face, and the angle guards. A
removal cites the numerator on the requested face and on the missing
coordinate face, together with a formula for the Euler derivative.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face
open scoped Tubes

abbrev Step := List Row × Row
abbrev Head := ℕ × ℕ × Mask
abbrev Body := MExpr × MExpr × List MExpr

def item (h : Head) (b : Body) : Row := (h.1,h.2.1,h.2.2,b)

def leaf (p : Head × MExpr) : Step :=
  let a := trim p.1.1 p.2
  ([],item p.1 (a,a,[p.2]))

def input (p : Head × ℕ) : Step :=
  let a := slot p.1.1 p.2
  ([],item p.1 (a,a,[]))

def two (k : ℕ) (a b : MExpr) :=
  if k = 0 then a.add b else if k = 1 then a.sub b else a.mul b

def one (k : ℕ) (a : MExpr) :=
  if k = 0 then a.sin else if k = 1 then cosGate a else a.exp

def binary (p : (Head × ℕ) × Body × Body) : Step :=
  let h := p.1.1
  let k := p.1.2
  let u := p.2.1
  let v := p.2.2
  ([item h u,item h v],item h
    (two k u.1 v.1,two k u.2.1 v.2.1,u.2.2++v.2.2))

def unary (p : (Head × ℕ) × Body) : Step :=
  let h := p.1.1
  let k := p.1.2
  let u := p.2
  ([item h u],item h (one k u.1,one k u.2.1,u.2.2))

def recip (a : MExpr) : MExpr := .div (.nat 1) a

abbrev Split := MExpr × List MExpr

def inverse (p : (Head × Body) × Split) : Step :=
  let h := p.1.1
  let u := p.1.2
  let v := p.2
  ([item h u,(h.1,h.2.1,List.range h.2.1,u.1,v)],
   item h (recip u.1,recip u.2.1,recip v.1 :: (u.2.2++v.2)))

def compose (p : (Head × Rows) × Body × Split) : Step :=
  let h := p.1.1
  let w := p.1.2
  let u := p.2.1
  let v := p.2.2
  ([(h.1,w.length,masked h.2.1 [] w,u),
    (h.1,w.length,masked h.2.1 h.2.2 w,u.1,v)],
   item h (pull h.1 w u.2.1,pull h.1 w v.1,u.2.2++v.2))

abbrev Removal := (Head × ℕ × ℕ) × (Body × Split) × Body

def remove (p : Removal) : Step :=
  let h := p.1.1
  let i := p.1.2.1
  let m := p.1.2.2
  let u := p.2.1.1
  let z := p.2.1.2
  let v := p.2.2
  ([item h u,(h.1,h.2.1,[i],u.1,z),item h v],
    item h (.div u.1 (slot h.1 i),output h.1 i m h.2.2 u.2.1 v.2.1,u.2.2++z.2++v.2.2))

def checked (T : Identities) (p : Removal) : Prop :=
  let d := p.1.1.1
  let n := p.1.1.2.1
  let i := p.1.2.1
  let m := p.1.2.2
  let a := p.2.1.1.1
  let z := p.2.1.2.1
  let b := p.2.2.1
  i < n ∧ 0 < m ∧ T.test (clip d n [i] z) ∧
    T.test (clip d n [] (testExpr d n i m (.div a (slot d i)) b))

def rule (T : Identities) (x : Step) : Prop :=
  generated leaf (fun _ => True) x ∨
  generated input (fun p => p.2 < p.1.2.1) x ∨
  generated binary (fun _ => True) x ∨
  generated unary (fun _ => True) x ∨
  generated inverse (fun _ => True) x ∨
  generated compose (fun _ => True) x ∨
  generated remove (checked T) x

abbrev Valid (T : Identities) := Derivation.derives (rule T)

end Scalar.Tail.Asymptotic.Face
