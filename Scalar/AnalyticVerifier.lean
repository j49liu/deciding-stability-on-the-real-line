import Scalar.AnalyticCertificate

/-!
# A primitive recursive verifier for the leading data

A candidate contains five natural numbers. They specify an order, a
constant term, a recipe for enclosing the remainder, a regular sample
point and a common bound on the verification time and precision.
-/

namespace Scalar.Series
open Filter Numeric Nat Nat.Partrec.Code Expr.Compiler AnalyticReduction
open scoped Topology

theorem monomial_pr : Primrec fun n ↦ (monomial n).code := by
  have h : Primrec₂ (fun (_ : ℕ) n ↦ (monomial n).code) := by
    apply (Primrec.nat_rec (f := fun _ : ℕ ↦ (Expr.nat 1).code) (.const _)
      (g := fun _ p ↦ bin 4 p.2 Expr.var.code)
      (((bin_pr 4).comp (Primrec.snd.comp .snd) (.const _)).to₂)).of_eq
    intro _ n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun x ↦ bin 4 x Expr.var.code) ih
  exact h.comp (.const 0) .id

def residualCode (x k c u : ℕ) :=
  bin 3 x (bin 4 (monomial k).code
    (bin 2 (Expr.substituteCode (.nat 0) c) (bin 4 Expr.var.code u)))

theorem residualCode_spec (a c u : Expr) (k : ℕ) :
    residualCode a.code k c.code u.code = (residual a c u k).code := by
  rw [residualCode,Expr.substituteCode_spec]
  rfl

variable {α : Type} [Primcodable α]

theorem residualCode_pr {x k c u : α → ℕ} (hx : Primrec x) (hk : Primrec k)
    (hc : Primrec c) (hu : Primrec u) :
    Primrec fun y ↦ residualCode (x y) (k y) (c y) (u y) :=
  (bin_pr 3).comp hx ((bin_pr 4).comp (monomial_pr.comp hk)
    ((bin_pr 2).comp ((Expr.substituteCode_primrec (.nat 0)).comp hc)
      ((bin_pr 4).comp (.const _) hu)))

theorem small_pr {t : α → ℕ} {b c : α → Box} (ht : Primrec t) (hb : Primrec b) (hc : Primrec c) :
    PrimrecPred (fun z ↦ small (t z) (b z) (c z)) := by
  open Primrec in
    exact (Primrec.eq.comp (snd.comp (snd.comp hb)) (.const true)).and
      ((Primrec.eq.comp (snd.comp (snd.comp hc)) (.const true)).and
        (ltQ_pr.comp (addQ_pr.comp (mulQ_pr.comp
          (mulQ_pr.comp (.const (natQ 2)) ((Primrec.const 1).pair ((Primrec.const 0).pair ht)))
          (mag_pr.comp hb)) (fst.comp (snd.comp hc))) (absQ_pr.comp (fst.comp hc))))

def validate (m : Nat.Partrec.Code) (x k c i t : ℕ) (w : Record) : Prop :=
  let u := residualCode x k c w.2.1
  0 < k ∧ small t w.2.2 (atZero c t) ∧
    (sample u (1,0,i) t).Valid ∧ evaln t m u = some 1

def result (k c t : ℕ) : JetData :=
  (k,Expr.substituteCode (.nat 0) c,t+1,decide (ltQ (atZero c t).1 (natQ 0)))

private theorem samplecheck_pr (m : Nat.Partrec.Code) {u i t : α → ℕ}
    (hu : Primrec u) (hi : Primrec i) (ht : Primrec t) :
    PrimrecPred (fun y ↦ (sample (u y) (1,0,i y) (t y)).Valid ∧ evaln (t y) m (u y) = some 1) := by
  open Primrec in
    have hp : Primrec (fun y ↦ sample (u y) (1,0,i y) (t y)) :=
      (sample_pr.comp (hu.pair (((Primrec.const 1).pair ((Primrec.const 0).pair hi)).pair ht))).of_eq
        (fun _ ↦ rfl)
    exact (Primrec.eq.comp (snd.comp (snd.comp hp)) (.const true)).and
      (Primrec.eq.comp (primrec_evaln.comp ((ht.pair (.const m)).pair hu)) (.const (some 1)))

theorem validate_pr (m : Nat.Partrec.Code) {x k c i t : α → ℕ} {w : α → Record}
    (hx : Primrec x) (hk : Primrec k) (hc : Primrec c) (hi : Primrec i)
    (ht : Primrec t) (hw : Primrec w) :
    PrimrecPred (fun y ↦ validate m (x y) (k y) (c y) (i y) (t y) (w y)) := by
  open Primrec in
    have hu := residualCode_pr hx hk hc (fst.comp (snd.comp hw))
    exact (nat_lt.comp (.const 0) hk).and ((small_pr ht (snd.comp (snd.comp hw))
      (atZero_pr.comp hc ht)).and (samplecheck_pr m hu hi ht))

theorem result_pr {k c t : α → ℕ} (hk : Primrec k) (hc : Primrec c) (ht : Primrec t) :
    Primrec fun y ↦ result (k y) (c y) (t y) :=
  hk.pair (((Expr.substituteCode_primrec (.nat 0)).comp hc).pair
    ((Primrec.succ.comp ht).pair (ltQ_pr.comp (Primrec.fst.comp
      (atZero_pr.comp hc ht)) (.const (natQ 0))).decide))

abbrev Data := ℕ × ℕ × ℕ × ℕ × ℕ

def unpack (z : ℕ) : Data :=
  let p := z.unpair
  let q := p.2.unpair
  let r := q.2.unpair
  (p.1,q.1,r.1,r.2.unpair)

theorem unpack_pr : Primrec unpack := by
  open Primrec in
    have q := Primrec.unpair.comp (snd.comp Primrec.unpair)
    have r := Primrec.unpair.comp (snd.comp q)
    exact (fst.comp Primrec.unpair).pair ((fst.comp q).pair
      ((fst.comp r).pair (Primrec.unpair.comp (snd.comp r))))

def accepts (m : Nat.Partrec.Code) (x z : ℕ) : Prop :=
  let p := unpack z
  validate m x p.1 (Expr.Compiler.normalize p.2.1) p.2.2.2.1 p.2.2.2.2
    (compile p.2.2.1 p.2.2.2.2)

def output (z : ℕ) : JetData :=
  let p := unpack z
  result p.1 (Expr.Compiler.normalize p.2.1) p.2.2.2.2

theorem accepts_pr (m : Nat.Partrec.Code) : PrimrecRel (accepts m) := by
  open Primrec in
    have p := unpack_pr.comp (snd (α := ℕ) (β := ℕ))
    have q := snd.comp p
    have r := snd.comp q
    have t := snd.comp (snd.comp r)
    exact validate_pr m .fst (fst.comp p) (normalize_pr.comp (fst.comp q))
      (fst.comp (snd.comp r)) t (compile_pr.comp (fst.comp r) t)

theorem output_pr : Primrec output := by
  open Primrec in
    exact result_pr (fst.comp unpack_pr) (normalize_pr.comp (fst.comp (snd.comp unpack_pr)))
      (snd.comp (snd.comp (snd.comp (snd.comp unpack_pr))))

end Scalar.Series
