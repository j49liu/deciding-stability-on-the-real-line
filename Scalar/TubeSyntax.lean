import Scalar.RecurrenceSearch
import Scalar.RecurrenceCompiler
import Scalar.Germ

/-!
# Effective syntax for finite tube certificates

Decoding first reassembles a well-formed tree. Equality with the input
detects malformed codes. This gives the expression type itself a
primitive recursive presentation with the paper's original coding.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open MExpr Expr.Compiler Primrec Encodable Scalar.Germ

private def rebuild : Ops ℕ :=
  ⟨Nat.pair 0,Nat.pair 1,bin 2,bin 3,bin 4,bin 5,Nat.pair 6,Nat.pair 7⟩

private theorem rebuild_pr : Primrec rebuild.run := by
  have h : Ops.Uniform (fun _ : ℕ => rebuild) :=
    ⟨(tag_pr 0).comp snd,(tag_pr 1).comp snd,
      (bin_pr 2).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 3).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 4).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 5).comp (fst.comp snd) (snd.comp snd),
      (tag_pr 6).comp snd,(tag_pr 7).comp snd⟩
  exact (Ops.uniform_run h).comp (const 0) .id

private theorem rebuild_code (a : MExpr) : rebuild.run a.code = a.code := by
  rw [Ops.run_code]
  induction a <;> simp only [fold, *] <;> rfl

private theorem rebuild_image (n : ℕ) : ∃ a : MExpr, a.code = rebuild.run n := by
  have step (m : ℕ) (h : ∀ j ∈ rebuild.table m, ∃ a : MExpr, a.code = j) :
      ∃ a : MExpr, a.code = rebuild.run m := by
    let l := rebuild.table m
    have obs (k : ℕ) : ∃ a : MExpr, a.code = l[k]?.getD 0 := by
      cases he : l[k]? with
      | none => exact ⟨.nat 0,rfl⟩
      | some x => exact h x (List.mem_of_getElem? he)
    let i := l.length.unpair.1
    let j := l.length.unpair.2
    obtain ⟨u,hu⟩ := obs j
    obtain ⟨v,hv⟩ := obs j.unpair.1
    obtain ⟨w,hw⟩ := obs j.unpair.2
    change ∃ a : MExpr, a.code = if i = 0 then Nat.pair 0 j else if i = 1 then Nat.pair 1 j
      else if i = 2 then bin 2 (l[j.unpair.1]?.getD 0) (l[j.unpair.2]?.getD 0)
      else if i = 3 then bin 3 (l[j.unpair.1]?.getD 0) (l[j.unpair.2]?.getD 0)
      else if i = 4 then bin 4 (l[j.unpair.1]?.getD 0) (l[j.unpair.2]?.getD 0)
      else if i = 5 then bin 5 (l[j.unpair.1]?.getD 0) (l[j.unpair.2]?.getD 0)
      else if i = 6 then Nat.pair 6 (l[j]?.getD 0) else Nat.pair 7 (l[j]?.getD 0)
    rw [← hu,← hv,← hw]
    split_ifs
    · exact ⟨.nat _,rfl⟩
    · exact ⟨.var _,rfl⟩
    · exact ⟨.add v w,rfl⟩
    · exact ⟨.sub v w,rfl⟩
    · exact ⟨.mul v w,rfl⟩
    · exact ⟨.div v w,rfl⟩
    · exact ⟨.sin u,rfl⟩
    · exact ⟨.exp u,rfl⟩
  apply step
  induction n with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ n ih =>
    intro j hj
    change j ∈ rebuild.table n ++ [rebuild.run n] at hj
    rcases List.mem_append.mp hj with h|h
    · exact ih _ h
    · rw [List.mem_singleton.mp h]
      exact step n ih

@[instance_reducible] private def parser : Encodable MExpr where
  encode := code
  decode n := if rebuild.run n = n then some (readMulti n) else none
  encodek a := by simp [rebuild_code]

scoped instance : Primcodable MExpr where
  toEncodable := parser
  prim := by
    have h := Primrec.ite (Primrec.eq.comp rebuild_pr .id) Primrec.succ (const 0)
    refine Nat.Primrec.of_eq (Primrec.nat_iff.mp h) fun n => ?_
    let : Encodable MExpr := parser
    change (if rebuild.run n = n then n+1 else 0) =
      encode
        (if rebuild.run n = n then some (readMulti n) else none)
    split
    · next hn =>
      obtain ⟨a,ha⟩ := rebuild_image n
      rw [← ha.trans hn,readMulti_code]
      rfl
    · rfl

theorem code_pr : Primrec MExpr.code := Primrec.encode

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem someR [Inhabited β] {P : α → β → Prop} (hp : REPred fun x : α × β => P x.1 x.2) :
    REPred fun a => ∃ b, P a b := by
  let get (n : ℕ) := (@decode β _ n).getD default
  have hg : Primrec get := Primrec.option_getD_default.comp Primrec.decode
  refine (Search.someP (P := fun a n => P a (get n))
    (Search.pre hp (Primrec.fst.pair (hg.comp snd)))).of_eq fun a => ?_
  exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨b,h⟩ => ⟨encode b,by simpa [get] using h⟩⟩

scoped instance : Inhabited MExpr := ⟨.nat 0⟩

theorem either {P Q : α → Prop} (hp : REPred P) (hq : REPred Q) :
    REPred fun x => P x ∨ Q x := by
  open Machine in
    obtain ⟨f,hf,h₁⟩ := bounded_matrix hp
    obtain ⟨g,hg,h₂⟩ := bounded_matrix hq
    let R (a : α) (n : ℕ) := BoundedTrace (f a) n ∨ BoundedTrace (g a) n
    have h : PrimrecPred (fun a : α × ℕ => R a.1 a.2) :=
      (boundedTrace_primrecRel.comp (hf.comp .fst) .snd).or
        (boundedTrace_primrecRel.comp (hg.comp .fst) .snd)
    refine (exists_re (P := R) h.computablePred).of_eq fun x => ?_
    rw [h₁,h₂,predicate_iff_exists_bound,predicate_iff_exists_bound]
    exact exists_or

theorem mem_re {x : α → β} {l : α → List β} (hx : Primrec x) (hl : Primrec l) :
    REPred fun a => x a ∈ l a := by
  refine (exists_re (P := fun a n => (l a)[n]? = some (x a))
    (Primrec.eq.comp (list_getElem?.comp (hl.comp fst) snd)
      (option_some.comp (hx.comp fst))).computablePred).of_eq fun a => ?_
  exact List.mem_iff_getElem?.symm

theorem nat_pr : Primrec MExpr.nat := Primrec.encode_iff.mp (tag_pr 0)
theorem var_pr : Primrec MExpr.var := Primrec.encode_iff.mp (tag_pr 1)
theorem add_pr : Primrec₂ MExpr.add := Primrec₂.encode_iff.mp
  ((bin_pr 2).comp (code_pr.comp fst) (code_pr.comp snd))
theorem sub_pr : Primrec₂ MExpr.sub := Primrec₂.encode_iff.mp
  ((bin_pr 3).comp (code_pr.comp fst) (code_pr.comp snd))
theorem mul_pr : Primrec₂ MExpr.mul := Primrec₂.encode_iff.mp
  ((bin_pr 4).comp (code_pr.comp fst) (code_pr.comp snd))
theorem div_pr : Primrec₂ MExpr.div := Primrec₂.encode_iff.mp
  ((bin_pr 5).comp (code_pr.comp fst) (code_pr.comp snd))
theorem sin_pr : Primrec MExpr.sin := Primrec.encode_iff.mp ((tag_pr 6).comp code_pr)
theorem exp_pr : Primrec MExpr.exp := Primrec.encode_iff.mp ((tag_pr 7).comp code_pr)

private def denomOps (_ : ℕ) : Ops (MExpr × List MExpr) :=
  ⟨fun k => (.nat k,[]),fun i => (.var i,[]),
   fun a b => (.add a.1 b.1,a.2 ++ b.2),fun a b => (.sub a.1 b.1,a.2 ++ b.2),
   fun a b => (.mul a.1 b.1,a.2 ++ b.2),fun a b => (.div a.1 b.1,b.1 :: (a.2 ++ b.2)),
   fun a => (.sin a.1,a.2),fun a => (.exp a.1,a.2)⟩

theorem denoms_pr : Primrec denoms := by
  have h : Ops.Uniform denomOps :=
    ⟨(nat_pr.comp snd).pair (const []),(var_pr.comp snd).pair (const []),
      (add_pr.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd))).pair
        (list_append.comp (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd))),
      (sub_pr.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd))).pair
        (list_append.comp (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd))),
      (mul_pr.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd))).pair
        (list_append.comp (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd))),
      (div_pr.comp (fst.comp (fst.comp snd)) (fst.comp (snd.comp snd))).pair
        (list_cons.comp (fst.comp (snd.comp snd))
          (list_append.comp (snd.comp (fst.comp snd)) (snd.comp (snd.comp snd)))),
      (sin_pr.comp (fst.comp snd)).pair (snd.comp snd),
      (exp_pr.comp (fst.comp snd)).pair (snd.comp snd)⟩
  have aux (a : MExpr) : a.fold (denomOps 0) = (a,denoms a) := by
    induction a <;> simp only [fold, *] <;> rfl
  refine (snd.comp ((Ops.uniform_run h).comp (const 0) code_pr)).of_eq fun a => ?_
  rw [Ops.run_code,aux]

def replace (v : ℕ → MExpr) : MExpr → MExpr :=
  MExpr.fold ⟨.nat,v,.add,.sub,.mul,.div,.sin,.exp⟩

theorem replace_pr {v : α → ℕ → MExpr} (hv : Primrec₂ v) :
    Primrec₂ fun p a => replace (v p) a := by
  let O (p : α) : Ops MExpr := ⟨.nat,v p,.add,.sub,.mul,.div,.sin,.exp⟩
  have h : Ops.Uniform O :=
    ⟨nat_pr.comp snd,hv,add_pr.comp (fst.comp snd) (snd.comp snd),
      sub_pr.comp (fst.comp snd) (snd.comp snd),mul_pr.comp (fst.comp snd) (snd.comp snd),
      div_pr.comp (fst.comp snd) (snd.comp snd),sin_pr.comp snd,exp_pr.comp snd⟩
  exact ((Ops.uniform_run h).comp fst (code_pr.comp snd)).of_eq fun _ => Ops.run_code _ _

theorem replace_eval (a : MExpr) (v : ℕ → MExpr) (x : MExpr.Point) :
    (replace v a).eval x = a.eval (fun i => (v i).eval x) := by
  induction a <;> simp [replace,fold,eval, *] at *

theorem replace_defined (a : MExpr) {v : ℕ → MExpr} {x : MExpr.Point}
    (h : ∀ i, (v i).Defined x) :
    (replace v a).Defined x ↔ a.Defined (fun i => (v i).eval x) := by
  induction a with
  | nat => exact Iff.rfl
  | var i => exact iff_true_intro (h i)
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib => exact and_congr ia ib
  | div _ b ia ib => exact and_congr ia (and_congr ib (by rw [← replace_eval b]; rfl))
  | sin _ ia | exp _ ia => exact ia

def tpow : ℕ → MExpr := Nat.rec (.nat 1) (fun _ a => .mul (.var 0) a)

theorem tpow_pr : Primrec tpow := by
  have h : Primrec₂ (fun _ : ℕ => tpow) := Primrec.nat_rec (const (MExpr.nat 1))
    (g := fun _ p => MExpr.mul (.var 0) p.2) (mul_pr.comp (const _) (snd.comp snd))
  exact h.comp (const 0) .id

def revar (m i : ℕ) : MExpr := if i = 0 then tpow m else .var i
def rescale (m : ℕ) := replace (revar m)
theorem rescale_pr : Primrec₂ rescale := replace_pr (v := revar)
  (Primrec.ite (Primrec.eq.comp snd (const 0)) (tpow_pr.comp fst) (var_pr.comp snd))

theorem tpow_defined (x : MExpr.Point) (m : ℕ) : (tpow m).Defined x := by
  unfold tpow
  induction m <;> simp [Defined, *]

theorem tpow_eval (x : MExpr.Point) (m : ℕ) : (tpow m).eval x = x 0 ^ m := by
  unfold tpow
  induction m <;> simp [eval, *,pow_succ']

def monomial (m n : ℕ) (a : MExpr) := MExpr.mul (.div (tpow m) (tpow n)) (.exp a)
theorem monomial_pr : Primrec fun p : ℕ × ℕ × MExpr => monomial p.1 p.2.1 p.2.2 :=
  mul_pr.comp (div_pr.comp (tpow_pr.comp fst) (tpow_pr.comp (fst.comp snd)))
    (exp_pr.comp (snd.comp snd))

def neg (a : MExpr) := MExpr.sub (.nat 0) a
theorem neg_pr : Primrec neg := sub_pr.comp (const _) .id

end Scalar.Tail.Tubes
