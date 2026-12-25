import Scalar.GermCompiler
import Scalar.GermCoefficients

/-!
# A program for zero recognition of analytic germs

Try successively larger time budgets for all recursive argument comparisons.
A round returns an answer only after every comparison needed by the finite
grouping test has returned a result. Equal input codes need no recursive
call. Kleene's fixed point theorem supplies the recursive program. Termination
and correctness on defined terms are proved separately by nesting depth.
-/

namespace Scalar.Germ

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Primrec

/-- A bounded recursive equality test on two real expressions. -/
def query (c : Code) (t x y : ℕ) : Option ℕ :=
  if x = y then some 1 else evaln t c (minus x y)

def compared (c : Code) (t : ℕ) (u v : Atom) : Bool :=
  (query c t u.2.2.1 v.2.2.1).isSome && (query c t u.2.2.2 v.2.2.2).isSome

def agree (c : Code) (t : ℕ) (u v : Atom) : Bool :=
  decide (query c t u.2.2.1 v.2.2.1 = some 1) && decide (query c t u.2.2.2 v.2.2.2 = some 1)

def ready (c : Code) (t : ℕ) (s : Terms) : Bool :=
  s.all (fun u => s.all (compared c t u))

def trial (c : Code) (n t : ℕ) : Option ℕ :=
  let s := (compile n).1
  bif ready c t s then some (bif cancel (agree c t) s then 1 else 0) else none

def run (c : Code) (n : ℕ) : Part ℕ := Nat.rfindOpt (trial c n)

section Primitive

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem all_primrec {l : α → List β} {p : α → β → Bool} (hl : Primrec l)
    (hp : Primrec₂ p) : Primrec (fun a => (l a).all (p a)) := by
  refine (list_foldr hl (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro a
  dsimp only
  induction l a with
  | nil => rfl
  | cons b s ih => simp [ih]

private theorem filter_primrec {l : α → List β} {p : α → β → Bool} (hl : Primrec l)
    (hp : Primrec₂ p) : Primrec (fun a => (l a).filter (p a)) := by
  refine (list_foldr hl (const [])
    (Primrec.cond (hp.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq ?_
  intro a
  exact (List.filter_eq_foldr (p a) (l a)).symm

variable {c : α → Code} {t : α → ℕ} {s : α → Terms} {u v : α → Atom}

private theorem query_primrec {x y : α → ℕ} (hc : Primrec c) (ht : Primrec t)
    (hx : Primrec x) (hy : Primrec y) : Primrec (fun a => query (c a) (t a) (x a) (y a)) :=
  Primrec.ite (Primrec.eq.comp hx hy) (const (some 1))
    (primrec_evaln.comp ((ht.pair hc).pair (minus_primrec.comp hx hy)))

private theorem compared_primrec (hc : Primrec c) (ht : Primrec t) (hu : Primrec u)
    (hv : Primrec v) : Primrec (fun a => compared (c a) (t a) (u a) (v a)) :=
  Primrec.and.comp
    (option_isSome.comp (query_primrec hc ht (fst.comp (snd.comp (snd.comp hu))) (fst.comp (snd.comp (snd.comp hv)))))
    (option_isSome.comp (query_primrec hc ht (snd.comp (snd.comp (snd.comp hu))) (snd.comp (snd.comp (snd.comp hv)))))

private theorem agree_primrec (hc : Primrec c) (ht : Primrec t) (hu : Primrec u)
    (hv : Primrec v) : Primrec (fun a => agree (c a) (t a) (u a) (v a)) :=
  Primrec.and.comp
    (Primrec.eq.comp (query_primrec hc ht (fst.comp (snd.comp (snd.comp hu))) (fst.comp (snd.comp (snd.comp hv))))
      (const (some 1))).decide
    (Primrec.eq.comp (query_primrec hc ht (snd.comp (snd.comp (snd.comp hu))) (snd.comp (snd.comp (snd.comp hv))))
      (const (some 1))).decide

theorem ready_primrec (hc : Primrec c) (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun a => ready (c a) (t a) (s a)) := by
  apply all_primrec hs
  unfold Primrec₂
  apply all_primrec (hs.comp fst)
  exact (compared_primrec (hc.comp (fst.comp fst)) (ht.comp (fst.comp fst))
    (snd.comp fst) snd).to₂

private theorem same_primrec : Primrec₂ same := by
  unfold Primrec₂ same
  apply all_primrec (list_append.comp fst snd)
  unfold Primrec₂
  have hi : Primrec₂ (fun (a : (List ℕ × List ℕ) × ℕ) (b : ℕ) => b == a.2) :=
    Primrec.beq.comp snd (snd.comp fst)
  exact Primrec.beq.comp (list_length.comp (filter_primrec (fst.comp fst) hi))
    (list_length.comp (filter_primrec (snd.comp fst) hi))

theorem count_primrec (hc : Primrec c) (ht : Primrec t)
    (hs : Primrec s) (hu : Primrec u) (hv : Primrec v) (p : ℕ) :
    Primrec (fun a => count (agree (c a) (t a)) (s a) (u a) (v a).2.1 p) := by
  apply list_length.comp
  apply filter_primrec hs
  exact (Primrec.and.comp (Primrec.and.comp
    (agree_primrec (hc.comp fst) (ht.comp fst) (hu.comp fst) snd)
    (same_primrec.comp (fst.comp (snd.comp snd)) (fst.comp (snd.comp (hv.comp fst)))))
    (Primrec.beq.comp (nat_mod.comp (fst.comp snd) (const 4)) (const p))).to₂

private theorem balanced_primrec (hc : Primrec c) (ht : Primrec t)
    (hs : Primrec s) (hu : Primrec u) (hv : Primrec v) :
    Primrec (fun a => balanced (agree (c a) (t a)) (s a) (u a) (v a).2.1) := by
  have h := count_primrec hc ht hs hu hv
  exact Primrec.and.comp (Primrec.beq.comp (h 0) (h 2)) (Primrec.beq.comp (h 1) (h 3))

private theorem cancel_primrec (hc : Primrec c) (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun a => cancel (agree (c a) (t a)) (s a)) := by
  apply all_primrec hs
  unfold Primrec₂
  apply all_primrec (hs.comp fst)
  exact (balanced_primrec (hc.comp (fst.comp fst)) (ht.comp (fst.comp fst))
    (hs.comp (fst.comp fst)) (snd.comp fst) snd).to₂

theorem trial_primrec : Primrec (fun a : (Code × ℕ) × ℕ => trial a.1.1 a.1.2 a.2) := by
  have hc : Primrec fun a : (Code × ℕ) × ℕ => a.1.1 := fst.comp fst
  have hs : Primrec fun a : (Code × ℕ) × ℕ => (compile a.1.2).1 :=
    fst.comp (compile_primrec.comp (snd.comp fst))
  exact Primrec.cond (ready_primrec hc snd hs)
    (option_some.comp (Primrec.cond (cancel_primrec hc snd hs) (const 1) (const 0))) (const none)

end Primitive

theorem program : ∃ c : Code, c.eval = run c :=
  fixed_point₂ (f := run) (Partrec.rfindOpt trial_primrec.to_comp.to₂)

end Scalar.Germ
