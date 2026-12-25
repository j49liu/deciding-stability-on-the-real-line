import Scalar.AnalyticAtomCode

/-!
# A recursive program for analytic recognition

For a pair of exponents, query the same program on each component of
their difference, at smaller exponential nesting depth. Group the sums
by the resulting equivalence classes. The grouped identities are
ordinary germ queries. Only after they all pass do we call the
meromorphic pole test.
-/

namespace Scalar.Recognition

open Scalar.Germ Expr.Compiler Nat.Partrec Nat.Partrec.Code

def queryCode (c : Code) (t x : ℕ) (l s : Terms) (r : Germ.Atom) :=
  groupCode x (l.filter (fun u ↦ agree c t u r)) (s.filter (fun u ↦ agree c t u r))

def queried (g : Code) (t : ℕ) (p : PairCode) : Bool :=
  (evaln t g p.1).isSome && (evaln t g p.2).isSome

def passed (g : Code) (t : ℕ) (p : PairCode) : Bool :=
  decide (evaln t g p.1 = some 1) && decide (evaln t g p.2 = some 1)

def part (g b c : Code) (x t : ℕ) (l s : Terms) : Option ℕ :=
  let q := queryCode c t x l s
  bif ready c t (l ++ s) && s.all (fun r ↦ queried g t (q r)) then
    bif s.all (fun r ↦ passed g t (q r)) then evaln t b x else some 0
  else none

def attempt (g b c : Code) (x t : ℕ) : Option ℕ :=
  part g b c x t (Germ.compile x).1 (Germ.compile x).2

def run (g b c : Code) (x : ℕ) := Nat.rfindOpt (attempt g b c x)

section
open Primrec

theorem times_pr : Primrec₂ times := by
  have l := fst (α := PairCode) (β := PairCode)
  have r := snd (α := PairCode) (β := PairCode)
  have x := (bin_pr 4).comp (fst.comp l) (fst.comp r)
  have y := (bin_pr 4).comp (snd.comp l) (snd.comp r)
  have z := (bin_pr 4).comp (fst.comp l) (snd.comp r)
  have t := (bin_pr 4).comp (snd.comp l) (fst.comp r)
  exact (((bin_pr 3).comp x y).pair ((bin_pr 2).comp z t)).to₂

theorem scaled_pr : Primrec₂ scaled :=
  (((bin_pr 4).comp .fst (fst.comp .snd)).pair ((bin_pr 4).comp .fst (snd.comp .snd))).to₂

theorem plusPair_pr : Primrec₂ plusPair :=
  (((bin_pr 2).comp (fst.comp .fst) (fst.comp .snd)).pair
    ((bin_pr 2).comp (snd.comp .fst) (snd.comp .snd))).to₂

theorem diffPair_pr : Primrec₂ diffPair :=
  (((bin_pr 3).comp (fst.comp .fst) (fst.comp .snd)).pair
    ((bin_pr 3).comp (snd.comp .fst) (snd.comp .snd))).to₂

theorem atomCode_pr : Primrec atomCode := by
  have h : Primrec phase := (Series.digit_pr 0 2).pair (Series.digit_pr 1 3)
  have n : Primrec (fun u : Germ.Atom ↦ u.2.1.length) := list_length.comp (fst.comp .snd)
  have p : Primrec (fun u : Germ.Atom ↦ u.2.2) := snd.comp .snd
  exact times_pr.comp (h.comp .fst) (scaled_pr.comp
    ((bin_pr 4).comp (Series.monomial_pr.comp n) ((tag_pr 7).comp (fst.comp p)))
    ((cos_pr.comp (snd.comp p)).pair ((tag_pr 6).comp (snd.comp p))))

theorem sumCode_pr : Primrec sumCode :=
  list_foldr Primrec.id (const _) (plusPair_pr.comp
    (atomCode_pr.comp (fst.comp .snd)) (snd.comp .snd)).to₂

/- These local closure lemmas follow the bounded query construction in
Scalar.GermProgram. The grouping criterion differs here. -/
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

private theorem ready_primrec (hc : Primrec c) (ht : Primrec t) (hs : Primrec s) :
    Primrec (fun a => ready (c a) (t a) (s a)) := by
  apply all_primrec hs
  unfold Primrec₂
  apply all_primrec (hs.comp fst)
  exact (compared_primrec (hc.comp (fst.comp fst)) (ht.comp (fst.comp fst))
    (snd.comp fst) snd).to₂

private theorem select_pr (hc : Primrec c) (ht : Primrec t) (hs : Primrec s) (hv : Primrec v) :
    Primrec fun a ↦ (s a).filter (fun u ↦ agree (c a) (t a) u (v a)) :=
  filter_primrec hs (agree_primrec (hc.comp .fst) (ht.comp .fst) .snd (hv.comp .fst)).to₂

variable {x : α → ℕ} {l : α → Terms}

private theorem queryCode_pr (hc : Primrec c) (ht : Primrec t) (hx : Primrec x)
    (hl : Primrec l) (hs : Primrec s) (hv : Primrec v) :
    Primrec fun a ↦ queryCode (c a) (t a) (x a) (l a) (s a) (v a) :=
  diffPair_pr.comp (sumCode_pr.comp (select_pr hc ht hl hv))
    (scaled_pr.comp hx (sumCode_pr.comp (select_pr hc ht hs hv)))

private theorem part_pr (g b : Code) (hc : Primrec c) (hx : Primrec x) (ht : Primrec t)
    (hl : Primrec l) (hs : Primrec s) :
    Primrec fun a ↦ part g b (c a) (x a) (t a) (l a) (s a) := by
  have hp := queryCode_pr (hc.comp .fst) (ht.comp .fst) (hx.comp .fst)
    (hl.comp .fst) (hs.comp .fst) (snd (α := α) (β := Germ.Atom))
  have hq := (ht.comp (fst (β := Germ.Atom))).pair (const g)
  have hu := primrec_evaln.comp (hq.pair (fst.comp hp))
  have hv := primrec_evaln.comp (hq.pair (snd.comp hp))
  exact Primrec.cond
    (Primrec.and.comp (ready_primrec hc ht (list_append.comp hl hs))
      (all_primrec hs (Primrec.and.comp (option_isSome.comp hu) (option_isSome.comp hv)).to₂))
    (Primrec.cond (all_primrec hs (Primrec.and.comp
      (Primrec.eq.comp hu (const (some 1))).decide (Primrec.eq.comp hv (const (some 1))).decide).to₂)
      (primrec_evaln.comp ((ht.pair (const b)).pair hx)) (const (some 0))) (const none)

theorem attempt_pr (g b : Code) :
    Primrec fun a : (Code × ℕ) × ℕ ↦ attempt g b a.1.1 a.1.2 a.2 := by
  have h := compile_primrec.comp (snd.comp (fst (α := Code × ℕ) (β := ℕ)))
  exact part_pr g b (fst.comp .fst) (snd.comp .fst) .snd (fst.comp h) (snd.comp h)

end

theorem program (g b : Code) : ∃ c : Code, c.eval = run g b c :=
  fixed_point₂ (f := run g b) (Partrec.rfindOpt (attempt_pr g b).to_comp.to₂)

end Scalar.Recognition
