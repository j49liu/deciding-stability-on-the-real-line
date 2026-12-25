import Mathlib

/-! # Integer row operations

A pair of naturals represents their difference. Pivoting multiplies the surviving
rows by the pivot before subtracting, so division is unnecessary. -/

namespace Scalar.Relations

abbrev Entry := ℕ × ℕ
abbrev Row := List Entry
abbrev Mat := List Row

def val (z : Entry) : ℚ := (z.1 : ℚ) - z.2
def vec (n : ℕ) (r : Row) : Fin n → ℚ := fun i => val (r.getD i.val (0,0))
def annihilates (n : ℕ) (rows : Mat) (q : Fin n → ℚ) :=
  ∀ r ∈ rows, ∑ i, q i * vec n r i = 0

namespace Program

def plus (a b : Entry) : Entry := (a.1 + b.1, a.2 + b.2)
def minus (a b : Entry) : Entry := (a.1 + b.2, a.2 + b.1)
def times (a b : Entry) : Entry := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def dot (n : ℕ) (a b : Row) : Entry :=
  (List.range n).foldr (fun i s => plus (times (a.getD i (0,0)) (b.getD i (0,0))) s) (0,0)

def hits (n : ℕ) (r b : Row) := !(decide ((dot n b r).1 = (dot n b r).2))

def unit (n j : ℕ) : Row :=
  (List.range n).map fun i => bif decide (i = j) then (1,0) else (0,0)

def initial (n : ℕ) : Mat := (List.range n).map (unit n)

def combine (n : ℕ) (r p b : Row) : Row :=
  (List.range n).map fun i =>
    minus (times (dot n p r) (b.getD i (0,0))) (times (dot n b r) (p.getD i (0,0)))

def other (B : Mat) (p : Row) := B.filter fun b => !(decide (b = p))

def project (n : ℕ) (r : Row) (B : Mat) (p : Row) :=
  (other B p).map (combine n r p)

def step (n : ℕ) (r : Row) (B : Mat) : Mat :=
  Option.casesOn (B.find? (hits n r)) B (project n r B)

def solve (n : ℕ) (rows : Mat) := rows.foldr (step n) (initial n)

open Primrec

theorem plus_pr : Primrec₂ plus :=
  (pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (nat_add.comp (snd.comp fst) (snd.comp snd))).to₂

theorem minus_pr : Primrec₂ minus :=
  (pair (nat_add.comp (fst.comp fst) (snd.comp snd))
    (nat_add.comp (snd.comp fst) (fst.comp snd))).to₂

theorem times_pr : Primrec₂ times :=
  (pair (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd)))).to₂

variable {α : Type} [Primcodable α] {n : α → ℕ} {a b p r : α → Row} {B : α → Mat}

theorem dot_pr (hn : Primrec n) (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => dot (n x) (a x) (b x)) :=
  list_foldr (list_range.comp hn) (const (0,0)) (plus_pr.comp
    (times_pr.comp ((list_getD _).comp (ha.comp fst) (fst.comp snd))
      ((list_getD _).comp (hb.comp fst) (fst.comp snd))) (snd.comp snd)).to₂

theorem hits_pr (hn : Primrec n) (hr : Primrec r) (hb : Primrec b) :
    Primrec (fun x => hits (n x) (r x) (b x)) := by
  have h := dot_pr hn hb hr
  exact Primrec.not.comp (Primrec.eq.comp (fst.comp h) (snd.comp h)).decide

theorem unit_pr : Primrec₂ unit :=
  (list_map (list_range.comp fst) (Primrec.cond
    (Primrec.eq.comp snd (snd.comp fst)).decide (const (1,0)) (const (0,0))).to₂).to₂

theorem initial_pr : Primrec initial :=
  list_map list_range unit_pr

theorem combine_pr (hn : Primrec n) (hr : Primrec r) (hp : Primrec p) (hb : Primrec b) :
    Primrec (fun x => combine (n x) (r x) (p x) (b x)) :=
  list_map (list_range.comp hn) (minus_pr.comp
    (times_pr.comp ((dot_pr hn hp hr).comp fst) ((list_getD _).comp (hb.comp fst) snd))
    (times_pr.comp ((dot_pr hn hb hr).comp fst) ((list_getD _).comp (hp.comp fst) snd))).to₂

theorem other_pr : Primrec₂ other := by
  let g (x : Mat × Row) (y : Row × Mat) :=
    bif decide (y.1 = x.2) then y.2 else y.1 :: y.2
  have hg : Primrec₂ g := (Primrec.cond
    (Primrec.eq.comp (fst.comp snd) (snd.comp fst)).decide (snd.comp snd)
    (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂
  apply (list_foldr fst (const []) hg).to₂.of_eq
  intro B p
  induction B with
  | nil => rfl
  | cons b B ih =>
    change (bif decide (b = p) then _ else _) = _
    by_cases he : b = p
    · simpa [g,other,he] using ih
    · simp_all [g,other]

theorem project_pr (hn : Primrec n) (hr : Primrec r) (hB : Primrec B) (hp : Primrec p) :
    Primrec (fun x => project (n x) (r x) (B x) (p x)) :=
  list_map (other_pr.comp hB hp)
    (combine_pr (hn.comp fst) (hr.comp fst) (hp.comp fst) snd).to₂

theorem step_pr (hn : Primrec n) (hr : Primrec r) (hB : Primrec B) :
    Primrec (fun x => step (n x) (r x) (B x)) := by
  have hf : Primrec (fun x => (B x).find? (hits (n x) (r x))) := by
    simp_rw [List.find?_eq_getElem?_findIdx]
    exact list_getElem?.comp hB (list_findIdx hB (hits_pr (hn.comp fst) (hr.comp fst) snd).to₂)
  exact option_casesOn hf hB (project_pr (hn.comp fst) (hr.comp fst) (hB.comp fst) snd).to₂

theorem solve_pr : Primrec₂ solve :=
  (list_foldr snd (initial_pr.comp fst)
    (step_pr (fst.comp fst) (fst.comp snd) (snd.comp snd)).to₂).to₂

end Program
end Scalar.Relations
