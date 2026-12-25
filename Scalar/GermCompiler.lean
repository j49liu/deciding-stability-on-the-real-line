import Scalar.GermExpansion

/-! # Primitive recursion for expanding an expression from its input code -/

namespace Scalar.Germ

open Primrec

theorem plus_primrec : Primrec₂ plus :=
  Primrec.ite ((Primrec.eq.comp fst (const 0)).and (Primrec.eq.comp snd (const 0)))
    (const 0) (Primrec₂.natPair.comp (const 2) (Primrec₂.natPair.comp fst snd))

theorem minus_primrec : Primrec₂ minus :=
  Primrec₂.natPair.comp (const 3) (Primrec₂.natPair.comp fst snd)

theorem combine_primrec : Primrec₂ combine := by
  have h₁ : Primrec fun a : Atom => a.2.1 := fst.comp snd
  have h₂ : Primrec fun a : Atom => a.2.2 := snd.comp snd
  have h₃ := fst.comp h₂
  have h₄ := snd.comp h₂
  exact (nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    ((list_append.comp (h₁.comp fst) (h₁.comp snd)).pair
      ((plus_primrec.comp (h₃.comp fst) (h₃.comp snd)).pair
        (plus_primrec.comp (h₄.comp fst) (h₄.comp snd))))

theorem cross_primrec : Primrec₂ cross := by
  unfold Primrec₂ cross
  exact list_flatMap fst
    (list_map (snd.comp fst) (combine_primrec.comp (snd.comp fst) snd).to₂).to₂

theorem copies_primrec : Primrec copies := by
  refine (nat_rec' (β := Terms) .id (const [])
    ((list_cons.comp (const (0,[],0,0)) (snd.comp snd)).to₂)).of_eq ?_
  intro n
  simp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.rec_add_one,ih]
    exact (List.replicate_succ ..).symm

theorem atomSin_primrec : Primrec atomSin := by
  have h : Primrec fun a => ((1:ℕ),([]:List ℕ),(0:ℕ),minus 0 a) :=
    (const 1).pair ((const []).pair ((const 0).pair (minus_primrec.comp (const 0) .id)))
  exact (list_cons.comp h (list_cons.comp ((const 3).pair ((const []).pair ((const 0).pair .id)))
    (const []))).pair (const (copies 2))

theorem atomExp_primrec : Primrec atomExp :=
  (list_cons.comp ((const 0).pair ((const []).pair (Primrec.id.pair (const 0)))) (const [])).pair (const (copies 1))

theorem fracNat_primrec : Primrec fracNat := copies_primrec.pair (const (copies 1))

theorem add_primrec : Primrec₂ add :=
  (list_append.comp (cross_primrec.comp (fst.comp fst) (snd.comp snd))
    (cross_primrec.comp (fst.comp snd) (snd.comp fst))).pair
      (cross_primrec.comp (snd.comp fst) (snd.comp snd))

theorem mul_primrec : Primrec₂ mul :=
  (cross_primrec.comp (fst.comp fst) (fst.comp snd)).pair
    (cross_primrec.comp (snd.comp fst) (snd.comp snd))

theorem sub_primrec : Primrec₂ sub :=
  add_primrec.comp fst (mul_primrec.comp (const ([(2,[],0,0)],copies 1)) snd)

theorem div_primrec : Primrec₂ div :=
  mul_primrec.comp fst ((snd.comp snd).pair (fst.comp snd))

private def variableFrac (i : ℕ) : Frac := ([(0,[i],0,0)], copies 1)

private theorem variable_primrec : Primrec variableFrac :=
  (list_cons.comp ((const 0).pair ((list_cons.comp .id (const [])).pair (const (0,0))))
    (const [])).pair (const (copies 1))

/-- Evaluate one gate using earlier entries for its arithmetic children. -/
def step (n : ℕ) (L : List Frac) : Frac :=
  let t := n.unpair.1
  let x := n.unpair.2
  let a := L.getD x.unpair.1 (fracNat 0)
  let b := L.getD x.unpair.2 (fracNat 0)
  if t = 0 then fracNat x
  else if t = 1 then variableFrac x
  else if t = 2 then add a b
  else if t = 3 then sub a b
  else if t = 4 then mul a b
  else if t = 5 then div a b
  else if t = 6 then atomSin x
  else atomExp x

theorem step_primrec : Primrec₂ step := by
  have ht : Primrec fun p : ℕ × List Frac => p.1.unpair.1 := fst.comp (unpair.comp fst)
  have hx : Primrec fun p : ℕ × List Frac => p.1.unpair.2 := snd.comp (unpair.comp fst)
  have ha := (list_getD (fracNat 0)).comp (Primrec.snd (α := ℕ)) (fst.comp (unpair.comp hx))
  have hb := (list_getD (fracNat 0)).comp (Primrec.snd (α := ℕ)) (snd.comp (unpair.comp hx))
  exact Primrec.ite (Primrec.eq.comp ht (const 0)) (fracNat_primrec.comp hx)
    (Primrec.ite (Primrec.eq.comp ht (const 1)) (variable_primrec.comp hx)
    (Primrec.ite (Primrec.eq.comp ht (const 2)) (add_primrec.comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (const 3)) (sub_primrec.comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (const 4)) (mul_primrec.comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (const 5)) (div_primrec.comp ha hb)
    (Primrec.ite (Primrec.eq.comp ht (const 6))
      (atomSin_primrec.comp hx) (atomExp_primrec.comp hx)))))))

def table : ℕ → List Frac
  | 0 => []
  | n + 1 => table n ++ [step n (table n)]

theorem table_primrec : Primrec table := by
  refine (nat_rec' (β := List Frac) .id (const [])
    ((list_concat.comp (snd.comp snd) (step_primrec.comp (fst.comp snd) (snd.comp snd))).to₂)).of_eq ?_
  intro n
  simp only [id_eq]
  induction n with
  | zero => rfl
  | succ n ih => simp only [table,ih]

theorem length_table (n : ℕ) : (table n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

def compile (n : ℕ) : Frac := step n (table n)

theorem compile_primrec : Primrec compile := step_primrec.comp .id table_primrec

theorem get_table (n i : ℕ) (h : i < n) : (table n).getD i (fracNat 0) = compile i := by
  rw [List.getD_eq_getElem?_getD]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [table]
    by_cases he : i = n
    · subst i
      have h₁ := List.getElem?_concat_length (l := table n) (a := compile n)
      rw [length_table] at h₁
      exact congrArg (fun a => Option.getD a (fracNat 0)) h₁
    · rw [List.getElem?_append_left (by rw [length_table]; omega)]
      exact ih (by omega)

private theorem child₁ (t x y : ℕ) (h : 0 < t) : x < Nat.pair t (Nat.pair x y) := by
  have := Nat.left_le_pair x y
  have := Nat.add_le_pair t (Nat.pair x y)
  omega

private theorem child₂ (t x y : ℕ) (h : 0 < t) : y < Nat.pair t (Nat.pair x y) := by
  have := Nat.right_le_pair x y
  have := Nat.add_le_pair t (Nat.pair x y)
  omega

/-- On a valid code, the table compiler implements the structural expansion. -/
theorem compile_code (a : MExpr) : compile a.code = expand a := by
  induction a with
  | nat n | var | exp | sin =>
    simp [compile,step,MExpr.code,Nat.unpair_pair,expand,variableFrac]
  | add a b ia ib | sub a b ia ib | mul a b ia ib | div a b ia ib =>
    rw [compile,step,MExpr.code]
    simp only [Nat.unpair_pair]
    rw [get_table _ _ (child₁ _ _ _ (by decide)),
      get_table _ _ (child₂ _ _ _ (by decide)),ia,ib]
    simp [expand]

end Scalar.Germ
