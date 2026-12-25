import Scalar.TubeSyntax

/-!
# Finite proofs of tube assertions

Each row cites finitely many earlier rows as premises. Separate proofs
can be concatenated without changing the premises of any inference.
-/

namespace Scalar.Tail.Tubes
open Search Primrec

abbrev Goal := ℕ × MExpr
abbrev Row := RBox × List Goal × Goal
abbrev Rule := Row → Prop
abbrev Derivation := RBox × List Goal

def Valid (R : Rule) (D : Derivation) : Prop :=
  ∀ i ∈ List.range D.2.length, ∃ l : List Goal, (∀ g ∈ l, g ∈ D.2.take i) ∧
    R (D.1,l,D.2.getD i default)

def Provable (R : Rule) (W : RBox) (g : Goal) : Prop :=
  ∃ l, Valid R (W,l) ∧ g ∈ l

variable {R : Rule} {W : RBox} {l s : List Goal} {g : Goal}

theorem valid_re (h : REPred R) : REPred (Valid R) := by
  apply every (P := fun D i => ∃ l : List Goal, (∀ g ∈ l, g ∈ D.2.take i) ∧
    R (D.1,l,D.2.getD i default)) (list_range.comp (list_length.comp snd))
  apply someR (P := fun (p : Derivation × ℕ) l => (∀ g ∈ l, g ∈ p.1.2.take p.2) ∧
    R (p.1.1,l,p.1.2.getD p.2 default))
  exact both (every (P := fun (p : (Derivation × ℕ) × List Goal) g => g ∈ p.1.1.2.take p.1.2) snd
    (mem_re snd (list_take.comp (snd.comp (fst.comp fst)) (snd.comp (fst.comp (fst.comp fst))))))
    (pre h ((fst.comp (fst.comp fst)).pair (snd.pair
      ((list_getD default).comp (snd.comp (fst.comp fst)) (snd.comp fst)))))

theorem provable_re (h : REPred R) : REPred (fun p : RBox × Goal => Provable R p.1 p.2) := by
  apply someR (P := fun (p : RBox × Goal) l => Valid R (p.1,l) ∧ p.2 ∈ l)
  exact both (pre (valid_re h) ((fst.comp fst).pair snd)) (mem_re (snd.comp fst) snd)

theorem Valid.append (hl : Valid R (W,l)) (hs : Valid R (W,s)) : Valid R (W,l ++ s) := by
  simp only [Valid,List.mem_range,List.length_append] at *
  intro i hi
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h,List.take_append_of_le_length h.le]
    exact hl _ h
  obtain ⟨P,hP,hR⟩ := hs (i-l.length) (by omega)
  refine ⟨P,fun a ha => ?_,?_⟩
  · rw [List.take_append]
    exact List.mem_append_right _ (hP a ha)
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    exact hR

theorem Valid.add (hl : Valid R (W,l)) (hs : ∀ a ∈ s, a ∈ l) (hr : R (W,s,g)) :
    Valid R (W,l ++ [g]) := by
  simp only [Valid,List.mem_range,List.length_append,List.length_singleton] at *
  intro i hi
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h,List.take_append_of_le_length h.le]
    exact hl _ h
  obtain rfl : i = l.length := by omega
  rw [List.take_append_of_le_length le_rfl,List.take_length,
    List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl]
  exact ⟨s,hs,by simpa using hr⟩

theorem collect (h : ∀ a ∈ s, Provable R W a) :
    ∃ l, Valid R (W,l) ∧ ∀ a ∈ s, a ∈ l := by
  induction s with
  | nil => exact ⟨[],by simp [Valid],by simp⟩
  | cons a s ih =>
    obtain ⟨l,hl,ha⟩ := h a List.mem_cons_self
    obtain ⟨l',hl',hs⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨_,hl.append hl',?_⟩
    rw [List.forall_mem_cons]
    exact ⟨List.mem_append_left _ ha,fun b hb => List.mem_append_right _ (hs b hb)⟩

theorem derive (hs : ∀ a ∈ s, Provable R W a) (hr : R (W,s,g)) : Provable R W g := by
  obtain ⟨l,h,h'⟩ := collect hs
  exact ⟨_,h.add h' hr,by simp⟩

theorem Provable.sound {P : Goal → Prop} (h : Provable R W g)
    (step : ∀ l g, (∀ a ∈ l, P a) → R (W,l,g) → P g) : P g := by
  obtain ⟨l,hl,hg⟩ := h
  simp only [Valid,List.mem_range] at hl
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hg
  clear hg
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨s,hs,hr⟩ := hl i hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at hr
    refine step _ _ (fun a ha => ?_) hr
    obtain ⟨j,hj,rfl⟩ := List.mem_take_iff_getElem.mp (hs _ ha)
    exact ih j (lt_min_iff.mp hj).1 (lt_min_iff.mp hj).2

end Scalar.Tail.Tubes
