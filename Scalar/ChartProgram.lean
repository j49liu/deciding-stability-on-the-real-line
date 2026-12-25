import Scalar.ChartCertificate

/-!
# Computing the minimal support and the split charts

Search over finite lists and time bounds for a valid certificate.
Dickson's lemma supplies a list, and only finitely many tests need to
finish for that list. Once the list is known, a primitive recursive fold
computes the chart assigned to each minimal index.
-/

namespace Scalar.Tail.Chart

open Primrec

section Lists
variable {A B : Type} [Primcodable A] [Primcodable B]

private theorem all_pr {l : A → List B} {p : A → B → Bool} (hl : Primrec l)
    (hp : Primrec₂ p) : Primrec (fun a => (l a).all (p a)) := by
  refine (list_foldr hl (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro a
  dsimp only
  induction l a with
  | nil => rfl
  | cons b s ih => simp [ih]

private theorem filter_pr {l : A → List B} {p : A → B → Bool} (hl : Primrec l)
    (hp : Primrec₂ p) : Primrec (fun a => (l a).filter (p a)) := by
  refine (list_foldr hl (const [])
    (Primrec.cond (hp.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq ?_
  intro a
  exact (List.filter_eq_foldr (p a) (l a)).symm

private theorem dedup_pr [DecidableEq A] : Primrec (List.dedup (α := A)) := by
  let step (p : A × List A) :=
    bif p.2.all (· != p.1) then p.1 :: p.2 else p.2
  have hstep : Primrec step :=
    Primrec.cond (all_pr snd (Primrec.not.comp (Primrec.beq.comp snd (fst.comp fst))).to₂)
      (list_cons.comp fst snd) snd
  refine (list_foldr Primrec.id (const []) (hstep.comp snd).to₂).of_eq ?_
  intro l
  simp only [id_eq]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons,ih,List.dedup_cons']
    by_cases ha : a ∈ l.dedup
    · have hh : (l.dedup.all (· != a)) = false := by
        simp only [List.all_eq_false]
        exact ⟨a,ha,by simp⟩
      simp only [step,hh,Bool.cond_false,ite_eq_left ha]
    · have hh : (l.dedup.all (· != a)) = true := by
        rw [List.all_eq_true]
        exact fun b hb => bne_iff_ne.mpr fun he => ha (he ▸ hb)
      simp only [step,hh,Bool.cond_true,ite_eq_right ha]

end Lists

variable {ι C R : Type} [Fintype ι] [Primcodable (Index ι)] [Primcodable C]

structure Effective (o : Ops ι C) (z : Tests C) : Prop where
  shift : Primrec₂ o.shift
  place : Primrec₂ o.place
  sub : Primrec₂ o.sub
  empty : Primrec₂ z.empty
  nonzero : Primrec₂ z.nonzero

namespace Effective

variable {o : Ops ι C} {z : Tests C} (e : Effective o z)

include e in
omit [Fintype ι] in
theorem rest : Primrec₂ o.rest :=
  e.sub.comp snd (e.place.comp fst (e.shift.comp fst snd))

include e in
omit [Fintype ι] in
theorem remove : Primrec₂ o.remove :=
  list_foldr fst snd (e.rest.comp (fst.comp snd) (snd.comp snd)).to₂

include e in
theorem verify {A : Type} [Primcodable A] {c : A → C} {l : A → List (Index ι)} {t : A → ℕ}
    (hc : Primrec c) (hl : Primrec l) (ht : Primrec t) :
    Primrec (fun a => z.verify o (c a) (l a) (t a)) := by
  apply Primrec.and.comp (e.empty.comp ht (e.remove.comp hl hc))
  apply all_pr hl
  unfold Primrec₂
  exact e.nonzero.comp (ht.comp fst) (e.shift.comp snd
    (e.remove.comp (filter_pr (hl.comp fst)
      (Primrec.not.comp (Primrec.beq.comp snd (snd.comp fst))).to₂) (hc.comp fst)))

private def advance (o : Ops ι C) (β : Index ι) (p : Bool × C) (i : Index ι) : Bool × C :=
  bif p.1 then p else if i = β then (true, o.shift β p.2) else (false,o.rest i p.2)

omit [Primcodable (Index ι)] [Primcodable C] in
private theorem part_fold (l : List (Index ι)) (c : C) (β : Index ι) :
    (l.foldl (advance o β) (false,c)).2 = o.part l c β := by
  induction l generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,Ops.part]
    by_cases he : i = β
    · simp only [advance,Bool.cond_false,ite_eq_left he]
      have done (s : List (Index ι)) (d : C) :
          s.foldl (advance o β) (true,d) = (true,d) := by
        induction s with
        | nil => rfl
        | cons _ _ ih => exact ih
      exact congrArg Prod.snd (done l _)
    · exact (show advance o β (false,c) i = (false,o.rest i c) from by
        simp [advance,he]) ▸ (by rw [ite_eq_right he]; exact ih _)

include e in
theorem part : Primrec (fun p : (List (Index ι) × C) × Index ι => o.part p.1.1 p.1.2 p.2) := by
  refine (snd.comp (list_foldl (fst.comp fst) ((const false).pair (snd.comp fst))
    (h := fun a p => advance o a.2 p.1 p.2) ?_)).of_eq (fun p => part_fold _ _ _)
  exact Primrec.cond (fst.comp (fst.comp snd)) (fst.comp snd)
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (snd.comp fst))
      ((const true).pair (e.shift.comp (snd.comp fst) (snd.comp (fst.comp snd))))
      ((const false).pair (e.rest.comp (snd.comp snd) (snd.comp (fst.comp snd)))))

private def candidate (n : ℕ) : List (Index ι) :=
  ((Encodable.decode n.unpair.1).getD ([] : List (Index ι))).dedup

private theorem candidate_pr : Primrec (candidate (ι := ι)) :=
  dedup_pr.comp (option_getD.comp (Primrec.decode.comp (fst.comp Primrec.unpair)) (const []))

def trial (o : Ops ι C) (z : Tests C) (c : C) (n : ℕ) : Option (List (Index ι)) :=
  bif z.verify o c (candidate n) n.unpair.2 then some (candidate n) else none

include e in
theorem trial_pr : Primrec₂ (trial o z) :=
  Primrec.cond (e.verify fst (candidate_pr.comp snd) (snd.comp (unpair.comp snd)))
    (option_some.comp (candidate_pr.comp snd)) (const none)

variable [AddCommGroup R] {coeff : C → Index ι → R}

include e in
/-- Relative to the indicated operations and identity tests, the finite
list of minimal terms is a total computable function. -/
theorem support (ho : o.Correct coeff) (hz : z.Correct coeff) :
    ∃ f : C → List (Index ι), Computable f ∧
      ∀ c, (f c).Nodup ∧ Ops.ValidList coeff c (f c) := by
  have hp := Partrec.rfindOpt e.trial_pr.to_comp.to₂
  have hd (c : C) : (Nat.rfindOpt (trial o z c)).Dom := by
    obtain ⟨t,ht⟩ := (hz.complete ho c).exists
    let l := (minima (coeff c)).toList
    rw [Nat.rfindOpt_dom]
    refine ⟨Nat.pair (Encodable.encode l) t,l,?_⟩
    have hn : l.dedup = l := List.dedup_eq_self.mpr (Finset.nodup_toList _)
    simp only [trial,candidate,Nat.unpair_pair,Encodable.encodek,Option.getD_some,hn,
      Option.mem_def]
    change (bif z.verify o c l t then some l else none) = some l
    rw [show z.verify o c l t = true from ht]
    rfl
  refine ⟨fun c => _ ,hp.of_eq (fun c => (Part.some_get (hd c)).symm),?_⟩
  intro c
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hd c))
  cases he : z.verify o c (candidate n) n.unpair.2 with
  | false => simp [trial,he] at hn
  | true =>
    simp only [trial,he,Bool.cond_true,Option.mem_def,Option.some.injEq] at hn
    dsimp only
    rw [← hn]
    exact ⟨List.nodup_dedup _,hz.sound ho he⟩

end Effective
end Scalar.Tail.Chart
