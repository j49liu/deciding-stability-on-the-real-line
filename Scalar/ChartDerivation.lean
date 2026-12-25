import Scalar.TubeSyntax

/-!
# Finite derivations of enumerable rules

A rule has a list of premises and a conclusion. In a derivation the
premises of each rule appear strictly later. If rule instances are
recursively enumerable, so are the derivable conclusions.
-/

namespace Scalar.Tail.Asymptotic.Face
open Primrec Search Machine

variable {X Y : Type} [Primcodable X] [Primcodable Y]

def generated (f : Y → X) (p : Y → Prop) (x : X) := ∃ y, p y ∧ f y = x

theorem generated_re [Inhabited Y] {f : Y → X} {p : Y → Prop} (hf : Primrec f) (hp : REPred p) :
    REPred (generated f p) := by
  unfold generated
  apply Tubes.someR
  exact both (pre hp snd) (Primrec.eq.comp (hf.comp snd) fst).computablePred.to_re

theorem true_re (X : Type) [Primcodable X] : REPred (fun _ : X => True) :=
  ((Primrec.eq.comp (Primrec.id (α := X)) .id).computablePred.to_re).of_eq fun _ => by simp

theorem member_pr : PrimrecRel (fun (x : X) l => x ∈ (l : List X)) :=
  (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun x => by simp

namespace Derivation

variable [Inhabited X] {R : List X × X → Prop} {l m : List X} {x : X}

def line (R : List X × X → Prop) (x : X) (l : List X) : Prop :=
  ∃ p : List X, R (p,x) ∧ ∀ a ∈ p, a ∈ l

def valid (R : List X × X → Prop) (l : List X) : Prop :=
  ∀ i ∈ List.range l.length, line R (l.getD i default) (l.drop (i+1))

def derives (R : List X × X → Prop) (x : X) : Prop :=
  ∃ l : List X, valid R l ∧ x ∈ l

omit [Primcodable X] in
theorem valid_cons : valid R (x::l) ↔ line R x l ∧ valid R l := by
  simp only [valid,List.mem_range,List.length_cons]
  constructor
  · intro h
    exact ⟨h 0 (by omega),fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨h,h'⟩ (i|i) hi
    · exact h
    · exact h' i (by omega)

omit [Primcodable X] in
theorem valid.append (h : valid R l) (k : valid R m) : valid R (l++m) := by
  induction l with
  | nil => exact k
  | cons a l ih =>
    obtain ⟨⟨p,hp,hp'⟩,hl⟩ := valid_cons.mp h
    exact valid_cons.mpr ⟨⟨p,hp,fun b hb => List.mem_append_left _ (hp' b hb)⟩,ih hl⟩

omit [Primcodable X] in
theorem step (hr : R (l,x)) (h : ∀ a ∈ l, derives R a) : derives R x := by
  have aux (p : List X) (hp : ∀ a ∈ p, derives R a) :
      ∃ q, valid R q ∧ ∀ a ∈ p, a ∈ q := by
    induction p with
    | nil => exact ⟨[],by simp [valid],by simp⟩
    | cons a p ih =>
      obtain ⟨u,hu,ha⟩ := hp a (by simp)
      obtain ⟨v,hv,hv'⟩ := ih (fun b hb => hp b (by simp [hb]))
      refine ⟨u++v,hu.append hv,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact List.mem_append_left _ ha
      · exact List.mem_append_right _ (hv' b hb)
  obtain ⟨q,hq,hq'⟩ := aux l h
  exact ⟨x::q,valid_cons.mpr ⟨⟨l,hr,hq'⟩,hq⟩,by simp⟩

omit [Primcodable X] in
theorem sound {P : X → Prop} (h : derives R x)
    (hs : ∀ l x, R (l,x) → (∀ a ∈ l, P a) → P x) : P x := by
  obtain ⟨l,hl,hx⟩ := h
  induction l generalizing x with
  | nil => simp at hx
  | cons y l ih =>
    obtain ⟨⟨p,hp,hp'⟩,hl'⟩ := valid_cons.mp hl
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hs p _ hp (fun a ha => ih hl' (hp' a ha))
    · exact ih hl' hx

theorem re (hr : REPred R) : REPred (derives R) := by
  have hline : REPred (fun p : List X × X => line R p.2 p.1) := by
    unfold line
    apply Tubes.someR
    exact both (pre hr (snd.pair (snd.comp fst)))
      ((member_pr.forall_mem_list.comp snd (fst.comp fst)).computablePred.to_re)
  have hv : REPred (valid R) :=
    every (P := fun (l : List X) i => line R (l.getD i default) (l.drop (i+1)))
      (list_range.comp list_length) (pre (f := fun p : List X × ℕ => (p.1.drop (p.2+1),p.1.getD p.2 default)) hline ((list_drop.comp (succ.comp snd) fst).pair
        ((list_getD _).comp fst snd)))
  unfold derives
  apply Tubes.someR
  exact both (pre hv snd) (member_pr.comp fst snd).computablePred.to_re

end Derivation
end Scalar.Tail.Asymptotic.Face
