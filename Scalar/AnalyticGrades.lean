import Scalar.AnalyticProjection

/-!
# Linear independence modulo regular differences

Each finite family of exponents lies in a common tower satisfying the
projection property. The quotient criterion below compares two sums
one equivalence class of arguments at a time.
-/
noncomputable section
namespace Scalar.Right.Projection

open Differential Descent
open scoped Classical
local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K

def Graded (B : Fld) (P : Fld → Prop) :=
  ∃ S E, Tower B S E ∧ Projects E ∧ P S

variable {a b : Expr} {B : Fld} {P Q : Fld → Prop}

theorem Graded.init (h : B ≤ M) : Graded B (fun _ ↦ True) :=
  ⟨B,M,Tower.init h,initial,trivial⟩

theorem Graded.imp (h : Graded B P) (f : ∀ S, B ≤ S → P S → Q S) : Graded B Q := by
  obtain ⟨S,E,t,pr,h⟩ := h
  exact ⟨S,E,t,pr,f S t.small h⟩

theorem Graded.exp {z : A} (h : Graded B P) (hb : ExpClosed B) (hp : Persistent P)
    (ha : ∀ S, B ≤ S → P S → j z ∈ S) :
    Graded B (fun S => P S ∧ j (Exp z) ∈ S) := by
  obtain ⟨S,E,t,pr,h⟩ := h
  have hv := ha _ t.small h
  by_cases ht : IsAlgebraic E (j (Exp z))
  · exact ⟨S,E,t,pr,h,t.algebraic hb hv ht⟩
  · exact ⟨_,_,t.extend hv ht,extend t hv ht pr,hp (base_le _ _) h,
      by simpa using gen_mem S (roots z) 1⟩

/-- The recursion follows Built.expr while retaining the projection
invariant at each transcendental step. -/
theorem Graded.expr (hex : ExpClosed B) (hi : j I ∈ B) (hx : X ∈ B)
    (ha : a.Regular) (hp : Persistent P) (h : Graded B P) :
    Graded B (fun S => P S ∧ j (elt ha) ∈ S) := by
  induction a generalizing P with
  | var => exact h.imp fun S hS hk => ⟨hk,hS hx⟩
  | nat n =>
    have he : j (elt ha) = n := by
      have h1 : elt ha = coeff n := by
        apply (germ_eq (hg := Smooth.const (n:ℂ))).mpr
        filter_upwards with t; simp [Expr.eval]
      rw [h1,map_natCast,map_natCast]
    exact h.imp fun S _ hk => ⟨hk,he ▸ S.natCast_mem n⟩
  | add a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_add fa fb ha) ▸ S.add_mem h1 h2⟩
  | sub a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_sub fa fb ha) ▸ S.sub_mem h1 h2⟩
  | mul a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_mul fa fb ha) ▸ S.mul_mem h1 h2⟩
  | div a b iha ihb =>
    have fa : a.Regular := fun t ht => (ha t ht).1
    have fb : b.Regular := fun t ht => (ha t ht).2.1
    have h := ihb fb (hp.and_mem _) (iha fa hp h)
    apply h.imp
    rintro S _ ⟨⟨hk,h1⟩,h2⟩
    exact ⟨hk,(elt_div fa fb ha) ▸ S.div_mem h1 h2⟩
  | exp a ih =>
    have fa : a.Regular := ha
    have h1 := (ih fa hp h).exp (z := elt fa) hex (hp.and_mem _) (fun _ _ k => k.2)
    exact h1.imp fun S _ hk => ⟨hk.1.1,by rw [elt_exp fa ha]; exact hk.2⟩
  | sin a ih =>
    have fa : a.Regular := ha
    have h1 := (ih fa hp h).exp (z := elt fa * I) hex (hp.and_mem _) (fun S hS k => by
      rw [map_mul]; exact S.mul_mem k.2 (hS hi))
    have h2 := h1.exp (z := -elt fa * I) hex ((hp.and_mem _).and_mem _) (fun S hS k => by
      rw [map_mul,map_neg]; exact S.mul_mem (S.neg_mem k.1.2) (hS hi))
    apply h2.imp
    rintro S hS ⟨⟨⟨hk,_⟩,h1⟩,h2⟩
    refine ⟨hk,?_⟩
    rw [elt_sin fa ha]
    exact S.div_mem (S.mul_mem (S.sub_mem h2 h1) (hS hi)) (by simp)

def Elementary (z : A) := ∃ a b : Expr, ∃ ha : a.Regular, ∃ hb : b.Regular,
  z = elt ha + elt hb * I

theorem Graded.terms {ι : Type} (l : List ι) (u : ι → A)
    (hu : ∀ i ∈ l, Elementary (u i)) :
    Graded Right.B (fun S ↦ ∀ i ∈ l, j (u i) ∈ S ∧ j (Exp (u i)) ∈ S) := by
  induction l with
  | nil => exact (Graded.init B_le_M).imp fun _ _ _ _ h ↦ (List.not_mem_nil h).elim
  | cons i l ih =>
    obtain ⟨a,b,ha,hb,he⟩ := hu i (by simp)
    have h := ih (fun v hv ↦ hu v (List.mem_cons_of_mem _ hv))
    have hp : Persistent (fun S ↦ ∀ v ∈ l, j (u v) ∈ S ∧ j (Exp (u v)) ∈ S) :=
      fun _ _ h he i hi ↦ ⟨h (he i hi).1,h (he i hi).2⟩
    have h₁ := h.expr exp_mem_B I_mem_B X_mem_B ha hp
    have h₂ := h₁.expr exp_mem_B I_mem_B X_mem_B hb (hp.and_mem _)
    have h₃ : Graded Right.B (fun S ↦
        (∀ v ∈ l, j (u v) ∈ S ∧ j (Exp (u v)) ∈ S) ∧ j (u i) ∈ S) := by
      apply h₂.imp
      intro S hs h
      refine ⟨h.1.1,?_⟩
      rw [he,map_add,map_mul]
      exact S.add_mem h.1.2 (S.mul_mem h.2 (hs I_mem_B))
    apply (h₃.exp (z := u i) exp_mem_B (hp.and_mem _) (fun _ _ k ↦ k.2)).imp
    intro S _ h v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨h.1.2,h.2⟩
    · exact h.1.1 v hv

end Scalar.Right.Projection
