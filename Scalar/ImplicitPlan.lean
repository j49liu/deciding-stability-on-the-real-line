import Scalar.Elementary

/-!
# Choosing exponential coordinates in order

Whenever the next argument has a rational dependency at the root, we
lift the dependency using earlier arguments and record the difference.
The lifted span evaluates injectively and every recorded difference
vanishes at the root.
-/

noncomputable section
namespace Scalar.Implicit

def errorTerm (a : R) := ex a - 1 - a

abbrev Alg := Subalgebra GaussQ R

def Closed (x : ℝ) (D : Alg) : Prop :=
  X ∈ D ∧ ∀ a b c : R, a ∈ D → b ∈ D → atPoint x b ≠ 0 → c*b = a → c ∈ D

def Free (x : ℝ) (s : Set R) : Prop :=
  ∀ a ∈ Submodule.span ℚ s, atPoint x a = 0 → a = 0

def Plan (x : ℝ) (K : Alg → Prop) : Prop :=
  ∃ s l : Set R, s.Finite ∧ l.Finite ∧ Free x s ∧ (∀ a ∈ l, atPoint x a = 0) ∧
    ∀ D : Alg, Closed x D → (∀ a ∈ s, ex a ∈ D) → (∀ a ∈ l, errorTerm a ∈ D) →
      s ⊆ D ∧ l ⊆ D ∧ K D

variable {x : ℝ} {K J : Alg → Prop}

theorem Plan.init (x : ℝ) : Plan x (fun _ => True) := by
  refine ⟨∅,∅, Set.finite_empty,Set.finite_empty,?_,by simp,by simp⟩
  simp [Free]

theorem Plan.imp (h : Plan x K) (g : ∀ D, Closed x D → K D → J D) : Plan x J := by
  obtain ⟨s,l,hs,hl,hf,hv,h⟩ := h
  refine ⟨s,l,hs,hl,hf,hv,?_⟩
  intro D hc he hr
  obtain ⟨a,b,c⟩ := h D hc he hr
  exact ⟨a,b,g D hc c⟩

theorem span_mem {s : Set R} {D : Alg} (h : s ⊆ D) :
    ∀ a ∈ Submodule.span ℚ s, a ∈ D := by
  intro a ha
  exact (show Submodule.span ℚ s ≤ (D.restrictScalars ℚ).toSubmodule from
    Submodule.span_le.mpr h) ha

theorem point_smul (q : ℚ) (a : R) (x : ℝ) :
    atPoint x (q • a) = q • atPoint x a :=
  (atPoint x).toLinearMap.restrictScalars ℚ |>.map_smul q a

private theorem Free.insert {s : Set R} (hf : Free x s) (u : R)
    (hu : ¬ ∃ v ∈ Submodule.span ℚ s, atPoint x v = atPoint x u) : Free x (insert u s) := by
  intro a ha he
  obtain ⟨q,v,hv,rfl⟩ := Submodule.mem_span_insert.mp ha
  rw [map_add,point_smul] at he
  by_cases hq : q = 0
  · simp only [hq,zero_smul,zero_add] at he ⊢
    exact hf v hv he
  exfalso
  apply hu
  refine ⟨-q⁻¹ • v,Submodule.smul_mem _ _ hv,?_⟩
  rw [point_smul,eq_neg_of_add_eq_zero_right he,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ hq]

theorem Plan.exp (h : Plan x K) {u : R} (hu : ∀ D, K D → u ∈ D) :
    Plan x (fun D => K D ∧ ex u ∈ D) := by
  obtain ⟨s,l,hs,hl,hf,hv,h⟩ := h
  by_cases hd : ∃ v ∈ Submodule.span ℚ s, atPoint x v = atPoint x u
  · obtain ⟨v,hvs,he⟩ := hd
    refine ⟨insert v s,insert (u-v) l,hs.insert _,hl.insert _,?_,?_,?_⟩
    · have heq : Submodule.span ℚ (insert v s) ≤ Submodule.span ℚ s :=
        Submodule.span_le.mpr (Set.insert_subset hvs Submodule.subset_span)
      exact fun a ha => hf a (heq ha)
    · rintro a (rfl|ha)
      · rw [map_sub, he, sub_self]
      · exact hv a ha
    · intro D hc hd hr
      obtain ⟨h1,h2,h3⟩ := h D hc (fun a ha => hd a (Or.inr ha)) (fun a ha => hr a (Or.inr ha))
      have h4 := span_mem h1 v hvs
      have h5 := D.sub_mem (hu D h3) h4
      refine ⟨Set.insert_subset h4 h1,Set.insert_subset h5 h2,h3,?_⟩
      have h6 := D.add_mem (D.add_mem (hr _ (Set.mem_insert _ _)) h5) D.one_mem
      simp only [errorTerm,sub_add_cancel] at h6
      simpa only [← ex_add,sub_add_cancel] using D.mul_mem h6 (hd _ (Set.mem_insert _ _))
  · refine ⟨insert u s,l,hs.insert _,hl,hf.insert u hd,hv,?_⟩
    intro D hc hd hr
    obtain ⟨h1,h2,h3⟩ := h D hc (fun a ha => hd a (Or.inr ha)) hr
    exact ⟨Set.insert_subset (hu D h3) h1,h2,h3,hd _ (Set.mem_insert _ _)⟩

theorem Plan.expr {a : Expr} (h : Plan x K) (ha : a.Everywhere) :
    Plan x (fun D => K D ∧ term ha ∈ D) := by
  induction a generalizing K with
  | nat n =>
    apply h.imp
    intro D _ hk
    have he : term ha = n := by apply ext; intro t; simp [Expr.eval]
    exact ⟨hk, he ▸ D.natCast_mem n⟩
  | var => exact h.imp (fun _ hc hk => ⟨hk,hc.1⟩)
  | add a b h1 h2 =>
    have fa : a.Everywhere := fun t => (ha t).1
    have fb : b.Everywhere := fun t => (ha t).2
    apply (h2 (h1 h fa) fb).imp
    rintro D hc ⟨⟨hk,ha'⟩,hb'⟩
    refine ⟨hk,?_⟩
    have he : term ha = term fa + term fb := by apply ext; intro t; simp [Expr.eval]
    exact he ▸ D.add_mem ha' hb'
  | sub a b h1 h2 =>
    have fa : a.Everywhere := fun t => (ha t).1
    have fb : b.Everywhere := fun t => (ha t).2
    apply (h2 (h1 h fa) fb).imp
    rintro D hc ⟨⟨hk,ha'⟩,hb'⟩
    refine ⟨hk,?_⟩
    have he : term ha = term fa - term fb := by apply ext; intro t; simp [Expr.eval]
    exact he ▸ D.sub_mem ha' hb'
  | mul a b h1 h2 =>
    have fa : a.Everywhere := fun t => (ha t).1
    have fb : b.Everywhere := fun t => (ha t).2
    apply (h2 (h1 h fa) fb).imp
    rintro D hc ⟨⟨hk,ha'⟩,hb'⟩
    refine ⟨hk,?_⟩
    have he : term ha = term fa * term fb := by apply ext; intro t; simp [Expr.eval]
    exact he ▸ D.mul_mem ha' hb'
  | div a b h1 h2 =>
    have fa : a.Everywhere := fun t => (ha t).1
    have fb : b.Everywhere := fun t => (ha t).2.1
    apply (h2 (h1 h fa) fb).imp
    rintro D hc ⟨⟨hk,ha'⟩,hb'⟩
    refine ⟨hk,?_⟩
    refine hc.2 _ _ _ ha' hb' (by simpa using (ha x).2.2) ?_
    apply ext
    intro t
    simp [Expr.eval, (ha t).2.2]
  | exp a ih =>
    have fa : a.Everywhere := ha
    apply ((ih h fa).exp (u := term fa) (fun D hk => hk.2)).imp
    intro D hc hk
    have he : term ha = ex (term fa) := by apply ext; intro t; simp [Expr.eval]
    exact ⟨hk.1.1,he ▸ hk.2⟩
  | sin a ih =>
    have fa : a.Everywhere := ha
    let i := algebraMap GaussQ R imag
    have hi (D : Alg) : i ∈ D := D.algebraMap_mem _
    have h1 := (ih h fa).exp (u := term fa * i) (fun D hk => D.mul_mem hk.2 (hi D))
    have h2 := h1.exp (u := -term fa * i) (fun D hk => D.mul_mem (D.neg_mem hk.1.2) (hi D))
    apply h2.imp
    rintro D hc ⟨⟨⟨hk,_⟩,hp⟩,hn⟩
    refine ⟨hk,hc.2 _ (1+1) _ (D.mul_mem (D.sub_mem hn hp) (hi D)) (D.add_mem D.one_mem D.one_mem)
      (by rw [map_add,map_one]; norm_num) ?_⟩
    apply ext
    intro t
    simp only [map_mul, map_add, map_one, map_neg, map_sub, ex_apply, i, imag_eval, term_eval]
    norm_num [Expr.eval,Complex.sin]

end Scalar.Implicit
