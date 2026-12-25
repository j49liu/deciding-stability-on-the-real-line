import Scalar.Schanuel

/-!
# Local division with at most one dependent coordinate

An elementary expression is reduced to a rational expression in a finite
family of coordinates. If all but one of the coordinate values are
algebraically independent, any relation among them is a multiple of
a single relation after clearing denominators nonzero at the point.
-/
noncomputable section

namespace Scalar.Implicit
open Polynomial

variable {A : Type} [CommRing A] (e : A →+* ℂ)

private theorem poly_principal {B : Type} [CommRing B] (φ : B[X] →+* A)
    (hinj : Function.Injective ((e.comp φ).comp C)) :
    ∃ P : A, e P = 0 ∧ ∀ f ∈ φ.range, e f = 0 →
      ∃ d c : A, e d ≠ 0 ∧ d * f = c * P := by
  classical
  by_cases h : ∃ n : ℕ, ∃ p : B[X], p ≠ 0 ∧ e (φ p) = 0 ∧ p.natDegree = n
  · obtain ⟨p,hp,hep,hdeg⟩ := Nat.find_spec h
    have hmin (q : B[X]) (hq : q ≠ 0) (heq : e (φ q) = 0) : p.natDegree ≤ q.natDegree :=
      hdeg.le.trans (Nat.find_min' h ⟨q,hq,heq,rfl⟩)
    have hc (a : B) (ha : a ≠ 0) : e (φ (C a)) ≠ 0 := by
      intro he
      apply ha
      apply hinj
      simpa using he
    refine ⟨φ p, hep, ?_⟩
    rintro _ ⟨q,rfl⟩ heq
    induction q using (measure (fun q : B[X] => q.natDegree)).wf.induction with
    | h q ih =>
      by_cases hq : q = 0
      · exact ⟨1,0,by simp,by simp [hq]⟩
      have hpos : 0 < q.natDegree := by
        by_contra! hz
        have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hz)
        exact hc _ (show q.coeff 0 ≠ 0 from fun hh => hq (he.trans (by simp [hh])))
          (by rwa [← he])
      have hle := hmin q hq heq
      have hlt := natDegree_cancelLeads_lt_of_natDegree_le_natDegree hle hpos
      obtain ⟨d,c,hd,he⟩ := ih (p.cancelLeads q) hlt (by simp [cancelLeads,hep,heq])
      simp only [cancelLeads, tsub_eq_zero_iff_le.mpr hle, pow_zero, mul_one,
        map_sub, map_mul] at he
      refine ⟨d * φ (C p.leadingCoeff),
        c + d * (φ (C q.leadingCoeff) * φ (X ^ (q.natDegree - p.natDegree))),
        by rw [map_mul]; exact mul_ne_zero hd (hc _ (leadingCoeff_ne_zero.mpr hp)), ?_⟩
      linear_combination he
  · refine ⟨0,map_zero _,?_⟩
    rintro _ ⟨p,rfl⟩ he
    have hp : p = 0 := by_contra fun hn => h ⟨_,p,hn,he,rfl⟩
    exact ⟨1,0,by simp,by simp [hp]⟩

variable [Algebra GaussQ A]

set_option maxHeartbeats 900000 in
private theorem one_extra (v : A →ₐ[GaussQ] ℂ)
    {ι : Type} (z : ι → A) (hi : AlgebraicIndependent GaussQ (v ∘ z)) (w : A) :
    ∃ P : A, v P = 0 ∧ ∀ f ∈ Algebra.adjoin GaussQ (insert w (Set.range z)), v f = 0 →
      ∃ d c : A, v d ≠ 0 ∧ d * f = c * P := by
  let ψ := MvPolynomial.aeval (R := GaussQ) z
  let φ := eval₂RingHom ψ.toRingHom w
  have hc (p : MvPolynomial ι GaussQ) : φ (C p) = ψ p := by
    change eval₂ ψ.toRingHom w (C p) = _
    rw [eval₂_C]; rfl
  have hinj : Function.Injective ((v.toRingHom.comp φ).comp C) := by
    intro a b h
    change v (φ (C a)) = v (φ (C b)) at h
    rw [hc,hc] at h
    change v.comp ψ a = v.comp ψ b at h
    rw [show v.comp ψ = _ from MvPolynomial.comp_aeval z v] at h
    exact hi h
  obtain ⟨P,hP,h⟩ := poly_principal _ _ hinj
  refine ⟨P,hP,fun f hf => h f ?_⟩
  refine Algebra.adjoin_induction (p := fun f _ => ∃ p, φ p = f) ?_ ?_ ?_ ?_ hf
  · intro f hf
    rcases hf with rfl | ⟨i,rfl⟩
    · exact ⟨X,eval₂_X ψ.toRingHom f⟩
    · exact ⟨C (MvPolynomial.X i),(hc _).trans (MvPolynomial.aeval_X _ _)⟩
  · intro a
    exact ⟨C (MvPolynomial.C a),(hc _).trans (MvPolynomial.aeval_C _ _)⟩
  · intro _ _ _ _ hx hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,map_add φ a b⟩
  · intro _ _ _ _ hx hy
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a*b,map_mul φ a b⟩

open IntermediateField

set_option maxHeartbeats 900000
/-- Select independent generators from a finite family whose transcendence
degree is at least the number of generators minus one. -/
theorem principal (v : A →ₐ[GaussQ] ℂ) {ι : Type} [Fintype ι] (z : ι → A)
    (h : (Fintype.card ι : Cardinal) ≤
        Algebra.trdeg GaussQ (adjoin GaussQ (Set.range (v ∘ z))) + 1) :
    ∃ P : A, v P = 0 ∧ ∀ f ∈ Algebra.adjoin GaussQ (Set.range z), v f = 0 →
      ∃ d c : A, v d ≠ 0 ∧ d * f = c * P := by
  classical
  let E := adjoin GaussQ (Set.range (v ∘ z))
  let y : ι → E := fun i => ⟨v (z i),subset_adjoin _ _ (Set.mem_range_self i)⟩
  let B := Algebra.adjoin GaussQ (Set.range y)
  have : Algebra.IsAlgebraic B E := by
    constructor
    rintro ⟨x,hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact isAlgebraic_algebraMap (A := E) (⟨y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : B)
    | algebraMap x => exact isAlgebraic_algebraMap (A := E) (algebraMap GaussQ B x)
    | add x y hx hy ih ik => exact ih.add ik
    | inv x hx ih => exact ih.inv
    | mul x y hx hy ih ik => exact ih.mul ik
  let : FaithfulSMul GaussQ E := (faithfulSMul_iff_algebraMap_injective GaussQ E).mpr (algebraMap GaussQ E).injective
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := GaussQ) (Set.range y)
  let := (Set.finite_range y).subset hs |>.fintype
  choose a ha using fun j : s => hs j.property
  have hi : AlgebraicIndependent GaussQ (v ∘ (z ∘ a)) := by
    convert hb.1.map' (f := E.val) E.val.injective using 1
    exact funext fun i => congrArg Subtype.val (ha i)
  have hinj : Function.Injective a := fun i j h' =>
    Subtype.ext ((ha i).symm.trans ((congrArg y h').trans (ha j)))
  have hcard : Fintype.card ι ≤ Fintype.card s + 1 := by
    change _ ≤ Algebra.trdeg GaussQ E + 1 at h
    rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at h
    exact_mod_cast h
  let t := Set.range a
  have hsmall : Fintype.card (↥tᶜ) ≤ 1 := by
    rw [Fintype.card_compl_set,show Fintype.card t = Fintype.card s from
      (Fintype.card_congr (Equiv.ofInjective a hinj)).symm]
    omega
  have hw : ∃ w : A, Set.range z ⊆ insert w (Set.range (z ∘ a)) := by
    by_cases hne : (tᶜ : Set ι).Nonempty
    · obtain ⟨i,hi⟩ := hne
      refine ⟨z i,?_⟩
      rintro _ ⟨j,rfl⟩
      by_cases hj : j ∈ t
      · obtain ⟨k,rfl⟩ := hj
        exact Or.inr ⟨k,rfl⟩
      · exact Or.inl (congrArg z (congrArg Subtype.val
          (Fintype.card_le_one_iff.mp hsmall ⟨j,hj⟩ ⟨i,hi⟩)))
    · refine ⟨0,?_⟩
      rintro _ ⟨j,rfl⟩
      have hj : j ∈ t := by_contra fun hn => hne ⟨j,hn⟩
      obtain ⟨k,rfl⟩ := hj
      exact Or.inr ⟨k,rfl⟩
  obtain ⟨w,hw⟩ := hw
  obtain ⟨P,hP,h'⟩ := one_extra v _ hi w
  exact ⟨P,hP,fun f hf => h' f (Algebra.adjoin_mono hw hf)⟩

end Scalar.Implicit
