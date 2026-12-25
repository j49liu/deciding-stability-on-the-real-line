import Scalar.RelationColumns

/-!
# Rational relations between grouped exponential sums

Use the same set of argument values for all columns. The coefficient of
each distinct exponential in a rational relation belongs to the Gaussian
rationals, so Schanuel reduces the relation to one equation per group.
-/

noncomputable section
namespace Scalar.Relations

open Scalar.Germ

theorem grouped_relation (sc : Schanuel) {n : ℕ} (L : Fin n → Terms) (s : Terms)
    (h : ∀ i u, u ∈ L i → u ∈ s) (q : Fin n → ℚ) :
    (∑ i, (q i : ℂ) * total 0 (L i)) = 0 ↔ ∀ u ∈ s,
      (∑ i, (q i : ℂ) * (Germ.grouped 0 (L i) (arg 0 u) : ℂ)) = 0 := by
  classical
  have hp : pt 0 = 0 := by ext i; simp [pt]
  let S := (s.map (arg 0)).toFinset
  have hs (u : Atom) (hu : u ∈ s) : arg 0 u ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have hr (z : S) : ∃ u ∈ s, arg 0 u = (z : ℂ) :=
    List.mem_map.mp (List.mem_toFinset.mp z.property)
  have ht (i : Fin n) : ∑ z : S, grouped 0 (L i) z • Complex.exp z = total 0 (L i) := by
    simpa only [hp] using sum_groups 0 S (L i)
      (fun u hu => by rw [hp]; exact hs u (h i u hu))
  let C (z : ℂ) : GaussQ := ∑ i, (q i : GaussQ) * grouped 0 (L i) z
  have hc (z : ℂ) : (C z : ℂ) = ∑ i, (q i : ℂ) * (grouped 0 (L i) z : ℂ) := by
    change GaussQ.val _ = _
    simp only [map_sum,map_mul,map_ratCast]
    rfl
  have he : (∑ z : S, C z • Complex.exp z) = ∑ i, (q i : ℂ) * total 0 (L i) := by
    simp only [IntermediateField.smul_def, smul_eq_mul, hc, ← ht, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [← he]
  constructor
  · intro hz u hu
    have hi : LinearIndependent GaussQ (fun z : S => Complex.exp z) := by
      apply sc.exp_independent (z := fun z : S => (z : ℂ)) Subtype.val_injective
      intro z
      obtain ⟨v,_,heq⟩ := hr z
      rw [← heq,← hp]
      exact arg_generated 0 v
    have hzero : C (arg 0 u) = 0 :=
      Fintype.linearIndependent_iff.mp hi (fun z => C z) hz ⟨arg 0 u,hs u hu⟩
    rw [← hc,hzero]
    rfl
  · intro hz
    apply Finset.sum_eq_zero
    intro z _
    obtain ⟨v,hv,heq⟩ := hr z
    rw [IntermediateField.smul_def,hc,← heq,hz v hv,zero_smul]

end Scalar.Relations
