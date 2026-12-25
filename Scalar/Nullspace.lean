import Scalar.NullspaceBasis

/-! # A uniform rational basis for the kernel of an integer matrix

At each nontrivial constraint we project the current span onto the new kernel
along the chosen pivot vector and rescale by its nonzero pivot value. The
integer projection maps the pivot vector to zero. Thus the surviving vectors
span precisely the intersection, including when it has dimension zero. -/

namespace Scalar.Relations
namespace Program

variable {n : ℕ} {rows B : Mat} {r p b : Row} {q : Fin n → ℚ}

def span (n : ℕ) (B : Mat) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ (Set.range (fun i : Fin B.length => vec n (B.get i)))

theorem mem_span (n : ℕ) (h : b ∈ B) : vec n b ∈ span n B := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
  exact Submodule.subset_span ⟨i,rfl⟩

theorem initial_span (q : Fin n → ℚ) : q ∈ span n (initial n) := by
  have eq : (∑ i : Fin n, q i • vec n (unit n i.val)) = q := by
    funext j
    rw [Finset.sum_apply]
    simp [vec_unit,Fin.val_inj]
  rw [← eq]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact mem_span _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)

theorem span_orthogonal (h : ∀ b ∈ B, vec n b ⬝ᵥ vec n r = 0)
    (hq : q ∈ span n B) : q ⬝ᵥ vec n r = 0 := by
  induction hq using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h _ (B.get_mem i)
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_dotProduct,ha,hb,add_zero]
  | smul _ _ _ hx => rw [smul_dotProduct,hx,smul_zero]

theorem project_subset (hm : p ∈ B) :
    span n (project n r B p) ≤ span n B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨c,hc,he⟩ := List.mem_map.mp ((project n r B p).get_mem i)
  change vec n _ ∈ span n B
  rw [← he,vec_combine]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mem_span n (mem_other.mp hc).1))
    (Submodule.smul_mem _ _ (mem_span n hm))

theorem project_zero (hq : q ∈ span n (project n r B p)) : q ⬝ᵥ vec n r = 0 := by
  apply span_orthogonal _ hq
  intro b hb
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  rw [vec_combine,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]

theorem project_mem (hq : q ∈ span n B) :
    (vec n p ⬝ᵥ vec n r) • q - (q ⬝ᵥ vec n r) • vec n p ∈ span n (project n r B p) := by
  induction hq using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    dsimp only
    by_cases he : B.get i = p
    · rw [he,sub_self]
      exact Submodule.zero_mem _
    · rw [← vec_combine]
      exact mem_span _ (List.mem_map.mpr ⟨_,mem_other.mpr ⟨B.get_mem i,he⟩,rfl⟩)
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [smul_add,add_dotProduct,add_smul,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul a _ _ hx =>
    rw [smul_dotProduct, smul_eq_mul, mul_smul, smul_comm _ a, ← smul_sub]
    exact Submodule.smul_mem _ _ hx

theorem project_span (hm : p ∈ B) (hn : vec n p ⬝ᵥ vec n r ≠ 0) :
    q ∈ span n (project n r B p) ↔ q ∈ span n B ∧ q ⬝ᵥ vec n r = 0 := by
  refine ⟨fun h => ⟨project_subset hm h,project_zero h⟩,?_⟩
  rintro ⟨hq,hz⟩
  have h := project_mem (p := p) (r := r) hq
  rwa [hz,zero_smul,sub_zero,Submodule.smul_mem_iff _ hn] at h

theorem step_spec (h : Pivots n B) (r : Row) :
    Pivots n (step n r B) ∧
      ∀ q, q ∈ span n (step n r B) ↔ q ∈ span n B ∧ q ⬝ᵥ vec n r = 0 := by
  unfold step
  cases hf : B.find? (hits n r) with
  | none =>
    have hz (b : Row) (hb : b ∈ B) : vec n b ⬝ᵥ vec n r = 0 := by
      by_contra hn
      exact List.find?_eq_none.mp hf _ hb (hits_iff.mpr hn)
    exact ⟨h,fun _ => ⟨fun hq => ⟨hq,span_orthogonal hz hq⟩,And.left⟩⟩
  | some p =>
    have hm := List.mem_of_find?_eq_some hf
    have hn := hits_iff.mp (List.find?_some hf)
    exact ⟨h.project hm hn,fun _ => project_span hm hn⟩

theorem solve_spec (n : ℕ) (rows : Mat) :
    Pivots n (solve n rows) ∧
      ∀ q, q ∈ span n (solve n rows) ↔ annihilates n rows q := by
  induction rows with
  | nil =>
    refine ⟨initial_pivots n,fun q => ⟨?_,fun _ => initial_span q⟩⟩
    simp [annihilates]
  | cons r rows ih =>
    obtain ⟨hp,hs⟩ := step_spec ih.1 r
    refine ⟨hp,fun q => (hs q).trans ?_⟩
    rw [ih.2]
    simp only [annihilates,List.forall_mem_cons,dotProduct,and_comm]

end Program

/-- A single computable procedure produces an integer basis over the rationals.
The program pads missing entries by zero and discards entries beyond column n. -/
theorem kernel : ∃ f : ℕ × Mat → Mat, Computable f ∧
    ∀ n rows, (∀ r ∈ rows, r.length = n) → let out := f (n,rows)
      (∀ r ∈ out, r.length = n) ∧
        LinearIndependent ℚ (fun i : Fin out.length => vec n (out.get i)) ∧
        ∀ q, q ∈ Submodule.span ℚ (Set.range (fun i : Fin out.length => vec n (out.get i))) ↔
          annihilates n rows q := by
  refine ⟨Function.uncurry Program.solve,Program.solve_pr.to_comp,?_⟩
  intro n rows _
  obtain ⟨hp,hs⟩ := Program.solve_spec n rows
  exact ⟨hp.width,hp.independent,hs⟩

end Scalar.Relations
