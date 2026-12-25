import Scalar.AnalyticGrades

/-!
# A quotient criterion for meromorphic membership

Project a putative identity onto each class indexed by a denominator
term. Conversely one of these classes has a nonzero denominator, and
canceling its common exponential gives a quotient in the base field.
-/

noncomputable section
namespace Scalar.Right.Projection

open scoped Classical

variable {ι : Type} (u : ι → A) (w : ι → K)

def same (r i : ι) := Reg (j (u i - u r))
def group (r : ι) (l : List ι) := l.filter (same u r)
def total (l : List ι) := (l.map fun i ↦ w i * j (Exp (u i))).sum

theorem same_refl (i : ι) : same u i i := by simpa [same] using reg_zero

theorem same_tri {r i k : ι} (h : same u r i) (g : same u k i) : same u r k := by
  have h' := Reg.sub h g
  rwa [← map_sub,sub_sub_sub_cancel_left] at h'

theorem nonzero_group (l : List ι) (hn : total u w l ≠ 0) :
    ∃ r ∈ l, total u w (group u r l) ≠ 0 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    by_cases hl : l = []
    · simp [hl,total] at hn
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil l hl
    by_cases h : total u w (group u r l) = 0
    · let s := l.filter (fun i ↦ decide (¬ same u r i))
      have he : total u w (group u r l) + total u w s = total u w l :=
        List.sum_map_filter_add_sum_map_filter_not (same u r) (fun i ↦ w i * j (Exp (u i))) _
      rw [h,zero_add] at he
      have hs : s.length < l.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨r,hr,by simp [same_refl]⟩
      obtain ⟨i,hi,hne⟩ := ih s hs (he.trans_ne hn)
      obtain ⟨hi',hir⟩ := List.mem_filter.mp hi
      have hnot : ¬ same u r i := of_decide_eq_true hir
      have heq : group u i s = group u i l := by
        unfold group s
        rw [List.filter_filter]
        apply List.filter_congr
        intro k _
        by_cases hg : same u i k
        · have hk : ¬ same u r k := fun h ↦ hnot (same_tri u h hg)
          simp [hk,hg]
        · simp [hg]
      exact ⟨i,hi',by rwa [heq] at hne⟩
    · exact ⟨r,hr,h⟩

theorem exp_sub (a b : A) : j (Exp (a-b)) = j (Exp a) / j (Exp b) := by
  apply (eq_div_iff (j_exp_ne _)).mpr
  rw [← map_mul,← exp_add,sub_add_cancel]

private def shifted (r : ι) (z : K) (i : ι) : A × K := (u i-u r,z*w i)
private def prod (p : A × K) := p.2 * j (Exp p.1)

private theorem shifted_total (r : ι) (z : K) (l : List ι) :
    ((l.map (shifted u w r z)).map prod).sum = z * total u w l / j (Exp (u r)) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih]
    simp only [prod,shifted,exp_sub,total,List.map_cons,List.sum_cons]
    ring

private theorem shifted_group (r : ι) (z : K) (l : List ι) :
    (((l.map (shifted u w r z)).filter (fun p ↦ Reg (j p.1))).map prod).sum =
      z * total u w (group u r l) / j (Exp (u r)) := by
  rw [List.filter_map]
  exact shifted_total u w r z (group u r l)

theorem project_total {l s : List ι} (hu : ∀ i ∈ l ++ s, Elementary (u i))
    (hw : ∀ i ∈ l ++ s, w i ∈ M) {z : K} (hz : z ∈ M)
    (he : total u w l = z * total u w s) {r : ι} (hr : r ∈ s) :
    total u w (group u r l) = z * total u w (group u r s) := by
  obtain ⟨S,E,t,hp,h⟩ := Graded.terms (l ++ s) u hu
  have h₁ := h r (List.mem_append_right _ hr)
  have hs (v) (hv : v ∈ M) (i) (hi : i ∈ l ++ s) :
      j (shifted u w r v i).1 ∈ E ∧ j (Exp (shifted u w r v i).1) ∈ E ∧
      (shifted u w r v i).2 ∈ M := by
    have hi' := h i hi
    simp only [shifted,map_sub,exp_sub]
    exact ⟨t.sub (S.sub_mem hi'.1 h₁.1),t.sub (S.div_mem hi'.2 h₁.2),M.mul_mem hv (hw i hi)⟩
  let q := l.map (shifted u w r 1) ++ s.map (shifted u w r (-z))
  have hq : ∀ p ∈ q, j p.1 ∈ E ∧ j (Exp p.1) ∈ E ∧ p.2 ∈ M := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact hs _ (M.one_mem) _ (List.mem_append_left _ hi)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact hs _ (M.neg_mem hz) _ (List.mem_append_right _ hi)
  have hzero : (q.map prod).sum = 0 := by
    rw [List.map_append,List.sum_append,shifted_total,shifted_total,he]
    ring
  have hout : ((q.filter (fun p ↦ Reg (j p.1))).map prod).sum = 0 :=
    hp q Prod.fst Prod.snd hq hzero
  rw [List.filter_append,List.map_append,List.sum_append,shifted_group,shifted_group,
    one_mul,neg_mul,← add_div,div_eq_zero_iff] at hout
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hout.resolve_right (j_exp_ne _))

theorem grouped_mem (r : ι) (l : List ι) (hw : ∀ i ∈ l, w i ∈ M) :
    total u w (group u r l) / j (Exp (u r)) ∈ M := by
  rw [← one_mul (total _ _ _),← shifted_total]
  apply M.list_sum_mem
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hil,hr⟩ := List.mem_filter.mp hi
  exact M.mul_mem (M.mul_mem M.one_mem (hw i hil)) (reg_exp (of_decide_eq_true hr))

theorem quotient_criterion {l s : List ι} (hu : ∀ i ∈ l ++ s, Elementary (u i))
    (hw : ∀ i ∈ l ++ s, w i ∈ M) {z : K} (hs : total u w s ≠ 0)
    (he : total u w l = z * total u w s) :
    z ∈ M ↔ ∀ r ∈ s, total u w (group u r l) = z * total u w (group u r s) := by
  refine ⟨fun hz _ hr ↦ project_total u w hu hw hz he hr,fun h ↦ ?_⟩
  obtain ⟨r,hr,hne⟩ := nonzero_group u w s hs
  have hm := grouped_mem u w r l (fun i hi ↦ hw i (List.mem_append_left _ hi))
  have hm' := grouped_mem u w r s (fun i hi ↦ hw i (List.mem_append_right _ hi))
  have hn := div_ne_zero hne (j_exp_ne (u r))
  rw [h r hr,mul_div_assoc] at hm
  simpa only [mul_div_cancel_right₀ _ hn] using M.div_mem hm hm'

end Scalar.Right.Projection
