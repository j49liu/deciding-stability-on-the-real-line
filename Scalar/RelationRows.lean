import Scalar.RelationColumns

/-! Integer equations for both components of each Gaussian rational coefficient. -/
noncomputable section
namespace Scalar.Relations
open Scalar.Germ Nat.Partrec Primrec Complex
variable {c : Code} {t : ℕ}

def entry (c : Code) (t : ℕ) (u : Atom) (k : ℕ) (s : Terms) : Entry :=
  (Germ.count (agree c t) s u [] k,Germ.count (agree c t) s u [] (k+2))

def rows (c : Code) (t : ℕ) (S : List Terms) : Mat :=
  S.flatten.flatMap fun u => [S.map (entry c t u 0),S.map (entry c t u 1)]

theorem row_length {l : List Expr} {d : ℕ} (h : Correct l d) :
    ∀ r ∈ rows c t (col l).1, r.length = l.length := by
  intro r hr
  obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
  simp at hu
  rcases hu with rfl|rfl <;> simp [h.len]

theorem entry_pr {α : Type} [Primcodable α] {u : α → Atom} {s : α → Terms}
    {c : α → Code} {t : α → ℕ} (hc : Primrec c) (ht : Primrec t) (hu : Primrec u)
    (k : ℕ) (hs : Primrec s) : Primrec (fun x => entry (c x) (t x) (u x) k (s x)) :=
  (count_primrec hc ht hs hu (const (0,[],0,0)) k).pair
    (count_primrec hc ht hs hu (const (0,[],0,0)) (k+2))

theorem rows_pr (c : Code) : Primrec₂ (rows c) := by
  unfold Primrec₂ rows
  apply list_flatMap (list_flatten.comp snd)
  have hp (k : ℕ) : Primrec (fun x : (ℕ × List Terms) × Atom =>
      x.1.2.map (entry c x.1.1 x.2 k)) :=
    list_map (snd.comp fst)
      (entry_pr (const c) (fst.comp (fst.comp fst)) (snd.comp fst) k snd).to₂
  exact (list_cons.comp (hp 0) (list_cons.comp (hp 1) (const []))).to₂

theorem entry_formula (u : Atom) (s : Terms)
    (he : ∀ v ∈ s, agree c t u v = true ↔ arg 0 u = arg 0 v) :
    (grouped 0 s (arg 0 u) : ℂ) =
      (val (entry c t u 0 s) : ℂ) + (val (entry c t u 1 s) : ℂ) * I := by
  have h0 : pt 0 = 0 := funext fun _ => by simp [pt]
  have hg : gauss 0 = 0 := funext fun _ => by simp [gauss]
  have hb := block_eval (agree c t) 0 u s (by rwa [h0])
  rw [h0,hg,MvPolynomial.eval_zero] at hb
  rw [← hb]
  change ((block (agree c t) u s).coeff (powers []) : ℂ) = _
  rw [coeff_formula]
  simp [val,entry]

variable {l : List Expr} {d : ℕ}

theorem row_apply (h : Correct l d) (u : Atom) (k : ℕ) (i : Fin l.length) :
    vec l.length ((col l).1.map (entry c t u k)) i = val (entry c t u k (R l i)) := by
  have hi : i.val < (col l).1.length := h.len.symm ▸ i.isLt
  simp only [vec,R,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]

theorem rows_iff (h : Correct l d) (q : Fin l.length → ℚ)
    (he : ∀ u ∈ (col l).1.flatten, ∀ v ∈ (col l).1.flatten,
        agree c t u v = true ↔ arg 0 u = arg 0 v) :
    annihilates l.length (rows c t (col l).1) q ↔
      ∀ u ∈ (col l).1.flatten, (∑ i, (q i : ℂ) * (grouped 0 (R l i) (arg 0 u) : ℂ)) = 0 := by
  simp only [annihilates,rows,List.forall_mem_flatMap,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,row_apply h]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  have h1 (i : Fin l.length) := entry_formula u (R l i) (fun v hv =>
    he u hu v (List.mem_flatten.mpr ⟨_,h.mem i,hv⟩))
  rw [Complex.ext_iff]
  simp only [h1,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.ratCast_re,Complex.ratCast_im,Complex.I_re,Complex.I_im,Complex.zero_re,
    Complex.zero_im,mul_zero,zero_mul,mul_one,sub_zero,zero_add,add_zero]
  norm_cast

end Scalar.Relations
