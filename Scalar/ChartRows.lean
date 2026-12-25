import Scalar.ChartClip

/-!
# Substitution by monomials and restriction to zero

A nonempty list describes the product of its indexed coordinates,
with repetitions. An empty list denotes the identically zero map.
Thus each list of lists determines the face of the old coordinates
from the face of the new ones.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter Primrec
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {u : Ang n} {a b : MExpr} {f : Fn d n}

abbrev Rows := List (List ℕ)

def entry (u : Ang n) (i : ℕ) := if h : i < n then u ⟨i,h⟩ else 0

def rowVal (u : Ang n) (r : List ℕ) : ℝ :=
  if r = [] then 0 else (r.map (entry u)).prod

def applyRows (w : Rows) (u : Ang n) : Ang w.length :=
  fun i => rowVal u (w.get i)

def rowExpr (d : ℕ) (r : List ℕ) : MExpr :=
  if r = [] then .nat 0 else r.foldr (fun i a => .mul (slot d i) a) (.nat 1)

def live (n : ℕ) (s : Mask) (r : List ℕ) : Prop :=
  r ≠ [] ∧ ∀ j ∈ r, j < n ∧ j ∉ s

instance live_dec (n : ℕ) (s : Mask) (r : List ℕ) : Decidable (live n s r) := by
  unfold live; infer_instance

def masked (n : ℕ) (s : Mask) (w : Rows) :=
  (List.range w.length).filter (fun i => decide (¬live n s (w.getD i [])))

def pull (d : ℕ) (w : Rows) (a : MExpr) := paste (slots d (w.map (rowExpr d))) a

theorem rowExpr_pr : Primrec₂ rowExpr := by
  apply Primrec.ite (Primrec.eq.comp snd (const ([] : List ℕ))) (const _)
  exact list_foldr snd (const _) (mul_pr.comp
    (slot_pr.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂

theorem pull_pr : Primrec (fun p : ℕ × Rows × MExpr => pull p.1 p.2.1 p.2.2) :=
  paste_pr.comp (slots_pr.comp fst (list_map (fst.comp snd) (rowExpr_pr.comp
    (fst.comp fst) snd).to₂)) (snd.comp snd)

theorem masked_pr : Primrec (fun p : ℕ × Mask × Rows => masked p.1 p.2.1 p.2.2) := by
  have h : PrimrecRel fun i (p : ℕ × Mask) => i < p.1 ∧ i ∉ p.2 :=
    (nat_lt.comp fst (fst.comp snd)).and (member_pr.comp fst (snd.comp snd)).not
  have hl : PrimrecRel fun l (p : ℕ × Mask) => live p.1 p.2 l :=
    (Primrec.eq.comp fst (const [])).not.and h.forall_mem_list
  have hb : PrimrecRel fun i (p : ℕ × Mask × Rows) =>
      ¬live p.1 p.2.1 (p.2.2.getD i []) :=
    (hl.comp ((list_getD _).comp (snd.comp (snd.comp snd)) fst)
      ((fst.comp snd).pair (fst.comp (snd.comp snd)))).not
  exact hb.listFilter.comp (list_range.comp (list_length.comp (snd.comp snd))) .id

theorem entry_eval (θ : Ang d) (u : Ang n) (i : ℕ) :
    (slot d i).eval (chartEnv θ u) = entry u i := by
  by_cases hi : i < n
  · exact (slot_eval θ u ⟨i,hi⟩).trans (by simp [entry,hi])
  · simp [slot_out θ u hi,entry,hi]

theorem rowExpr_spec (r : List ℕ) (θ : Ang d) (u : Ang n) :
    (rowExpr d r).Defined (chartEnv θ u) ∧ (rowExpr d r).eval (chartEnv θ u) = rowVal u r := by
  unfold rowExpr rowVal
  by_cases hr : r = []
  · simp [hr,MExpr.eval,MExpr.Defined]
  simp only [hr,ite_false]
  clear hr
  induction r with
  | nil => simp [MExpr.Defined,MExpr.eval]
  | cons i l ih =>
    exact ⟨⟨trivial,ih.1⟩,by
      rw [List.foldr_cons,MExpr.eval,entry_eval,ih.2,List.map_cons,List.prod_cons]⟩

@[simp] theorem rowVal_zero (r : List ℕ) : rowVal (0 : Ang n) r = 0 := by
  cases r <;> simp [rowVal,entry]

@[simp] theorem applyRows_zero (w : Rows) : applyRows w (0 : Ang n) = 0 := by
  ext i; simp [applyRows]

theorem rowVal_analytic (r : List ℕ) (p : Dom d n) :
    AnalyticAt ℝ (fun y : Dom d n => rowVal y.2 r) p := by
  unfold rowVal
  by_cases hr : r = []
  · simp only [hr,ite_true]; exact analyticAt_const
  simp only [hr,ite_false]
  clear hr
  induction r with
  | nil => exact analyticAt_const
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    apply AnalyticAt.mul _ ih
    by_cases hi : i < n
    · simp only [entry,hi,dite_true]
      exact ((ContinuousLinearMap.proj (⟨i,hi⟩ : Fin n)).comp
        (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))).analyticAt _
    · simp only [entry,hi,dite_false]
      exact analyticAt_const

theorem rowVal_face (r : List ℕ) (h : On s u) :
    if ¬live n s r then rowVal u r = 0 else 0 < rowVal u r := by
  split
  · rename_i hr
    by_cases he : r = []
    · simp [rowVal,he]
    rw [rowVal,ite_eq_right he]
    have hh : ¬∀ i ∈ r, i < n ∧ i ∉ s := fun hh => hr ⟨he,hh⟩
    push Not at hh
    obtain ⟨j,hj,hj'⟩ := hh
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨j,hj,?_⟩
    by_cases hi : j < n
    · simpa [entry,hi,hj' hi] using h ⟨j,hi⟩
    · simp [entry,hi]
  · rename_i hr
    obtain ⟨hne,hv⟩ := not_not.mp hr
    rw [rowVal,ite_eq_right hne]
    apply List.prod_pos
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hi',hi''⟩ := hv i hi
    simpa [entry,hi',hi''] using h ⟨i,hi'⟩

theorem mapped_mask (w : Rows) (hu : On s u) :
    On (masked n s w) (applyRows w u) := by
  intro i
  simpa [masked,applyRows,List.getD_eq_getElem?_getD] using rowVal_face (w.get i) hu

def transform (w : Rows) (y : Dom d n) := (y.1,applyRows w y.2)

theorem transform_analytic (w : Rows) (p : Dom d n) : AnalyticAt ℝ (transform w) p :=
  analyticAt_fst.prod (AnalyticAt.pi fun i => rowVal_analytic (w.get i) p)

theorem pull_eval (w : Rows) {f : Fn d w.length} (h : Evaluates c (masked n s w) a f) :
    Evaluates c s (pull d w a) (f ∘ (transform w : Dom d n → _)) := by
  have ht := (transform_analytic w (c,(0 : Ang n))).continuousAt.tendsto
  rw [show transform w (c,(0 : Ang n)) = (c,0) by simp [transform]] at ht
  filter_upwards [ht.eventually h] with y hy hp
  have hv := hy (mapped_mask w hp)
  have he : replaceEnv (slots d (w.map (rowExpr d))) (chartEnv y.1 y.2) =
      chartEnv y.1 (applyRows w y.2) := by
    have hh := slots_value (d := d) (x := chartEnv y.1 y.2) (l := w.map (rowExpr d))
      (u := applyRows w y.2) (List.length_map _) (fun i => by
        simpa [List.getD_eq_getElem?_getD,applyRows] using (rowExpr_spec (w.get i) y.1 y.2).2)
    simpa using hh
  have hr : ∀ v ∈ w.map (rowExpr d), v.Defined (chartEnv y.1 y.2) := by
    intro v hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    exact (rowExpr_spec r y.1 y.2).1
  have hh := paste_equiv a (slots_defined hr) he
  exact ⟨hh.1.mpr hv.1,hh.2.trans hv.2⟩

end Scalar.Tail.Asymptotic.Face
