import Scalar.ChartTame

/-!
# Generic centers for all changes of phase variables

Choose one countable family of angles. Every finite list of distinct
members, divided by arbitrary positive integers, meets the requested
residual set. Unused indices supply the new angles in later insertions.
-/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology

def Residual (P : List ℝ → Prop) :=
  ∀ n, ∀ᶠ x : Ang n in residual (Ang n), P (List.ofFn x)

abbrev Label := ℕ × ℕ+
abbrev Stream := ℕ → ℝ
def sample (x : Stream) (i : Label) := x i.1 / (i.2 : ℝ)
def readout (l : List Label) (x : Stream) : Ang l.length := fun i => sample x (l.get i)

theorem readout_open (l : List Label) (hl : (l.map Prod.fst).Nodup) :
    IsOpenMap (readout l) := by
  classical
  let j : Fin l.length → ℕ := fun i => (l.get i).1
  have hj : Function.Injective j := by
    intro i k h
    have he := List.nodup_iff_injective_get.mp hl
    have eq : (l.map Prod.fst).get ⟨i.val,by simp⟩ = (l.map Prod.fst).get ⟨k.val,by simp⟩ := by
      simpa [j] using h
    exact Fin.ext (congrArg (@Fin.val (l.map Prod.fst).length) (he eq))
  rw [isOpenMap_iff_nhds_le]
  intro x
  let g (a : Ang l.length) (n : ℕ) :=
    if h : ∃ i, j i = n then a h.choose * ((l.get h.choose).2 : ℝ) else x n
  have h1 : Continuous g := by
    apply continuous_pi
    intro n
    unfold g
    split <;> fun_prop
  have h2 : g (readout l x) = x := by
    funext n
    unfold g
    split
    · rename_i h
      change x (j h.choose) / _ * _ = _
      rw [h.choose_spec,div_mul_cancel₀ _ (by positivity)]
    · rfl
  have h3 : readout l ∘ g = id := by
    funext a i
    have hi : ∃ k, j k = j i := ⟨i,rfl⟩
    change g a (j i) / _ = _
    unfold g
    simp only [hi, ↓reduceDIte]
    rw [hj hi.choose_spec,mul_div_cancel_right₀ _ (by positivity)]
    rfl
  have htt := h1.tendsto (readout l x)
  rw [h2] at htt
  have ht := map_mono (m := readout l) htt
  simpa [map_map,h3] using ht

def Rich (x : Stream) (w : List ℝ) :=
  ∃ l : List Label, (l.map Prod.fst).Nodup ∧ w = l.map (sample x)

theorem generic_stream {P : List ℝ → Prop} (hp : Residual P) :
    ∃ x : Stream, ∀ w, Rich x w → P w := by
  have h : ∀ᶠ x : Stream in residual Stream, ∀ l : List Label, (l.map Prod.fst).Nodup →
      P (l.map (sample x)) := by
    apply eventually_countable_forall.mpr
    intro l
    by_cases hl : (l.map Prod.fst).Nodup
    · have hc : Continuous (readout l) := by unfold readout sample; fun_prop
      filter_upwards [(tendsto_residual_of_isOpenMap hc (readout_open l hl)).eventually
        (hp l.length)] with x hx _
      have eq : List.ofFn (readout l x) = l.map (sample x) := by
        apply List.ext_getElem
        · simp
        · intro i hi hi'; simp [readout]
      rwa [eq] at hx
    · exact Eventually.of_forall fun _ h => (hl h).elim
  obtain ⟨x,hx⟩ := (dense_of_mem_residual h).nonempty
  exact ⟨x,fun _ ⟨l,hl,he⟩ => he.symm ▸ hx l hl⟩


variable {w z y : List ℝ} {x : Stream}

theorem Rich.split (h : Rich x (w++z)) :
    ∃ u v : List Label, ((u++v).map Prod.fst).Nodup ∧ w = u.map (sample x) ∧ z = v.map (sample x) := by
  obtain ⟨l,hl,he⟩ := h
  refine ⟨l.take w.length,l.drop w.length,by simpa using hl,?_,?_⟩
  · simpa using congrArg (List.take w.length) he
  · simpa using congrArg (List.drop w.length) he

theorem Rich.left (h : Rich x (w++z)) : Rich x w := by
  obtain ⟨u,v,hh,hw,_⟩ := h.split
  rw [List.map_append] at hh
  exact ⟨u,(List.nodup_append.mp hh).1,hw⟩

theorem Rich.empty (x : Stream) : Rich x [] := ⟨[],by simp,rfl⟩

theorem Rich.fresh (h : Rich x (w++z)) : ∃ a, Rich x (w ++ [a] ++ z) := by
  obtain ⟨u,v,hh,rfl,rfl⟩ := h.split
  rw [List.map_append] at hh
  obtain ⟨n,hn⟩ := (List.finite_toSet (u.map Prod.fst ++ v.map Prod.fst)).exists_notMem
  refine ⟨sample x (n,1),u ++ [(n,1)] ++ v,?_,by simp⟩
  simp only [List.map_append,List.map_cons,List.append_assoc,List.cons_append,
    List.nil_append,List.nodup_append,List.nodup_cons,List.mem_cons] at hh ⊢
  change n ∉ u.map Prod.fst ++ v.map Prod.fst at hn
  rw [List.mem_append] at hn
  grind

def divided (z : List ℝ) (d : ℕ+) := z.map (fun a => a / (d:ℝ))

theorem Rich.divide (h : Rich x (w ++ z ++ y)) (d : ℕ+) :
    Rich x (w ++ divided z d ++ y) := by
  obtain ⟨l,r,hl,he,rfl⟩ := h.split
  let u := l.take w.length
  let v := l.drop w.length
  have hw : w = u.map (sample x) := by simpa [u] using congrArg (List.take w.length) he
  have hz : z = v.map (sample x) := by simpa [v] using congrArg (List.drop w.length) he
  let f : Label → Label := fun a => (a.1,a.2*d)
  refine ⟨u ++ v.map f ++ r,?_,?_⟩
  · have he : (v.map f).map Prod.fst = v.map Prod.fst := by rw [List.map_map]; rfl
    rw [List.map_append,List.map_append,he,← List.map_append,← List.map_append]
    simpa [u,v] using hl
  · rw [hw,hz]
    simp [divided,f,Function.comp_def,sample,div_div]

end Scalar.Tail.Insertion
