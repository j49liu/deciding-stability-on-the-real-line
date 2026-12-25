import Scalar.PhaseSpeed

/-! Prefix and last block coordinates for triangular phase systems. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w z : List ℝ} {g : List MExpr} {a : MExpr}
  {μ : MExpr} {v : Vec g.length}

def pre (z : List ℝ) (i : Fin w.length) : Fin (w++z).length :=
  ⟨i,by simp; omega⟩

def top (w : List ℝ) (hz : z.length = g.length) (i : Fin g.length) : Fin (w++z).length :=
  ⟨w.length+i.val,by simp [hz]⟩

theorem split {P : Fin (w++z).length → Prop} (hz : z.length = g.length)
    (hl : ∀ i, P (pre z i)) (hr : ∀ i, P (top w hz i)) : ∀ i, P i := by
  intro i
  by_cases h : i.val < w.length
  · exact hl ⟨i,h⟩
  · have he : i.val < w.length+g.length := by simpa [hz] using i.isLt
    have e : i = top w hz ⟨i.val-w.length,by omega⟩ := Fin.ext (by simp [top]; omega)
    rw [e]; exact hr _

def up (w : List ℝ) (hz : z.length = g.length) (p : Point w.length) (u : Vec g.length) :
    Point (w++z).length :=
  (p.1,fun i => if h : i.val < w.length then p.2 ⟨i,h⟩ else u ⟨i.val-w.length,by
    have := i.isLt; simp [hz] at this; omega⟩)

@[simp] theorem up_pre (hz : z.length = g.length) (p : Point w.length) (u : Vec g.length)
    (i : Fin w.length) : (up w hz p u).2 (pre z i) = p.2 i := by simp [up,pre]

@[simp] theorem up_top (hz : z.length = g.length) (p : Point w.length) (u : Vec g.length)
    (i : Fin g.length) : (up w hz p u).2 (top w hz i) = u i := by simp [up,top]

@[simp] theorem proj_up (hz : z.length = g.length) (p : Point w.length) (u : Vec g.length) :
    proj w z (up w hz p u) = p := by ext <;> simp [proj,up]

theorem pinned (w : List ℝ) (hz : z.length = g.length) :
    Tendsto (fun p : Point w.length => up w hz p (fun i => (w++z).get (top w hz i)))
      (tube w.get) (tube (w++z).get) := by
  refine tendsto_fst.prodMk (tendsto_pi_nhds.mpr ?_)
  refine split hz ?_ ?_
  · intro i
    simpa [pre,List.getElem_append_left,up] using!
      (tendsto_pi_nhds.mp (show Tendsto Prod.snd (tube w.get) (𝓝 w.get) from tendsto_snd) i)
  · intro i; simp [top]

theorem proj_point (w z : List ℝ) (p : Point (w++z).length) :
    (List.ofFn p.2).take w.length = List.ofFn (proj w z p).2 := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'; simp [proj]

theorem trunc_value (a : MExpr) {n : ℕ} (h : w.length = n) (z : List ℝ)
    (p : Point (w++z).length) :
    value (truncate n a) p = value a (proj w z p) := by
  have hl : ((List.ofFn p.2).take w.length).length = n := by simp [← h]
  have he := truncate_eval hl a p.1 ((List.ofFn p.2).drop w.length)
  rw [List.take_append_drop,proj_point,point_env] at he
  simpa only [value,← point_env,proj] using! he

theorem Nice.trunc (ha : Nice w a) {n : ℕ} (h : w.length = n) (z : List ℝ) :
    Nice (w++z) (truncate n a) := by
  refine ⟨ha.1.trunc h z,?_⟩
  filter_upwards [(tends_proj w z).eventually ha.2] with p hp
  have hl : ((List.ofFn p.2).take w.length).length = n := by simp [← h]
  have he := truncate_defined hl a p.1 ((List.ofFn p.2).drop w.length)
  rw [List.take_append_drop,proj_point,point_env] at he
  rw [he]
  simpa only [← point_env,proj] using! hp

theorem speed_pre (hs : w.length = dim s) (z : List ℝ) (i : Fin w.length)
    (p : Point (w++z).length) (g : List MExpr) :
    value (speed (g::s) (pre z i)) p = value (speed s i) (proj w z p) := by
  have hl : ((List.ofFn p.2).take w.length).length = dim s := by simp [← hs]
  have he := truncation s _ ((List.ofFn p.2).drop w.length) p.1 hl _ (speed_mem hs i)
  rw [List.take_append_drop,proj_point,point_env] at he
  have eq : speed (g::s) (pre z i) = speed s i := by
    have hi : i.val < (velocity s).length := by rw [velocity_length,← hs]; exact i.isLt
    simp [speed,velocity,pre,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,hi]
  rw [eq]
  simpa only [value,← point_env,proj] using! he

theorem speed_top (hs : w.length = dim s) (hz : z.length = g.length) (i : Fin g.length)
    (p : Point (w++z).length) :
    value (speed (g::s) (top w hz i)) p = value (rate s (g.get i)) (proj w z p) := by
  rw [← trunc_value _ hs]
  have he : (velocity s).length = w.length := (velocity_length s).trans hs.symm
  simp [speed,velocity,top,rate,List.getD_eq_getElem?_getD,he]

theorem node_pre (hs : w.length = dim s) (z : List ℝ) (i : Fin w.length) (g : List MExpr) :
    node (g::s) (pre z i) = truncate (dim s) (node s i) := by
  have hi : i.val < (phases s).length := by rw [phases_length,← hs]; exact i.isLt
  have hx : node (g::s) (pre z i) = node s i := by
    simp [node,phases,pre,List.getD_eq_getElem?_getD,List.getElem?_append_left hi,hi]
  rw [hx]
  suffices ∀ a ∈ phases s, ∀ n ≥ dim s, truncate n a = a from
    (this _ (getD_mem _ _ _ hi) _ le_rfl).symm
  clear hx hi hs
  induction s with
  | nil => simp [phases]
  | cons b s ih =>
    intro a ha n hn
    rw [phases] at ha
    rw [dim] at hn
    have h : dim s ≤ n := by omega
    rcases List.mem_append.mp ha with h'|h'
    · exact ih a h' n h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h'
    clear hc h' ha
    induction c with
    | var k =>
      by_cases he : k ≤ dim s
      · simp [truncate,he,he.trans h]
      · simp [truncate,he]
    | _ => simp only [truncate, *]

theorem node_top (hs : w.length = dim s) (hz : z.length = g.length) (i : Fin g.length) :
    node (g::s) (top w hz i) = truncate (dim s) (g.get i) := by
  have he : (phases s).length = w.length := (phases_length s).trans hs.symm
  simp [node,phases,top,List.getD_eq_getElem?_getD,he]

theorem Tower.nodes (hs : Tower s w) : ∀ i : Fin w.length, Nice w (node s i) := by
  induction hs with
  | empty => exact fun i => Fin.elim0 i
  | step hs hl hz ih =>
    refine split hz ?_ ?_
    · intro i; rw [node_pre hs.len]; exact (ih i).trunc hs.len _
    · intro i; rw [node_top hs.len]; exact (hl.nice i).trunc hs.len _

end Scalar.Tail.Insertion
