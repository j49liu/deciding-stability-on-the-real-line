import Scalar.PhaseCoords

/-! The chain rule for rescaled or enlarged blocks of angles. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z : List ℝ} {a b : MExpr} {chk : TubeChecks}

structure World (chk : TubeChecks) where
  x : Stream
  good : ∀ w, Rich x w → Good w.get ∧ chk.Good w

theorem Tower.prefix (X : World chk) (hs : Tower s w) (hw : Rich X.x w) :
    PrefixGood chk s w := by
  induction hs with
  | empty => trivial
  | step h hl hz ih =>
    rw [PrefixGood,List.take_left' h.len]
    refine ⟨(X.good _ hw.left).2,?_,ih hw.left⟩
    exact List.forall_mem_iff_get.mpr (fun i => (hl.nice i).1)

theorem Tower.valid (X : World chk) (hs : Tower s w) (hw : Rich X.x w) : Valid chk s w := by
  refine ⟨(X.good _ hw).2,hs.adm,hs.prefix X hw,hs.nodes,?_⟩
  intro a ha
  obtain ⟨k,hk⟩ := ha.1.val
  exact hk.eventual_sign (X.good _ hw).1

theorem Valid.vel (hs : Valid chk s w) : TameList (velocity s) w :=
  hs.pre.velocity_tame hs.adm

theorem Valid.rate (hs : Valid chk s w) (ha : Nice w a) : Nice w (Insertion.rate s a) := by
  refine ⟨ha.1.along_tame hs.vel (by rw [velocity_length,hs.adm.length]) ha.2,?_⟩
  filter_upwards [hs.adm.domain,ha.2] with p hp he
  rw [regularOn,point_env] at hp
  exact along_defined he hp

theorem Valid.deriv (hs : Valid chk s w) (ha : Nice w a) :
    Asymptotic.along (field (w := w) (velocity s)) (value a) =ᶠ[tube w.get]
      value (Insertion.rate s a) := by
  obtain ⟨k,hk⟩ := ha.1.val
  filter_upwards [ha.2,hk.path (field (w := w) (velocity s))] with p hp hd
  exact HasDerivAt.unique hd (path_along (by rw [velocity_length,hs.adm.length]) hp)

def Compatible (M : Map s w r z) : Prop :=
  ∀ i : Fin w.length, ∀ᶠ p in tube z.get,
    value (speed s i) (M.pull p) = M.degree i * value (speed r (M.index i)) p

theorem Compatible.rate {M : Map s w r z} (h : Compatible M) (hs : Tower s w)
    (hr : Tower r z) (ha : Nice w a) :
    value (Insertion.rate r (M.on a)) =ᶠ[tube z.get] value (Insertion.rate s a) ∘ M.pull := by
  filter_upwards [eventually_all.mpr h,M.tends.eventually ha.2,(M.nice ha).2] with p hp h1 h2
  have h3 := path_along (v := velocity r) (w := z) (by rw [velocity_length,hr.len]) h2
  have h4 := path_along (v := velocity s) (w := w) (by rw [velocity_length,hs.len]) h1
  apply HasDerivAt.unique h3
  apply HasDerivAt.congr_of_eventuallyEq h4
  refine Eventually.of_forall fun t => ?_
  have hh : M.pull (p + t • field (w := z) (velocity r) p) =
      M.pull p + t • field (w := w) (velocity s) (M.pull p) := by
    apply Prod.ext
    · rfl
    · funext i
      change (M.degree i : ℝ) * (p.2 (M.index i) + t * value (speed r (M.index i)) p) =
        M.degree i * p.2 (M.index i) + t * value (speed s i) (M.pull p)
      rw [hp i]; ring
  exact (M.value a _).trans (congrArg (value a) hh)

theorem preMap_phase (hs : Tower s w) (g : List MExpr) (z : List ℝ) (i : Fin w.length)
    (p : Point (w++z).length) :
    value (node (g::s) (pre z i)) p = value (node s i) (proj w z p) := by
  rw [node_pre hs.len,trunc_value _ hs.len]

def preMap (hs : Tower s w) (g : List MExpr) (z : List ℝ) : Map s w (g::s) (w++z) where
  index := pre z
  degree := fun _ => 1
  center := by intro i; simp [pre,List.getElem_append_left]
  phase := by
    intro i
    refine Eventually.of_forall fun p => ?_
    rw [preMap_phase hs]
    simp [proj,pre]

@[simp] theorem preMap_pull (hs : Tower s w) (g : List MExpr) (z : List ℝ) :
    (preMap hs g z).pull = proj w z := by
  funext p
  simp [Map.pull,preMap,proj,pre]

theorem preMap_compat (hs : Tower s w) (g : List MExpr) (z : List ℝ) :
    Compatible (preMap hs g z) := by
  intro i
  refine Eventually.of_forall fun p => ?_
  rw [preMap_pull]
  simp only [preMap,speed_pre hs.len]
  simp

theorem Compatible.refl (s : System) (w : List ℝ) : Compatible (Map.refl s w) := by
  intro i; simp [Map.refl,Map.pull]

end Scalar.Tail.Insertion
