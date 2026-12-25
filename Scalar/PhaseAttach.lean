import Scalar.PhaseComb

/-! Reattaching a block after inserting or rescaling lower phases. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z u y : List ℝ} {g b : List MExpr}

structure Attach (M : Map s w r u) (g b : List MExpr) (z y : List ℝ) where
  hl : z.length = g.length
  hr : y.length = b.length
  idx : Fin g.length → Fin b.length
  d : ℕ+
  center : ∀ i : Fin g.length, z.get ⟨i,hl.symm ▸ i.isLt⟩ =
    (d:ℝ) * y.get ⟨idx i,hr.symm ▸ (idx i).isLt⟩
  eq : ∀ i, ∀ p, value (g.get i) (M.pull p) = (d:ℝ) * value (b.get (idx i)) p
  der : ∀ i, ∀ᶠ p in tube u.get, value (rate s (g.get i)) (M.pull p) =
    (d:ℝ) * value (rate r (b.get (idx i))) p

namespace Attach
variable {M : Map s w r u} (h : Attach M g b z y)

def ix (i : Fin (w++z).length) : Fin (u++y).length :=
  if hi : i.val < w.length then pre y (M.index ⟨i.val,hi⟩)
  else top u h.hr (h.idx ⟨i.val-w.length,by
    have := i.isLt; simp [h.hl] at this; omega⟩)

def deg (i : Fin (w++z).length) : ℕ+ :=
  if hi : i.val < w.length then M.degree ⟨i.val,hi⟩ else h.d

@[simp] theorem ix_pre (i : Fin w.length) : h.ix (pre z i) = pre y (M.index i) := by
  simp [ix,pre]

@[simp] theorem ix_top (i : Fin g.length) : h.ix (top w h.hl i) = top u h.hr (h.idx i) := by
  simp [ix,top]

@[simp] theorem deg_pre (i : Fin w.length) : h.deg (pre z i) = M.degree i := by
  simp [deg,pre]

@[simp] theorem deg_top (i : Fin g.length) : h.deg (top w h.hl i) = h.d := by
  simp [deg,top]

theorem center_eq : ∀ i, (w++z).get i = (h.deg i : ℝ) * (u++y).get (h.ix i) := by
  refine split h.hl ?_ ?_
  · intro i
    rw [h.deg_pre,h.ix_pre]
    simpa [pre,List.getElem_append_left] using M.center i
  · intro i
    rw [h.deg_top,h.ix_top]
    simpa [top,List.getElem_append_right] using h.center i

def back (p : Point (u++y).length) : Point (w++z).length :=
  (p.1,fun i => (h.deg i : ℝ) * p.2 (h.ix i))

theorem proj_back (p : Point (u++y).length) :
    proj w z (h.back p) = M.pull (proj u y p) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change (h.deg (pre z i) : ℝ) * p.2 (h.ix (pre z i)) = _
  rw [h.deg_pre,h.ix_pre]; rfl

def map (hs : Tower s w) (hr : Tower r u) : Map (g::s) (w++z) (b::r) (u++y) where
  index := h.ix
  degree := h.deg
  center := h.center_eq
  phase := by
    change ∀ i : Fin (w++z).length, ∀ᶠ p in tube (u++y).get,
      value (node (g::s) i) (h.back p) = (h.deg i : ℝ) * value (node (b::r) (h.ix i)) p
    refine split h.hl ?_ ?_
    · intro i
      filter_upwards [(tends_proj u y).eventually (M.phase i)] with p hp
      rw [h.ix_pre,h.deg_pre,preMap_phase hs,preMap_phase hr,h.proj_back]
      exact hp
    · intro i
      refine Eventually.of_forall fun p => ?_
      rw [h.ix_top,h.deg_top,top_node hs,top_node hr,h.proj_back]
      exact h.eq _ _

theorem projection (hs : Tower s w) (hr : Tower r u) (p : Point (u++y).length) :
    proj w z ((h.map hs hr).pull p) = M.pull (proj u y p) := h.proj_back p

theorem compat (hs : Tower s w) (hr : Tower r u) (hm : Compatible M) :
    Compatible (h.map hs hr) := by
  change ∀ i : Fin (w++z).length, ∀ᶠ p in tube (u++y).get,
    value (speed (g::s) i) (h.back p) = (h.deg i : ℝ) * value (speed (b::r) (h.ix i)) p
  refine split h.hl ?_ ?_
  · intro i
    filter_upwards [(tends_proj u y).eventually (hm i)] with p hp
    rw [h.ix_pre,h.deg_pre,speed_pre hs.len,speed_pre hr.len,h.proj_back]
    exact hp
  · intro i
    filter_upwards [(tends_proj u y).eventually (h.der i)] with p hp
    rw [h.ix_top,h.deg_top,speed_top hs.len,speed_top hr.len,h.proj_back]
    exact hp

end Attach
end Scalar.Tail.Insertion
