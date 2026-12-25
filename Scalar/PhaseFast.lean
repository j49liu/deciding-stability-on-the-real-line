import Scalar.PhaseTransport

/-! The last block is a fast direction after division by its own clock. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w z : List ℝ} {g : List MExpr} {a μ : MExpr}
  {v : Vec g.length} {chk : TubeChecks}

def embed (w : List ℝ) (hz : z.length = g.length) :
    Ang g.length →L[ℝ] Ang (w++z).length :=
  ContinuousLinearMap.pi fun i =>
    if h : i.val < w.length then 0 else
    ContinuousLinearMap.proj ⟨i.val-w.length,by have := i.isLt; simp [hz] at this; omega⟩

@[simp] theorem embed_pre (w : List ℝ) (hz : z.length = g.length) (u : Vec g.length)
    (i : Fin w.length) : embed w hz u (pre z i) = 0 := by simp [embed,pre]

@[simp] theorem embed_top (w : List ℝ) (hz : z.length = g.length) (u : Vec g.length)
    (i : Fin g.length) : embed w hz u (top w hz i) = u i := by simp [embed,top]

def indices (w z : List ℝ) := Finset.univ.filter (fun i : Fin (w++z).length => w.length ≤ i.val)

theorem spans (w : List ℝ) (hz : z.length = g.length) :
    SpansBlock (embed w hz) (indices w z) := by
  constructor
  · refine split hz ?_ ?_
    · intro i; simp [indices,pre]
    · intro i hi
      refine ⟨axis i,?_⟩
      funext k
      revert k
      refine split hz ?_ ?_
      · intro k
        have h : pre z k ≠ top w hz i := by simp [pre,top]; omega
        simp [axis,Pi.single_eq_of_ne h]
      · intro k
        have h : top w hz k = top w hz i ↔ k = i := by simp [top,Fin.ext_iff]
        simp [axis,Pi.single_apply,h]
  · intro u
    refine split hz ?_ ?_
    · simp
    · simp [indices,top]

def large (w _z : List ℝ) (μ : MExpr) := truncate w.length μ

theorem lifted (w z : List ℝ) (μ : MExpr) (p : Point (w++z).length) :
    value (large w z μ) p = value μ (proj w z p) := trunc_value _ rfl _ _

def normalized (s : System) (g : List MExpr) (w z : List ℝ) (μ : MExpr)
    (p : Point (w++z).length) :=
  (value μ (proj w z p))⁻¹ • field (w := w++z) (velocity (g::s)) p

theorem normalized_along (hs : Valid chk (g::s) (w++z)) (ha : Nice (w++z) a) (μ : MExpr) :
    Asymptotic.along (normalized s g w z μ) (value a) =ᶠ[tube (w++z).get]
        value (.div (rate (g::s) a) (large w z μ)) := by
  filter_upwards [hs.deriv ha] with p hp
  change _ = value (rate (g::s) a) p / value (large w z μ) p
  rw [← hp,lifted,div_eq_inv_mul]
  simp [Asymptotic.along,normalized]

theorem Level.positive (hl : Level s w g μ v) (z : List ℝ) :
    ∀ᶠ p in tube (w++z).get, 0 < value (large w z μ) p := by
  filter_upwards [(tends_proj w z).eventually hl.pos] with p hp
  rwa [lifted]

theorem Level.fast (hl : Level s w g μ v) (hz : z.length = g.length)
    (hs : Tower s w) (ht : Valid chk (g::s) (w++z)) :
    Fast (w++z).get (normalized s g w z μ) (embed w hz) v := by
  refine ⟨?_,hl.irr,?_,?_,?_,?_⟩
  · refine split hz ?_ ?_
    · intro i; left; simp
    · intro i; right; exact ⟨i,fun _ => embed_top ..⟩
  · have hd := hl.regular.trunc rfl z
    have hn := (hl.positive z).mono fun _ h => h.ne'
    obtain ⟨k,hk⟩ := (TermTame.nat 1).div hd.1.val hn
    have h (i : Fin (w++z).length) :=
      (ht.vel _ (speed_mem ht.adm.length i)).val.div hd.1.val hn
    unfold TermTame at h
    choose l hh using h
    refine ⟨max k (Finset.univ.sup l),?_,?_⟩
    · apply (hk.mono Set.Subset.rfl (le_max_left ..)).congr
      refine Eventually.of_forall fun p => ?_
      change (1:ℕ) / value (large w z μ) p = _
      simp [lifted,normalized,field]
    · intro i
      apply ((hh i).mono Set.Subset.rfl ((Finset.le_sup (f := l) (Finset.mem_univ i)).trans
        (le_max_right ..))).congr
      refine Eventually.of_forall fun p => ?_
      change value (speed (g::s) i) p / value (large w z μ) p = _
      rw [lifted,div_eq_inv_mul]; rfl
  · intro p u
    let q : Point (w++z).length := (p.1,p.2 + embed w hz u)
    have hp : proj w z q = proj w z p := by
      refine Prod.ext rfl (funext fun i => ?_)
      change p.2 (pre z i) + embed w hz u (pre z i) = p.2 (pre z i)
      simp
    have hf : field (w := w++z) (velocity (g::s)) q = field (w := w++z) (velocity (g::s)) p := by
      refine Prod.ext rfl (funext ?_)
      change ∀ i : Fin (w++z).length, value (speed (g::s) i) q = value (speed (g::s) i) p
      refine split hz ?_ ?_
      · intro i; rw [speed_pre hs.len,speed_pre hs.len,hp]
      · intro i; rw [speed_top hs.len,speed_top hs.len,hp]
    change normalized s g w z μ q = _
    rw [normalized,hp,hf]; rfl
  · have hh : Tendsto (fun p => inv w μ p * p.1⁻¹) (tube w.get) (𝓝 0) := hl.safe.time
    simpa [Function.comp_def,normalized,field,inv,div_eq_mul_inv] using!
      hh.comp (tends_proj w z)
  · apply tendsto_pi_nhds.mpr
    refine split hz ?_ ?_
    · intro i
      rw [embed_pre]
      have hh : Tendsto (fun p => inv w μ p * value (speed s i) p) (tube w.get) (𝓝 0) :=
        hl.safe.vel i
      apply (hh.comp (tends_proj w z)).congr'
      refine Eventually.of_forall fun p => ?_
      change _ = _ * value (speed (g::s) (pre z i)) p
      rw [speed_pre hs.len]; rfl
    · intro i
      rw [embed_top]
      apply ((hl.lim i).comp (tends_proj w z)).congr'
      refine Eventually.of_forall fun p => ?_
      change value (rate s (g.get i)) (proj w z p) / _ =
        (value μ (proj w z p))⁻¹ * value (speed (g::s) (top w hz i)) p
      rw [speed_top hs.len,div_eq_inv_mul]

end Scalar.Tail.Insertion
