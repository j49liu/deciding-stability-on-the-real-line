import Scalar.PhaseOutput
import Scalar.PhaseBase

/-!
# A single faster phase

If the new rate dominates the last clock, choose its sign as the new
clock. For the empty system the comparison scale is reciprocal time.
-/

noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s : System} {w z y : List ℝ} {a : MExpr} {L : Term w.length}
    {g : List MExpr} {μ : MExpr} {v : Vec g.length} {chk : TubeChecks}

private theorem signed_scale {A : Term w.length}
    (hn : Nice w a) (hA : ∀ᶠ p in tube w.get, 0 < A p)
    (hu : Unbounded w.get (fun p => value a p / A p)) :
    ∃ (σ : ℝ) (ν : MExpr), (σ = 1 ∨ σ = -1) ∧ Nice w ν ∧
      (∀ p : Point w.length, value ν p = σ * value a p) ∧
      (∀ᶠ p in tube w.get, 0 < value ν p) := by
  rcases hu with h|h
  · refine ⟨1,a,.inl rfl,hn,fun _ => (one_mul _).symm,?_⟩
    filter_upwards [hA,h.tendsto.eventually (eventually_gt_atTop 0)] with p hp hq
    exact (div_pos_iff_of_pos_right hp).mp hq
  · refine ⟨-1,.sub (.nat 0) a,.inr rfl,(Nice.nat w 0).sub hn,?_,?_⟩
    · intro p; simp [value,MExpr.eval]
    · filter_upwards [hA,h.tendsto.eventually (eventually_gt_atTop 0)] with p hp hq
      change 0 < -(value a p / A p) at hq
      rw [← neg_div] at hq
      simpa [value,MExpr.eval] using (div_pos_iff_of_pos_right hp).mp hq

private theorem single {α : ℝ} (hs : Tower s w) {x : Stream} (hx : Rich x (w++y))
    (hl : Level s w [a] μ (fun _ => α)) (hr : Slow w L (value μ)) :
    Output s w a L x y := by
  obtain ⟨t,ht⟩ := hx.fresh
  let M := preMap hs [a] [t]
  refine ⟨[a]::s,w++[t],.step hs hl rfl,ht,M,preMap_compat hs [a] [t],?_,?_⟩
  · rw [show M.pull = proj w [t] from preMap_pull ..]
    exact Comb.top (g := [a]) hs rfl ⟨0,by simp⟩
  · apply hl.extend hs rfl
    rw [show M.pull = proj w [t] from preMap_pull ..]
    apply (hr.comp (tends_proj w [t])).congr
    exact Eventually.of_forall fun p => (lifted ..).symm

private theorem faster_one {A : Term w.length} {x : Stream}
    (hs : Tower s w) (hx : Rich x (w++y)) (ha : Nice w a) (hn : Nice w (rate s a))
    (hr : Slow w L (value (rate s a)))
    (hA : ∀ᶠ p in tube w.get, 0 < A p)
    (hu : Unbounded w.get (fun p => value (rate s a) p / A p))
    (ht : Bounded w.get (fun p => p.1⁻¹ / A p))
    (hv : ∀ i : Fin w.length, Bounded w.get (fun p => value (speed s i) p / A p)) :
    Output s w a L x y := by
  obtain ⟨σ,ν,hσ,hν,he,hp⟩ := signed_scale hn hA hu
  have hh {B : Term w.length} (hb : Bounded w.get (fun p => B p / A p)) :
      Slow w (inv w ν) B := by
    have h := (hu.ratio hb).const_mul σ
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hA,hp] with p ha hv
    rw [inv,he]
    rw [he] at hv
    have hm := (mul_ne_zero_iff.mp hv.ne').2
    rcases hσ with rfl|rfl <;> field_simp
  have hl : Level s w [a] ν (fun _ => σ) := by
    refine ⟨?_,hν,hp,⟨⟨0,by simp⟩,σ,hσ,Eventually.of_forall he⟩,⟨hh ht,fun i => hh (hv i)⟩,?_,?_⟩
    · intro i
      have hi : [a].get i = a := by simp
      rwa [hi]
    · intro i
      have hi : [a].get i = a := by simp
      rw [hi]
      apply tendsto_const_nhds.congr'
      filter_upwards [hp] with p h
      rw [eq_div_iff h.ne',he]
      rcases hσ with rfl|rfl <;> ring
    · intro k hk
      have h : k ⟨0,by simp⟩ ≠ 0 := fun h => hk (funext fun i =>
        (congrArg k (Fin.ext (by change i.val = 0; have : i.val < 1 := i.isLt; omega) : i = ⟨0,by simp⟩)).trans h)
      change ∑ i : Fin 1, (k i : ℝ) * σ ≠ 0
      rw [Fin.sum_univ_one]
      exact mul_ne_zero (by exact_mod_cast h) (by rcases hσ with rfl|rfl <;> norm_num)
  exact single hs hx hl ((hr.scale σ).congr (Eventually.of_forall fun p => (he p).symm))

theorem empty_insert (X : World chk) (hx : Rich X.x ([]++y)) (ha : Nice [] a)
    {L : Term ([] : List ℝ).length} (hl : Safe [] [] L) (hr : Slow [] L (value (rate [] a))) :
    Output [] [] a L X.x y := by
  have hvalid := Tower.valid X Tower.empty hx.left
  have hg := (X.good _ hx.left).1
  have hn := hvalid.rate ha
  let A : Term 0 := fun p => p.1⁻¹
  have hp : ∀ᶠ p in tube ([] : List ℝ).get, 0 < A p :=
    (positive_time _).mono fun _ h => inv_pos.mpr h
  have hd : Nice [] (.div (.nat 1) (.var 0)) :=
    (Nice.nat [] 1).div (.time []) ((positive_time _).mono fun _ h => h.ne')
  have hA : TermTame (.div (rate [] a) (.div (.nat 1) (.var 0))) [] := by
    refine hn.1.val.div hd.1.val ?_
    filter_upwards [hp] with p he
    simpa [A,MExpr.eval,env] using (show 0 < A p from he).ne'
  obtain ⟨k,hk⟩ := hA
  have ht : Tame ([] : List ℝ).get k (fun p => value (rate [] a) p / A p) := by
    apply hk.congr
    exact Eventually.of_forall fun p => by simp [value,A,MExpr.eval,env]
  rcases Asymptotic.trichotomy hg ht with h|hu
  · obtain ⟨f,_,_,hf⟩ := h
    have hb := Bounded.of_tendsto hf.self_of_nhds
    have hb' : Bounded ([] : List ℝ).get (fun p => p.1 * value (rate [] a) p) := by
      apply bounded_congr hb
      exact Eventually.of_forall fun p => by simp [A,mul_comm]
    have hb'' := base_bounded ha hb' hg
    have he : (Map.refl [] []).pull = id := by
      funext p
      exact Prod.ext rfl (funext fun i => Fin.elim0 i)
    refine ⟨[],[],Tower.empty,hx,Map.refl _ _,Compatible.refl [] [],?_⟩
    rw [he,Function.comp_id,Function.comp_id]
    exact ⟨Comb.bdd [] hb'',hl⟩
  · refine faster_one Tower.empty hx ha hn hr hp hu ?_ (fun i => Fin.elim0 i)
    refine ⟨1,?_⟩
    filter_upwards [positive_time ([] : List ℝ).get] with p hp
    simp [A,hp.ne']

theorem Level.faster (X : World chk) (hs : Tower s w) (h : Level s w g μ v)
    (hz : z.length = g.length) (hx : Rich X.x ((w++z)++y)) (ha : Nice (w++z) a)
    {L : Term (w++z).length} (_hl : Safe (g::s) (w++z) L) (hr : Slow (w++z) L (value (rate (g::s) a)))
    (hu : Unbounded (w++z).get (value (.div (rate (g::s) a) (large w z μ)))) :
    Output (g::s) (w++z) a L X.x y := by
  have ht := Tower.step hs h hz
  obtain ⟨ha',hv⟩ := h.parts hs hz
  exact faster_one ht hx ha ((ht.valid X hx.left).rate ha) hr (h.positive z) hu ha' hv

end Scalar.Tail.Insertion
