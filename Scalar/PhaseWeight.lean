import Scalar.PhaseAttach

/-! Multiplicative weights express the separation of adjacent speeds. -/
noncomputable section
namespace Scalar.Tail.Insertion
open Asymptotic Filter Topology TermTame

variable {s r : System} {w z u y : List ℝ} {g b : List MExpr}
  {μ ν : MExpr} {v : Vec g.length} {v' : Vec b.length}
  {L F H : Term w.length}

theorem zero_times_bdd {A B : Term w.length} (h : Tendsto A (tube w.get) (𝓝 0))
    (hb : Bounded w.get B) : Tendsto (fun p => A p * B p) (tube w.get) (𝓝 0) := by
  obtain ⟨m,hm⟩ := hb
  exact h.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (a := m) (by simpa [Function.comp_def] using hm))

theorem Slow.comp (h : Slow w L F) {f : Point z.length → Point w.length}
    (hf : Tendsto f (tube z.get) (tube w.get)) : Slow z (L ∘ f) (F ∘ f) :=
  (show Tendsto (fun p => L p * F p) (tube w.get) (𝓝 0) from h).comp hf

theorem Slow.scale (h : Slow w L F) (q : ℝ) : Slow w L (fun p => q * F p) := by
  unfold Slow at *
  simpa [mul_left_comm] using! h.const_mul q

theorem Slow.congr (h : Slow w L F) (he : F =ᶠ[tube w.get] H) : Slow w L H := by
  unfold Slow at *
  apply h.congr'
  filter_upwards [he] with p hp; rw [hp]

theorem Slow.of_ratio (h : Slow w L F) (hn : ∀ᶠ p in tube w.get, 0 < F p)
    (hb : Bounded w.get (fun p => H p / F p)) : Slow w L H := by
  apply (zero_times_bdd (w := w) h hb).congr'
  filter_upwards [hn] with p hp
  field_simp

theorem Level.parts (hl : Level s w g μ v) (hs : Tower s w) (hz : z.length = g.length) :
    Bounded (w++z).get (fun p => p.1⁻¹ / value (large w z μ) p) ∧
      ∀ i : Fin (w++z).length, Bounded (w++z).get
        (fun p => value (speed (g::s) i) p / value (large w z μ) p) := by
  constructor
  · have ht : Tendsto (fun p => inv w μ p * p.1⁻¹) (tube w.get) (𝓝 0) := hl.safe.time
    apply bounded_congr (bounded_comp (Bounded.of_tendsto ht) (tends_proj w z))
    exact Eventually.of_forall fun p => by simp only [Function.comp_apply,inv,lifted,div_eq_inv_mul]; rfl
  · refine split hz ?_ ?_
    · intro i
      have ht : Tendsto (fun p => inv w μ p * value (speed s i) p) (tube w.get) (𝓝 0) :=
        hl.safe.vel i
      apply bounded_congr (bounded_comp (Bounded.of_tendsto ht) (tends_proj w z))
      exact Eventually.of_forall fun p => by simp only [Function.comp_apply,inv,lifted,
        div_eq_inv_mul,speed_pre hs.len]
    · intro i
      apply bounded_congr (bounded_comp (Bounded.of_tendsto (hl.lim i)) (tends_proj w z))
      exact Eventually.of_forall fun p => by simp only [Function.comp_apply,lifted,speed_top hs.len]

theorem Level.extend (hl : Level s w g μ v) (hs : Tower s w) (hz : z.length = g.length)
    {W : Term (w++z).length} (h : Slow (w++z) W (value (large w z μ))) :
    Safe (g::s) (w++z) W := by
  obtain ⟨ht,hi⟩ := hl.parts hs hz
  exact ⟨h.of_ratio (hl.positive z) ht,fun i => h.of_ratio (hl.positive z) (hi i)⟩

theorem Level.weight (hl : Level s w g μ v) (hs : Tower s w) (hz : z.length = g.length)
    {W : Term (w++z).length} (h : Safe (g::s) (w++z) W) :
    Slow (w++z) W (value (large w z μ)) := by
  obtain ⟨i,σ,_,he⟩ := hl.choose
  apply ((h.vel (top w hz i)).scale σ).congr
  filter_upwards [(tends_proj w z).eventually he] with p hp
  rw [lifted,speed_top hs.len,hp]

theorem Attach.safe {M : Map s w r u} (a : Attach M g b z y) (hs : Tower s w) (hr : Tower r u)
    (hl : Level s w g μ v) (hr' : Level r u b ν v')
    (hclock : ∀ p, value ν p = value μ (M.pull p) / (a.d : ℝ))
    {W : Term (w++z).length} (hw : Safe (g::s) (w++z) W) :
    Safe (b::r) (u++y) (W ∘ (a.map hs hr).pull) := by
  apply hr'.extend hr a.hr
  apply (((hl.weight hs a.hl hw).comp (a.map hs hr).tends).scale (a.d:ℝ)⁻¹).congr
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply,lifted,hclock,a.projection,div_eq_inv_mul]

end Scalar.Tail.Insertion
