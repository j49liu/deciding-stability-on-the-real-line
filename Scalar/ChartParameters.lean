import Scalar.ChartExpansion
import Scalar.ChartLeading

/-!
# Simultaneously generic parameters for analytic charts

On a sufficiently small connected ball, every Taylor coefficient of one
chart is analytic. A nonzero coefficient on that ball has no open set of
zeros. A countable subcover and Baire's theorem provide a dense set of
parameters at which the support is preserved. The same parameters work
for a countable family of charts of possibly different arities.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Set Filter
open scoped Topology

variable {ι Θ : Type} [Fintype ι] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  {θ₀ : Θ} {a : Series ι Θ}

theorem Regular.coefficient_analytic (h : Regular a θ₀) (n : Index ι) :
    AnalyticAt ℝ (a n) θ₀ := by
  let f (θ : Θ) := (θ,(0 : Variables ι))
  have hf : AnalyticAt ℝ f θ₀ := analyticAt_id.prod analyticAt_const
  have he : a n = value (seriesOps.shift n a) ∘ f := by
    ext θ
    simp [f,seriesOps]
  rw [he]
  exact (h.shift n).analytic.comp (f := f) (x := θ₀) hf

theorem Regular.congr {b : Series ι Θ} (h : Regular a θ₀)
    (he : ∀ᶠ θ in 𝓝 θ₀, ∀ n, a n θ = b n θ) : Regular b θ₀ := by
  obtain ⟨r,hr,w,hw,hb⟩ := h.majorant
  refine ⟨⟨fun n => (h.cont n).congr (he.mono fun _ hx => hx n),r,hr,w,hw,?_⟩,
    h.analytic.congr ?_⟩
  · filter_upwards [hb,he] with θ hθ he'
    intro n
    rw [← he' n]
    exact hθ n
  · filter_upwards [(continuous_fst.tendsto (θ₀,(0 : Variables ι))).eventually he] with p hp
    exact tsum_congr fun n => congrArg (· * mon p.2 n) (hp n)

/-- A chart whose nonzero coefficients remain nonzero at the center. -/
def HasGenericChart (f : Θ × Variables ι → ℝ) (θ₀ : Θ) : Prop :=
  ∃ a : Series ι Θ, Regular a θ₀ ∧ Generic a θ₀ ∧ f =ᶠ[𝓝 (θ₀,0)] value a

private theorem residual_nonzero {U : Set Θ} {g : Θ → ℝ} (ho : IsOpen U)
    (hc : IsPreconnected U) (ha : AnalyticOnNhd ℝ g U) :
    ∀ᶠ θ in residual Θ, θ ∈ U → g θ = 0 → ∀ y ∈ U, g y = 0 := by
  let S := {θ | θ ∈ U → g θ = 0 → ∀ y ∈ U, g y = 0}
  suffices hh : Dense (interior S) from
    mem_of_superset (residual_of_dense_open isOpen_interior hh) interior_subset
  rw [dense_iff_inter_open]
  intro V hv hn
  by_cases h : ∃ θ ∈ V ∩ U, g θ ≠ 0
  · obtain ⟨θ,hθ,he⟩ := h
    refine ⟨θ,hθ.1,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((ha θ hθ.2).continuousAt.eventually_ne he).mono fun _ hx _ hz => (hx hz).elim
  · push Not at h
    obtain ⟨θ,hθ⟩ := hn
    refine ⟨θ,hθ,mem_interior_iff_mem_nhds.mpr (mem_of_superset (hv.mem_nhds hθ) ?_)⟩
    intro x hx hxu _ y hy
    have hz : g =ᶠ[𝓝 x] 0 := mem_of_superset ((hv.inter ho).mem_nhds ⟨hx,hxu⟩) h
    exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hxu hz hy

private theorem good_ball {f : Θ × Variables ι → ℝ} (ha : AnalyticAt ℝ f (θ₀,0)) :
    ∃ U : Set Θ, ∃ a : Series ι Θ, θ₀ ∈ U ∧ IsOpen U ∧
      ∀ᶠ θ in residual Θ, θ ∈ U → Regular a θ ∧ Generic a θ ∧ f =ᶠ[𝓝 (θ,0)] value a := by
  classical
  obtain ⟨a,h⟩ := regular_expansion_near ha
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp h
  let U := Metric.ball θ₀ r
  have hg : ∀ᶠ θ in residual Θ, ∀ n, θ ∈ U → a n θ = 0 → ∀ y ∈ U, a n y = 0 :=
    eventually_countable_forall.mpr fun n =>
      residual_nonzero Metric.isOpen_ball (Metric.isConnected_ball hr).isPreconnected
        (fun _ hy => (hw hy).1.coefficient_analytic n)
  let b : Series ι Θ := fun n => if ∀ y ∈ U, a n y = 0 then 0 else a n
  refine ⟨U,b,Metric.mem_ball_self hr,Metric.isOpen_ball,?_⟩
  filter_upwards [hg] with θ hθ
  intro hθu
  obtain ⟨hareg,haf⟩ := hw hθu
  have he : ∀ᶠ y in 𝓝 θ, ∀ n, a n y = b n y := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hθu] with y hy n
    unfold b
    split
    · rename_i hzero
      exact hzero _ hy
    · rfl
  refine ⟨hareg.congr he,?_,haf.trans ?_⟩
  · intro n hn
    unfold b at *
    split at hn
    · contradiction
    · rename_i hne
      simpa [hne] using mt (hθ n hθu) hne
  · filter_upwards [(continuous_fst.tendsto (θ,(0 : Variables ι))).eventually he] with p hp
    exact tsum_congr fun n => congrArg (· * mon p.2 n) (hp n)

variable [SecondCountableTopology Θ]

/-- One countable list of coefficient arrays suffices before the generic
parameter is chosen. Thus a new chart obtained after cancellation can
again be selected from a countable family. -/
theorem candidate_list (f : Θ × Variables ι → ℝ) :
    ∃ seq : ℕ → Series ι Θ, ∀ᶠ θ in residual Θ, AnalyticAt ℝ f (θ,0) →
      ∃ k, Regular (seq k) θ ∧ Generic (seq k) θ ∧ f =ᶠ[𝓝 (θ,0)] value (seq k) := by
  classical
  let D := {θ | AnalyticAt ℝ f (θ,0)}
  choose U a hm ho hg using fun x : D => good_ball (f := f) (θ₀ := x.val) x.property
  obtain ⟨I,hi,hs⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm ⟨x,hx⟩⟩)
  let : Countable I := hi.to_subtype
  obtain ⟨g,hg'⟩ := Countable.exists_injective_nat I
  refine ⟨Function.extend g (fun i : I => a i) (fun _ => 0),?_⟩
  have h := eventually_countable_forall.mpr fun i : I => hg i
  filter_upwards [h] with θ hθ
  intro hreg
  obtain ⟨i,him,hθi⟩ := mem_iUnion₂.mp (hs hreg)
  refine ⟨g ⟨i,him⟩,?_⟩
  rw [hg'.extend_apply]
  exact hθ ⟨i,him⟩ hθi

/-- No arithmetic assumptions on the coefficient functions are needed
for existence of a generic expansion. -/
theorem generic_expansion (f : Θ × Variables ι → ℝ) :
    ∀ᶠ θ in residual Θ, AnalyticAt ℝ f (θ,0) → HasGenericChart f θ := by
  obtain ⟨seq,h⟩ := candidate_list f
  filter_upwards [h] with θ hθ
  intro hreg
  obtain ⟨k,hk⟩ := hθ hreg
  exact ⟨seq k,hk⟩

/-- One common dense set of good base points works for every member
of a countable family, with no bound on the number of small variables. -/
theorem common_parameters [BaireSpace Θ] {I : Type} [Countable I]
    (κ : I → Type) [∀ i, Fintype (κ i)] (f : ∀ i, Θ × Variables (κ i) → ℝ) :
    Dense {θ | ∀ i, AnalyticAt ℝ (f i) (θ,0) → HasGenericChart (f i) θ} :=
  dense_of_mem_residual (eventually_countable_forall.mpr fun i => generic_expansion (f i))

end Scalar.Tail.Chart
