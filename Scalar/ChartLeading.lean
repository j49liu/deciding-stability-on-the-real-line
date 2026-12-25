import Scalar.ChartSeries

/-!
# Leading monomial and unit factor of a chart

Among the finitely many minimal support indices, choose the one with
least weight. Every other ratio to this leading monomial tends to zero.
The unit factor is the corresponding shifted chart plus a finite sum
of shifted charts multiplied by the new ratio variables. The resulting
identity is exact on a neighborhood, and the limit of the quotient is
the nonzero leading coefficient.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Filter
open scoped Topology

variable {ι Θ α V : Type} [Fintype ι]

theorem weights_injective [AddCommGroup V] [Module ℚ V] {v : ι → V}
    (hv : LinearIndependent ℚ v) :
    Function.Injective (fun n : Index ι => ∑ i, (n i : ℚ) • v i) := by
  intro n m h
  ext i
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp hv (fun i => (n i : ℚ))
    (fun i => (m i : ℚ)) h i

/-- Along the filter, independent small monomials are ordered by weight,
with the largest in magnitude having the smallest weight. -/
structure Scale [LinearOrder V] (l : Filter α) (u : α → Variables ι)
    (w : Index ι → V) : Prop where
  small : Tendsto u l (𝓝 0)
  pos : ∀ᶠ x in l, ∀ i, 0 < u x i
  independent : Function.Injective w
  ratio : ∀ β γ, w β < w γ → Tendsto (fun x => mon (u x) γ / mon (u x) β) l (𝓝 0)

/-- The variables corresponding to the strict subleading ratios. -/
abbrev Ratios (s : Finset (Index ι)) := (↥s → ℝ)

def ratios (s : Finset (Index ι)) (β : Index ι) (u : Variables ι) : Ratios s :=
  fun γ => mon u γ / mon u β

def unit (s : Finset (Index ι)) (β : Index ι) (d : Index ι → Series ι Θ)
    (p : (Θ × Variables ι) × Ratios s) : ℝ :=
  value (d β) p.1 + ∑ γ : s, p.2 γ * value (d γ) p.1

@[simp] theorem unit_center (s : Finset (Index ι)) (β : Index ι)
    (d : Index ι → Series ι Θ) (θ : Θ) :
    unit s β d ((θ,0),0) = d β 0 θ := by simp [unit]

theorem unit_mul (s : Finset (Index ι)) {β : Index ι} (hβ : β ∈ s)
    (d : Index ι → Series ι Θ) (p : Θ × Variables ι) (hu : ∀ i, 0 < p.2 i) :
    mon p.2 β * unit (s.erase β) β d (p,ratios (s.erase β) β p.2) =
      ∑ γ ∈ s, mon p.2 γ * value (d γ) p := by
  rw [← Finset.add_sum_erase s _ hβ,unit,mul_add,Finset.mul_sum]
  congr 1
  rw [← Finset.sum_coe_sort (s.erase β)]
  apply Finset.sum_congr rfl
  intro γ _
  change mon p.2 β * (mon p.2 γ / mon p.2 β * _) = _
  rw [← mul_assoc,mul_div_cancel₀ _ (mon_pos hu β).ne']

section Analytic
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- Only projections, products and sums are used after the splitting. -/
theorem unit_analytic {s : Finset (Index ι)} {β : Index ι} {d : Index ι → Series ι Θ}
    {θ₀ : Θ} (hβ : AnalyticAt ℝ (value (d β)) (θ₀,0))
    (h : ∀ γ ∈ s, AnalyticAt ℝ (value (d γ)) (θ₀,0)) :
    AnalyticAt ℝ (unit s β d) ((θ₀,0),0) := by
  let f : ↥s → ((Θ × Variables ι) × Ratios s) → ℝ :=
    fun γ p => p.2 γ * value (d γ) p.1
  have he : unit s β d = (fun p => value (d β) p.1) + ∑ γ, f γ := by
    ext p
    simp [unit,f]
  rw [he]
  apply (hβ.comp (f := Prod.fst) (x := ((θ₀, (0 : Variables ι)), (0 : Ratios s))) analyticAt_fst).add
  apply Finset.analyticAt_sum
  intro γ _
  have hc : AnalyticAt ℝ (fun v : Ratios s => v γ) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥s => ℝ) γ).analyticAt _
  exact (hc.comp (f := Prod.snd) (x := ((θ₀, (0 : Variables ι)), (0 : Ratios s))) analyticAt_snd).mul ((h γ γ.property).comp (f := Prod.fst) (x := ((θ₀, (0 : Variables ι)), (0 : Ratios s))) analyticAt_fst)

end Analytic

variable [TopologicalSpace Θ] {θ₀ : Θ} {a : Series ι Θ}

theorem unit_continuous {s : Finset (Index ι)} {β : Index ι} {d : Index ι → Series ι Θ}
    (hβ : NormalAt (d β) θ₀) (h : ∀ γ ∈ s, NormalAt (d γ) θ₀) :
    ContinuousAt (unit s β d) ((θ₀,0),0) := by
  let x := ((θ₀, (0 : Variables ι)), (0 : Ratios s))
  have ha := hβ.continuous.comp (f := Prod.fst) (x := x) continuousAt_fst
  apply ha.tendsto.add
  apply tendsto_finsetSum
  intro γ _
  exact ((continuous_apply γ).continuousAt.comp (f := Prod.snd) (x := x) continuousAt_snd).mul
    ((h γ γ.property).continuous.comp (f := Prod.fst) (x := x) continuousAt_fst)

/-- On a common parameter domain where identities propagate, a generic
point preserves the support of the coefficient array. -/
def Generic (a : Series ι Θ) (θ₀ : Θ) : Prop := ∀ n, a n ≠ 0 → a n θ₀ ≠ 0

variable [LinearOrder V] {l : Filter α} {u : α → Variables ι} {w : Index ι → V}
  {θ : α → Θ}

/-- Data supplied by the leading-term extraction. The identities of
functions and the smallness of every new ratio hold along one filter. -/
structure Leading (l : Filter α) (θ : α → Θ) (u : α → Variables ι) (w : Index ι → V)
    (a : Series ι Θ) (θ₀ : Θ) (β : Index ι) (d : Index ι → Series ι Θ) : Prop where
  mem : β ∈ minima a
  first : ∀ γ ∈ (minima a).erase β, w β < w γ
  nonzero : a β θ₀ ≠ 0
  pieces : ∀ γ ∈ minima a, NormalAt (d γ) θ₀ ∧ d γ 0 = a γ
  small : Tendsto (fun x => ratios ((minima a).erase β) β (u x)) l (𝓝 0)
  factor : ∀ᶠ x in l, value a (θ x,u x) = mon (u x) β *
    unit ((minima a).erase β) β d ((θ x,u x),ratios ((minima a).erase β) β (u x))

theorem extract {C : Type} {o : Ops ι C} {coeff : C → Series ι Θ} {c : C}
    (h : NormalAt (coeff c) θ₀) (ho : o.Correct coeff) (hg : Generic (coeff c) θ₀)
    (hs : Scale l u w) (ht : Tendsto θ l (𝓝 θ₀)) (hne : coeff c ≠ 0) :
    ∃ β : Index ι, Leading l θ u w (coeff c) θ₀ β
      (coeff ∘ o.part (minima (coeff c)).toList c) := by
  obtain ⟨β,hβ,hw⟩ := Finset.exists_min_image (minima (coeff c)) w (minima_nonempty.mpr hne)
  obtain ⟨d,hd,hn,he⟩ := h.split ho
  rw [← hd]
  have hlt : ∀ γ ∈ (minima (coeff c)).erase β, w β < w γ := by
    intro γ hγ
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hγ
    exact lt_of_le_of_ne (hw γ hmem) (fun h => hne (hs.independent h.symm))
  refine ⟨β,hβ,hlt,hg β (mem_minima.mp hβ).1,hn,?_,?_⟩
  · rw [tendsto_pi_nhds]
    exact fun γ => hs.ratio β γ (hlt γ γ.property)
  · filter_upwards [(ht.prodMk_nhds hs.small).eventually he,hs.pos] with x hx hp
    exact hx.trans (unit_mul _ hβ (coeff ∘ d) (θ x,u x) hp).symm

namespace Leading

variable {β : Index ι} {d : Index ι → Series ι Θ}

theorem center (h : Leading l θ u w a θ₀ β d) :
    unit ((minima a).erase β) β d ((θ₀,0),0) = a β θ₀ := by
  rw [unit_center,(h.pieces _ h.mem).2]

theorem limit (h : Leading l θ u w a θ₀ β d) (hs : Scale l u w) (ht : Tendsto θ l (𝓝 θ₀)) :
    Tendsto (fun x => value a (θ x,u x) / mon (u x) β) l (𝓝 (a β θ₀)) := by
  have hc : ContinuousAt (unit ((minima a).erase β) β d) ((θ₀,0),0) :=
    unit_continuous (h.pieces _ h.mem).1
      (fun γ hγ => (h.pieces _ (Finset.mem_of_mem_erase hγ)).1)
  rw [← h.center]
  apply (hc.tendsto.comp ((ht.prodMk_nhds hs.small).prodMk_nhds h.small)).congr'
  filter_upwards [h.factor,hs.pos] with x hx hp
  rw [hx,mul_div_cancel_left₀ _ (mon_pos hp β).ne']
  rfl

theorem sign (h : Leading l θ u w a θ₀ β d) (hs : Scale l u w) (ht : Tendsto θ l (𝓝 θ₀)) :
    ∀ᶠ x in l, 0 < value a (θ x,u x) * a β θ₀ := by
  have hn := sq_pos_of_ne_zero h.nonzero
  rw [sq] at hn
  filter_upwards [((h.limit hs ht).mul_const (a β θ₀)).eventually
    (lt_mem_nhds hn),hs.pos] with x hx hp
  change 0 < _ / _ * _ at hx
  rw [div_mul_eq_mul_div] at hx
  exact (div_pos_iff_of_pos_right (mon_pos hp β)).mp hx

end Leading

/-- The zero alternative or a leading monomial with a nonzero unit. -/
theorem dichotomy (h : NormalAt a θ₀) (hg : Generic a θ₀)
    (hs : Scale l u w) (ht : Tendsto θ l (𝓝 θ₀)) :
    (∀ p, value a p = 0) ∨ ∃ β d, Leading l θ u w a θ₀ β d := by
  by_cases hn : a = 0
  · left
    simp [hn,value]
  · right
    obtain ⟨β,hβ⟩ := extract (coeff := id) (c := a) h seriesOps_correct hg hs ht hn
    exact ⟨β,_,hβ⟩

end Scalar.Tail.Chart
