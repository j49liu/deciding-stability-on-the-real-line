import Scalar.ChartDivision
import Scalar.ChartSeries

/-!
# Analyticity of the shifted charts

The formal shift in one coordinate represents removable division.
Normal convergence identifies the power series with the analytic quotient
also on the coordinate hyperplane. Iterating gives the general shift.
Subtracting a shifted series times its monomial removes an orthant, so
the entire finite splitting preserves analyticity.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Filter
open scoped Topology

variable {ι Θ : Type} [Fintype ι]

section Normal
variable [TopologicalSpace Θ] {a : Series ι Θ} {θ₀ : Θ}

theorem NormalAt.shift (h : NormalAt a θ₀) (β : Index ι) :
    NormalAt (seriesOps.shift β a) θ₀ := h.of_piece (β := β) fun _ => Or.inr rfl

theorem NormalAt.rest (h : NormalAt a θ₀) (β : Index ι) :
    NormalAt (seriesOps.rest β a) θ₀ := by
  apply h.of_piece (β := 0)
  intro n
  have he := seriesOps_correct.rest_coeff β a n
  simp only [id_eq] at he
  rw [he,zero_add]
  split <;> simp

theorem NormalAt.value_rest (h : NormalAt a θ₀) (β : Index ι) :
    ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0),
      value (seriesOps.rest β a) p =
        value a p - mon p.2 β * value (seriesOps.shift β a) p := by
  filter_upwards [h.summable,(h.shift β).summable] with p hp hq
  have hs := hp.hasSum.sub (hasSum_place _ β p hq)
  apply Eq.trans _ hs.tsum_eq
  apply tsum_congr
  intro n
  change (a n p.1 - seriesOps.place β (seriesOps.shift β a) n p.1) * mon p.2 n = _
  rw [sub_mul]

/-- Continuity in the small variables for every nearby parameter,
including those where angular continuity has not been assumed. -/
theorem NormalAt.continuous_slice (h : NormalAt a θ₀) :
    ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), ContinuousAt (fun u => value a (p.1,u)) p.2 := by
  obtain ⟨r,hr,w,hw,hb⟩ := h.majorant
  have hu : ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), ∀ i, |p.2 i| < r := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun p : Θ × Variables ι => |p.2 i|) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [hu,(continuous_fst.tendsto (θ₀, (0 : Variables ι))).eventually hb] with p hp hq
  have hv : ∀ᶠ u : Variables ι in 𝓝 p.2, ∀ i, |u i| ≤ r :=
    eventually_all.mpr fun i => ((continuous_apply i).abs.tendsto _).eventually (ge_mem_nhds (hp i))
  apply tendsto_tsum_of_dominated_convergence hw
    (f := fun u n => a n p.1 * mon u n) (g := fun n => a n p.1 * mon p.2 n)
  · exact fun n => ((mon_continuous n).tendsto _).const_mul _
  · filter_upwards [hv] with u hu
    intro n
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (mon_bound hu n) (abs_nonneg _)).trans (hq n)

end Normal

section Coordinate
variable [DecidableEq ι]

def basis (i : ι) : Index ι := Pi.single i 1

omit [Fintype ι] in
theorem basis_le (i : ι) (n : Index ι) : basis i ≤ n ↔ n i ≠ 0 := by
  constructor
  · intro h
    have hi := h i
    exact Nat.one_le_iff_ne_zero.mp (by simpa [basis] using hi)
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa [basis] using Nat.one_le_iff_ne_zero.mpr h
    · simp [basis,hj]

theorem mon_basis (u : Variables ι) (i : ι) : mon u (basis i) = u i := by
  unfold mon
  rw [Finset.prod_eq_single i]
  · simp [basis]
  · intro j _ hj
    simp [basis,hj]
  · simp

theorem value_coordinate (a : Series ι Θ) (i : ι) (p : Θ × Variables ι) :
    value (seriesOps.rest (basis i) a) p =
      value a (p.1,Function.update p.2 i 0) := by
  apply tsum_congr
  intro n
  have he := seriesOps_correct.rest_coeff (basis i) a n
  simp only [id_eq,basis_le] at he
  change seriesOps.rest (basis i) a n p.1 * mon p.2 n =
    a n p.1 * mon (Function.update p.2 i 0) n
  rw [he]
  by_cases hn : n i = 0
  · rw [ite_eq_right (not_not.mpr hn)]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,hn]
    · simp [hj]
  · have hz : mon (Function.update p.2 i 0) n = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hn])
    simp [hn,hz]

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {a : Series ι Θ} {θ₀ : Θ}

private theorem extend_quotient (h : NormalAt a θ₀) {g : Θ × Variables ι → ℝ}
    (hg : AnalyticAt ℝ g (θ₀,0)) (i : ι)
    (he : ∀ᶠ p in 𝓝 (θ₀,0), p.2 i * g p = p.2 i * value a p) :
    g =ᶠ[𝓝 (θ₀,0)] value a := by
  filter_upwards [h.continuous_slice,hg.eventually_analyticAt,
    eventually_eventually_nhds.mpr he] with p hp hq hr
  by_cases hi : p.2 i = 0
  · let u : ℝ → Variables ι := fun t => Function.update p.2 i t
    have hu : Tendsto u (𝓝[≠] 0) (𝓝 p.2) := by
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases hj : j = i
      · simp only [u,hj,hi,Function.update_self]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      · simp [u,hj]
    have ht : Tendsto (fun t => (p.1,u t)) (𝓝[≠] 0) (𝓝 p) :=
      tendsto_const_nhds.prodMk_nhds hu
    apply tendsto_nhds_unique_of_eventuallyEq (hq.continuousAt.tendsto.comp ht)
      (hp.tendsto.comp hu)
    filter_upwards [ht.eventually hr,self_mem_nhdsWithin] with t ht hn
    apply mul_left_cancel₀ (show u t i ≠ 0 from by simpa [u] using hn)
    exact ht
  · exact mul_left_cancel₀ hi hr.self_of_nhds

theorem analytic_shift_basis (h : NormalAt a θ₀) (ha : AnalyticAt ℝ (value a) (θ₀,0)) (i : ι) :
    AnalyticAt ℝ (value (seriesOps.shift (basis i) a)) (θ₀,0) := by
  let ℓ : Θ × Variables ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Θ (Variables ι))
  let v : Θ × Variables ι := (0,Pi.single i 1)
  let P : Θ × Variables ι →L[ℝ] Θ × Variables ι :=
    ContinuousLinearMap.id ℝ _ - ℓ.smulRight v
  have hP (p : Θ × Variables ι) : p - P p = ℓ p • v := sub_sub_cancel _ _
  have proj (p : Θ × Variables ι) : P p = (p.1, Function.update p.2 i 0) := by
    ext j
    · change p.1 - p.2 i • (0:Θ) = p.1
      simp
    · change p.2 j - p.2 i * ((Pi.single i 1 : Variables ι) j) = Function.update p.2 i 0 j
      by_cases hj : j = i <;> simp [hj]
  obtain ⟨g,hg,he⟩ := Division.factor ha P v ℓ hP (by rw [proj]; simp) rfl
  apply hg.congr
  apply extend_quotient (h.shift _) hg i
  filter_upwards [he,h.value_rest (basis i)] with p hp hq
  rw [proj,← value_coordinate] at hp
  rw [mon_basis] at hq
  change ℓ p * g p = _
  rw [← hp,hq,sub_sub_cancel]

end Coordinate

variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {θ₀ : Θ} {a : Series ι Θ}

structure Regular (a : Series ι Θ) (θ₀ : Θ) : Prop extends NormalAt a θ₀ where
  analytic : AnalyticAt ℝ (value a) (θ₀,0)

namespace Regular

theorem shift (h : Regular a θ₀) (β : Index ι) : Regular (seriesOps.shift β a) θ₀ := by
  classical
  induction β using WellFounded.induction (wellFounded_lt (α := Index ι)) with
  | h β ih =>
    by_cases hβ : β = 0
    · simpa [hβ,seriesOps] using h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hβ
    let γ := β - basis i
    have he : γ + basis i = β := tsub_add_cancel_of_le ((basis_le i β).mpr hi)
    have hlt : γ < β := by
      rw [← he]
      apply lt_add_of_pos_right
      exact lt_of_le_of_ne (by exact fun _ => Nat.zero_le _) (fun h => by
        have := congrFun h i
        simp [basis] at this)
    have hg := ih γ hlt
    refine ⟨h.toNormalAt.shift _,?_⟩
    have ha := analytic_shift_basis hg.toNormalAt hg.analytic i
    have heq : seriesOps.shift (basis i) (seriesOps.shift γ a) = seriesOps.shift β a := by
      ext n θ
      simp [seriesOps,← add_assoc,he]
    rwa [heq] at ha

theorem rest (h : Regular a θ₀) (β : Index ι) : Regular (seriesOps.rest β a) θ₀ := by
  have hm : AnalyticAt ℝ (fun p : Θ × Variables ι => mon p.2 β) (θ₀,0) := by
    apply Finset.analyticAt_fun_prod
    intro i _
    let π : Θ × Variables ι →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Θ (Variables ι))
    exact (π.analyticAt _).pow _
  exact ⟨h.toNormalAt.rest _,(h.analytic.sub (hm.mul (h.shift β).analytic)).congr
    ((h.toNormalAt.value_rest β).mono fun _ he => he.symm)⟩

theorem part (h : Regular a θ₀) (l : List (Index ι)) (β : Index ι) :
    Regular (seriesOps.part l a β) θ₀ := by
  induction l generalizing a with
  | nil => exact h
  | cons i l ih =>
    rw [Ops.part]
    split
    · exact h.shift β
    · exact ih (h.rest i)

end Regular
end Scalar.Tail.Chart
