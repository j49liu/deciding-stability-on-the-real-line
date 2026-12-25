import Scalar.GermSyntax

/-! Continuation of elementary identities along arbitrary real affine lines. -/
noncomputable section
namespace Scalar.Tail
open Set Filter Topology

theorem connected {s : Set ℂ} (h : sᶜ.Countable) : IsPreconnected s := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  simpa using (h.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected

theorem count_zeros {s : Set ℂ} {f : ℂ → ℂ} (h : sᶜ.Countable)
    (hf : AnalyticOnNhd ℂ f s) {x : ℂ} (hx : x ∈ s) (hn : f x ≠ 0) :
    {z ∈ s | f z = 0}.Countable := by
  have hl : IsLindelof {z ∈ s | f z = 0} := isLindelof_iff_lindelofSpace.mpr inferInstance
  apply hl.countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro y hy
  have hp : ∀ᶠ z in 𝓝[≠] y, f z ≠ 0 := by
    rcases (hf y hy.1).eventually_eq_zero_or_eventually_ne_zero with h0|h0
    · exact (hn (hf.eqOn_of_preconnected_of_eventuallyEq
        (g := fun _ => 0) analyticOnNhd_const (connected h) hy.1 h0 hx)).elim
    exact h0
  obtain ⟨u,hu,ho,hy'⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  refine ⟨u,ho,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hy',hy⟩,?_⟩⟩
  rintro z ⟨hz,_,he⟩
  by_contra hne
  exact hu hz hne he

def ray (p v : MExpr.Point) (s : ℝ) : MExpr.Point := fun i => p i + s * v i

def Extension (a : MExpr) (p v : MExpr.Point) : Prop :=
  ∃ (s : Set ℂ) (f : ℂ → ℂ), sᶜ.Countable ∧ AnalyticOnNhd ℂ f s ∧
    ∀ t : ℝ, a.Defined (ray p v t) → (t:ℂ) ∈ s ∧ f t = a.eval (ray p v t)

variable {a : MExpr} {p v : MExpr.Point} {r : ℝ}

theorem extend_line (h : a.Defined (ray p v r)) : Extension a p v := by
  induction a with
  | nat n => exact ⟨univ,fun _ => n,by simp,analyticOnNhd_const,
      fun t _ => ⟨mem_univ _,by simp [MExpr.eval]⟩⟩
  | var i =>
    refine ⟨univ,fun z => p i + z * v i,by simp,?_,fun t _ => ⟨mem_univ _,?_⟩⟩
    · exact fun _ _ => analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    · simp [MExpr.eval,ray]
  | add a b ha hb =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h.1
    obtain ⟨u,g,hu,hg,eg⟩ := hb h.2
    refine ⟨s ∩ u,fun z => f z + g z,by rw [compl_inter]; exact hs.union hu,
      fun z hz => (hf z hz.1).add (hg z hz.2),?_⟩
    intro t ht
    exact ⟨⟨(ef t ht.1).1,(eg t ht.2).1⟩, by simp [MExpr.eval,(ef t ht.1).2,(eg t ht.2).2]⟩
  | sub a b ha hb =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h.1
    obtain ⟨u,g,hu,hg,eg⟩ := hb h.2
    refine ⟨s ∩ u,fun z => f z - g z,by rw [compl_inter]; exact hs.union hu,
      fun z hz => (hf z hz.1).sub (hg z hz.2),?_⟩
    intro t ht
    exact ⟨⟨(ef t ht.1).1,(eg t ht.2).1⟩, by simp [MExpr.eval,(ef t ht.1).2,(eg t ht.2).2]⟩
  | mul a b ha hb =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h.1
    obtain ⟨u,g,hu,hg,eg⟩ := hb h.2
    refine ⟨s ∩ u,fun z => f z * g z,by rw [compl_inter]; exact hs.union hu,
      fun z hz => (hf z hz.1).mul (hg z hz.2),?_⟩
    intro t ht
    exact ⟨⟨(ef t ht.1).1,(eg t ht.2).1⟩, by simp [MExpr.eval,(ef t ht.1).2,(eg t ht.2).2]⟩
  | div a b ha hb =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h.1
    obtain ⟨u,g,hu,hg,eg⟩ := hb h.2.1
    have hz := count_zeros hu hg (eg r h.2.1).1 (by rw [(eg r h.2.1).2]; simpa using h.2.2)
    refine ⟨{z ∈ s ∩ u | g z ≠ 0},fun z => f z / g z,?_,
      fun z h => (hf z h.1.1).div (hg z h.1.2) h.2,?_⟩
    · apply ((hs.union hu).union hz).mono
      intro z
      simp only [mem_compl_iff,mem_ofPred_eq,mem_union,mem_inter_iff]
      tauto
    intro t ht
    have hgt := eg t ht.2.1
    refine ⟨⟨⟨(ef t ht.1).1,hgt.1⟩,by rw [hgt.2]; simpa using ht.2.2⟩,?_⟩
    simp [MExpr.eval,(ef t ht.1).2,hgt.2]
  | sin a ha =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h
    refine ⟨s,fun z => Complex.sin (f z),hs,fun z hz => Complex.analyticAt_sin.comp (hf z hz),?_⟩
    exact fun t ht => ⟨(ef t ht).1,by simp [MExpr.eval,(ef t ht).2]⟩
  | exp a ha =>
    obtain ⟨s,f,hs,hf,ef⟩ := ha h
    exact ⟨s,_,hs,hf.cexp,fun t ht => ⟨(ef t ht).1,by simp [MExpr.eval,(ef t ht).2]⟩⟩

theorem line_agrees (h : a.Defined (ray p v r)) {g : ℂ → ℂ} (hg : ∀ z, AnalyticAt ℂ g z)
    (hz : ∀ᶠ t in 𝓝 r, (a.eval (ray p v t) : ℂ) = g t) (u : ℝ) (hu : a.Defined (ray p v u)) :
    (a.eval (ray p v u) : ℂ) = g u := by
  obtain ⟨s,f,hs,hf,ef⟩ := extend_line h
  have hd : Continuous (ray p v) := by unfold ray; fun_prop
  have hh := hz.and ((hd.tendsto r).eventually (MExpr.regular_near h))
  have hlim : Tendsto Complex.ofReal (𝓝[≠] r) (𝓝[≠] (r:ℂ)) :=
    (Complex.continuous_ofReal.continuousWithinAt).tendsto_nhdsWithin
      (fun t ht => by simpa using ht)
  have he : ∃ᶠ z in 𝓝[≠] (r:ℂ), f z = g z := by
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with t ht
    exact (ef t ht.2).2.trans ht.1
  rw [← (ef u hu).2]
  exact hf.eqOn_of_preconnected_of_frequently_eq (fun z _ => hg z)
    (connected hs) (ef r h).1 he (ef u hu).1

end Scalar.Tail
