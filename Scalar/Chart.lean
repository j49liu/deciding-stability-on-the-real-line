import Scalar.ChartParameters
import Scalar.ChartGeneric
import Scalar.ChartEffective
import Scalar.ChartShift
import Scalar.ChartScale

/-!
# Analytic leading terms after cancellation

Starting from a normally convergent analytic chart at a generic parameter,
the leading-term extraction either certifies its vanishing or gives an
exact factorization with an analytic unit. The new variables are finitely
many ratios of small monomials. The unit is bounded away from zero with
fixed sign on a common neighborhood.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Filter
open scoped Topology

variable {ι Θ α V : Type} [Fintype ι]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [LinearOrder V]
  {l : Filter α} {θ : α → Θ} {u : α → Variables ι} {w : Index ι → V}
  {θ₀ : Θ} {a : Series ι Θ}

abbrev pieces (a : Series ι Θ) := seriesOps.part (minima a).toList a

def factor (a : Series ι Θ) (β : Index ι) :=
  unit ((minima a).erase β) β (Chart.pieces a)

theorem Regular.factor_analytic (h : Regular a θ₀) (β : Index ι) :
    AnalyticAt ℝ (factor a β) ((θ₀,0),0) :=
  unit_analytic (h.part _ β).analytic (fun γ _ => (h.part _ γ).analytic)

theorem Regular.extract (h : Regular a θ₀) (hg : Generic a θ₀)
    (hs : Scale l u w) (ht : Tendsto θ l (𝓝 θ₀)) :
    (∀ p, value a p = 0) ∨
    ∃ β, Leading l θ u w a θ₀ β (Chart.pieces a) ∧
      AnalyticAt ℝ (factor a β) ((θ₀,0),0) ∧
      (∀ᶠ p in 𝓝 ((θ₀,0),0), 0 < factor a β p * a β θ₀ ∧ |a β θ₀|/2 < |factor a β p|) ∧
      Tendsto (fun x => value a (θ x,u x) / mon (u x) β) l (𝓝 (a β θ₀)) ∧
      ∀ᶠ x in l, 0 < value a (θ x,u x) * a β θ₀ := by
  by_cases hn : a = 0
  · left
    simp [hn,value]
  right
  obtain ⟨β,hβ⟩ := Chart.extract (coeff := id) (c := a) h.toNormalAt seriesOps_correct hg hs ht hn
  have hb : Leading l θ u w a θ₀ β (Chart.pieces a) := hβ
  have hf := h.factor_analytic β
  refine ⟨β,hb,hf,?_,hb.limit hs ht,hb.sign hs ht⟩
  have hc : Tendsto (factor a β) (𝓝 ((θ₀,0),0)) (𝓝 (a β θ₀)) := by
    rw [← hb.center]
    exact hf.continuousAt
  exact ((hc.mul_const (a β θ₀)).eventually (lt_mem_nhds (mul_self_pos.mpr hb.nonzero))).and
    (hc.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hb.nonzero))))

omit [NormedSpace ℝ Θ] in
/-- All the new variables really are monomials of positive weight in
the original ordered vector space. -/
theorem Leading.positive_ratios {G : Type} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Module ℚ G] {M : G → α → ℝ} {v : ι → G} {β : Index ι}
    (h : Leading l θ (inputs M v) (weight v) a θ₀ β (Chart.pieces a)) (hm : Realizes l M) :
    let s := (minima a).erase β
    ∃ q : ↥s → G, (∀ i, 0 < q i) ∧
      ∀ᶠ x in l, ratios s β (inputs M v x) = inputs M q x := by
  intro s
  refine ⟨fun γ => weight v γ - weight v β,
    fun γ => sub_pos.mpr (h.first γ γ.property),?_⟩
  have hr : ∀ᶠ x in l, ∀ γ : s,
      M (weight v γ - weight v β) x = mon (inputs M v x) γ / mon (inputs M v x) β :=
    eventually_all.mpr fun γ => hm.ratio_monomial v β γ
  exact hr.mono fun _ hx => funext fun γ => (hx γ).symm

end Scalar.Tail.Chart

namespace Scalar.Tail.Chart

open Filter
open scoped Topology

variable {ι κ Θ : Type} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {θ₀ : Θ}

/-- Substitute monomials of independent variables into a chart. -/
def substitute (n : κ → Index ι) (f : Θ × Variables κ → ℝ) (p : Θ × Variables ι) :=
  f (p.1,fun i => mon p.2 (n i))

theorem substitute_analytic {n : κ → Index ι} {f : Θ × Variables κ → ℝ}
    (hf : AnalyticAt ℝ f (θ₀,0)) (hn : ∀ i, n i ≠ 0) :
    AnalyticAt ℝ (substitute n f) (θ₀,0) := by
  let g (p : Θ × Variables ι) := (p.1,fun i => mon p.2 (n i))
  have hg : AnalyticAt ℝ g (θ₀,0) := by
    apply analyticAt_fst.prod
    apply AnalyticAt.pi
    intro i
    apply Finset.analyticAt_fun_prod
    intro j _
    let π : Θ × Variables ι →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ Θ (Variables ι))
    exact (π.analyticAt _).fun_pow _
  exact hf.comp_of_eq hg (by ext i <;> simp [zero_mon (hn _)])

def bundle (f : (Θ × Variables ι) × Variables κ → ℝ)
    (p : Θ × Variables (ι ⊕ κ)) : ℝ :=
  f ((p.1,fun i => p.2 (.inl i)),fun i => p.2 (.inr i))

theorem bundle_analytic {f : (Θ × Variables ι) × Variables κ → ℝ}
    (hf : AnalyticAt ℝ f ((θ₀,0),0)) : AnalyticAt ℝ (bundle f) (θ₀,0) := by
  let g (p : Θ × Variables (ι ⊕ κ)) :=
    ((p.1,fun i => p.2 (.inl i)),fun i => p.2 (.inr i))
  have hg : AnalyticAt ℝ g (θ₀,0) := by
    let π (j : ι ⊕ κ) : Θ × Variables (ι ⊕ κ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ Θ (Variables (ι ⊕ κ)))
    exact (analyticAt_fst.prod (AnalyticAt.pi fun i => (π (.inl i)).analyticAt _)).prod
      (AnalyticAt.pi fun i => (π (.inr i)).analyticAt _)
  exact hf.comp_of_eq hg rfl

/-- A point supporting the extraction for every possible substitution
of independent monomials of a fixed arity. -/
def Good (ι : Type) [Fintype ι] (f : Θ × Variables κ → ℝ) (θ : Θ) : Prop :=
  ∀ n : κ → Index ι, AnalyticAt ℝ (substitute n f) (θ,0) → HasGenericChart (substitute n f) θ

theorem good_residual [SecondCountableTopology Θ] (f : Θ × Variables κ → ℝ) :
    ∀ᶠ θ in residual Θ, Good ι f θ :=
  eventually_countable_forall.mpr fun n => generic_expansion (substitute n f)

variable {V α : Type} {l : Filter α} {M : V → α → ℝ} {θ : α → Θ}

/-- After substituting small variables the expression is exactly a
monomial times an analytic unit on some smaller tube. -/
def NormalForm [LT V] [Zero V] (l : Filter α) (M : V → α → ℝ)
    (θ : α → Θ) (θ₀ : Θ) (A : α → ℝ) : Prop :=
  (∀ᶠ x in l, A x = 0) ∨
    ∃ b : V, ∃ (J : Type) (_ : Fintype J), ∃ q : J → V, ∃ C : Θ × Variables J → ℝ,
      (∀ i, 0 < q i) ∧ AnalyticAt ℝ C (θ₀,0) ∧ C (θ₀,0) ≠ 0 ∧
      ∀ᶠ x in l, A x = M b x * C (θ x, inputs M q x)

variable [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module ℚ V]

theorem HasGenericChart.normalize {f : Θ × Variables ι → ℝ}
    (h : HasGenericChart f θ₀) (hm : Realizes l M) (ht : Tendsto θ l (𝓝 θ₀))
    {v : ι → V} (hi : LinearIndependent ℚ v) (hp : ∀ i, 0 < v i) :
    NormalForm l M θ θ₀ (fun x => f (θ x,inputs M v x)) := by
  obtain ⟨a,ha,hg,he⟩ := h
  have hs := hm.scale hi hp
  have hv := (ht.prodMk_nhds hs.small).eventually he
  rcases ha.extract hg hs ht with hz | ⟨β,hβ,hf,_⟩
  · left
    exact hv.mono fun x hx => hx.trans (hz _)
  · right
    let s := (minima a).erase β
    obtain ⟨q,hq,hr⟩ := hβ.positive_ratios hm
    refine ⟨weight v β,ι ⊕ ↥s,inferInstance,Sum.elim v q,bundle (factor a β),?_,
      bundle_analytic hf,?_,?_⟩
    · exact Sum.rec hp hq
    · exact fun he => hβ.nonzero (hβ.center.symm.trans he)
    · filter_upwards [hv,hβ.factor,hr,hm.monomial v β] with x hx hfac heq hm'
      rw [hx,hfac,heq,hm']
      rfl

/-- The complete leading-term argument for an arbitrary finite list of
small monomials. Multiplicative dependencies in that list are allowed. -/
theorem Good.normalize [PosSMulMono ℚ V] {f : Θ × Variables κ → ℝ}
    (h : Good ι f θ₀) (hf : AnalyticAt ℝ f (θ₀,0)) (hm : Realizes l M)
    (ht : Tendsto θ l (𝓝 θ₀)) (b : Module.Basis ι ℚ V) (hb : Monomial.Pos b)
    (d : κ → V) (hd : ∀ i, 0 < d i) :
    NormalForm l M θ θ₀ (fun x => f (θ x,inputs M d x)) := by
  obtain ⟨v,n,hi,hp,_,hn,he⟩ := hm.refine b hb d hd
  have h' := (h n (substitute_analytic hf fun i => (hn i).1)).normalize hm ht hi hp
  have heq : ∀ᶠ x in l, f (θ x,inputs M d x) = substitute n f (θ x,inputs M v x) :=
    he.mono fun x hx => congrArg (fun u => f (θ x,u)) (funext hx)
  rcases h' with hz|⟨c,J,hJ,q,C,hq,hc,hne,hf'⟩
  · exact Or.inl ((heq.and hz).mono fun _ h => h.1.trans h.2)
  · exact Or.inr ⟨c,J,hJ,q,C,hq,hc,hne,(heq.and hf').mono fun _ h => h.1.trans h.2⟩

end Scalar.Tail.Chart
