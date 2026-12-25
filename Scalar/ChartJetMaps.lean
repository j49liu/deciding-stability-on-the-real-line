import Scalar.ChartJets

/-! # Elementary jets under substitution and restriction -/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

variable {d k : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {c : Ang d} {f : FunctionOn d κ} {g : κ → FunctionOn d ι}

def changeVars (g : κ → FunctionOn d ι) (p : Domain d ι) : Domain d κ :=
  (p.1,fun j => g j p)

theorem chain_rule (hf : AnalyticAt ℝ f (c,0))
    (hg : ∀ j, AnalyticAt ℝ (g j) (c,0)) (hz : ∀ j, g j (c,0) = 0) (i : ι) :
    dSmall i (f ∘ changeVars g) =ᶠ[𝓝 (c,0)] ∑ j, dSmall i (g j) * (dSmall j f ∘ changeVars g) := by
  have ht : Tendsto (changeVars g) (𝓝 (c,0)) (𝓝 (c,0)) :=
    (continuousAt_fst.tendsto.prodMk_nhds (tendsto_pi_nhds.mpr fun j => by
      simpa only [hz] using! (hg j).continuousAt.tendsto))
  have hga : ∀ᶠ p in 𝓝 (c,0), ∀ j, AnalyticAt ℝ (g j) p :=
    eventually_all.mpr fun j => (hg j).eventually_analyticAt
  filter_upwards [hga,ht.eventually hf.eventually_analyticAt] with p hp hq
  have hder := hasFDerivAt_fst.prodMk
    (hasFDerivAt_pi.mpr (fun j => (hp j).differentiableAt.hasFDerivAt))
  have he : (fderiv ℝ (changeVars g) p) (smallAxis i) =
      ∑ j, dSmall i (g j) p • (smallAxis j : Domain d κ) := by
    rw [show fderiv ℝ (changeVars g) p = _ from hder.fderiv]
    apply Prod.ext
    · simp [Prod.fst_sum,smallAxis]
    · simp [Prod.snd_sum,smallAxis,← Pi.single_smul,Finset.univ_sum_single,dSmall]
  rw [dSmall,fderiv_comp p hq.differentiableAt (show DifferentiableAt ℝ (changeVars g) p from
    hder.differentiableAt),ContinuousLinearMap.comp_apply,he,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem Jet.comp (hf : Jet c k f) (hg : ∀ j, Jet c k (g j)) (hz : ∀ θ j, g j (θ,0) = 0) :
    Jet c k (f ∘ changeVars g) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    have he (θ) : changeVars g (θ,0) = (θ,0) := Prod.ext rfl (funext (hz θ))
    have ha : AnalyticAt ℝ (changeVars g) (c,0) :=
      analyticAt_fst.prod (AnalyticAt.pi fun j => (hg j).1)
    refine ⟨hf.1.comp_of_eq ha (he _),?_,?_⟩
    · simpa only [Function.comp_apply,he] using hf.2.1
    · intro i
      apply Jet.congr _ (chain_rule hf.1 (fun j => (hg j).1) (hz c) i).symm
      apply Jet.sum
      intro j _
      exact ((hg j).2.2 i).mul (ih (hf.2.2 j) (fun j => (hg j).drop))

theorem Jet.pow {F : FunctionOn d ι} (h : Jet c k F) (n : ℕ) : Jet c k (F^n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Jet.prod {σ : Type} {F : σ → FunctionOn d ι} (s : Finset σ)
    (h : ∀ j ∈ s, Jet c k (F j)) : Jet c k (∏ j ∈ s, F j) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact .one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Jet.mon (n : Index ι) : Jet c k (fun p : Domain d ι => Chart.mon p.2 n) := by
  have he : (fun p : Domain d ι => Chart.mon p.2 n) =
      ∏ i, (fun p : Domain d ι => p.2 i) ^ n i := by
    ext p
    simp [Chart.mon]
  rw [he]
  exact Jet.prod _ fun i _ => (Jet.coord i).pow _

namespace Prepared

theorem comp (hf : Prepared c f) (hg : ∀ j, Prepared c (g j))
    (hz : ∀ θ j, g j (θ,0) = 0) : Prepared c (f ∘ changeVars g) :=
  fun k => (hf k).comp (fun j => hg j k) hz

theorem project (hf : Prepared c f) (e : κ → ι) :
    Prepared c (fun p : Domain d ι => f (p.1,fun j => p.2 (e j))) :=
  hf.comp (g := fun j p => p.2 (e j)) (fun _ _ => Jet.coord _) (fun _ _ => rfl)

theorem substitute (hf : Prepared c f) {n : κ → Index ι} (hn : ∀ j, n j ≠ 0) :
    Prepared c (Chart.substitute n f) :=
  hf.comp (g := fun j p => Chart.mon p.2 (n j)) (fun _ _ => Jet.mon _)
    (fun _ j => zero_mon (hn j))

theorem restrict (hf : Prepared c f) (i : κ) :
    Prepared c (fun p : Domain d κ => f (p.1,Function.update p.2 i 0)) := by
  apply hf.comp (g := fun j p => Function.update p.2 i 0 j)
  · intro j k
    by_cases hj : j = i
    · simpa [hj] using! (Jet.zero (c := c) (k := k) (ι := κ))
    · simpa [hj] using! (Jet.coord (d := d) (c := c) (k := k) j)
  · intro θ j
    by_cases hj : j = i <;> simp [hj]

end Prepared
end Scalar.Tail.Asymptotic
