import Scalar.ChartTestData

/-!
# Evaluation on coordinate faces

At a face, some coordinates vanish and the rest are strictly positive.
An analytic representative on the positive orthant determines its germ
at zero. Thus independent certificates for different faces can refer to
the same positive formula without including the analytic function in
their finite data.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter
open scoped Topology

abbrev Dom (d n : ℕ) := Domain d (Fin n)
abbrev Fn (d n : ℕ) := FunctionOn d (Fin n)
abbrev Mask := List ℕ

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b : MExpr} {f g : Fn d n}

def On (s : Mask) (u : Ang n) : Prop :=
  ∀ i, if i.val ∈ s then u i = 0 else 0 < u i

@[simp] theorem on_empty {u : Ang n} : On [] u ↔ ∀ i, 0 < u i := by simp [On]

@[simp] theorem on_all {u : Ang n} : On (List.range n) u ↔ u = 0 := by
  simp [On,funext_iff]

@[simp] theorem env_zero (c : Ang d) : chartEnv c (0 : Ang n) = aenv c := by
  ext i
  cases i <;> simp [aenv,env,chartEnv]

theorem continuous_env : Continuous (fun y : Dom d n => chartEnv y.1 y.2) := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_const
  | succ i =>
    simp only [chartEnv]
    by_cases h : i < d
    · simp only [h,dite_true]
      exact (continuous_apply _).comp continuous_fst
    · simp only [h,dite_false]
      by_cases h' : i-d < n
      · simp only [h',dite_true]
        exact (continuous_apply _).comp continuous_snd
      · simp only [h',dite_false]; exact continuous_const

def Evaluates (c : Ang d) (s : Mask) (a : MExpr) (f : Fn d n) : Prop :=
  ∀ᶠ y in 𝓝 ((c,0) : Dom d n), On s y.2 →
    a.Defined (chartEnv y.1 y.2) ∧ a.eval (chartEnv y.1 y.2) = f y

def Guards (c : Ang d) (gs : List MExpr) := ∀ g ∈ gs, g.Defined (aenv c)

@[simp] theorem guards_append {u v : List MExpr} :
    Guards c (u++v) ↔ Guards c u ∧ Guards c v := by simp [Guards]; grind

@[simp] theorem guards_cons {a : MExpr} {u : List MExpr} :
    Guards c (a::u) ↔ a.Defined (aenv c) ∧ Guards c u := by simp [Guards]

@[simp] theorem guards_nil : Guards c [] := by simp [Guards]

theorem Evaluates.congr (h : Evaluates c s a f) (he : f =ᶠ[𝓝 (c,0)] g) :
    Evaluates c s a g := by
  filter_upwards [h,he] with y hy he' hp
  rw [← he']
  exact hy hp

theorem Evaluates.center (h : Evaluates c (List.range n) b f) :
    b.Defined (aenv c) ∧ f (c,0) = b.eval (aenv c) := by
  have h' := (show ∀ᶠ y in 𝓝 ((c,0) : Dom d n), _ from h).self_of_nhds
    ((on_all (n := n)).mpr rfl)
  rw [env_zero] at h'
  exact ⟨h'.1,h'.2.symm⟩

theorem positive_near {p : Dom d n} (h : On [] p.2) :
    ∀ᶠ y in 𝓝 p, On [] y.2 := by
  simp only [on_empty,eventually_all] at *
  exact fun i => (((continuous_apply i).comp continuous_snd).tendsto _).eventually
    (lt_mem_nhds (h i))

theorem positive_patch {P : Dom d n → Prop}
    (h : ∀ᶠ p in 𝓝 ((c,0) : Dom d n), On [] p.2 → P p) :
    ∃ p, ∀ᶠ y in 𝓝 p, P y := by
  have ht : Tendsto (fun t : ℝ => (c,fun _ : Fin n => t)) (𝓝[>] 0)
      (𝓝 ((c,0) : Dom d n)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun _ =>
      tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨t,ht',h'⟩ := ( (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually (eventually_eventually_nhds.mpr h))).exists
  exact ⟨_,(h'.and (positive_near (on_empty.mpr fun _ => ht'))).mono fun _ hp => hp.1 hp.2⟩

theorem extend_positive (ha : AnalyticAt ℝ f (c,0)) (hb : AnalyticAt ℝ g (c,0))
    (h : ∀ᶠ y in 𝓝 ((c,0) : Dom d n), On [] y.2 → f y = g y) :
    f =ᶠ[𝓝 (c,0)] g := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    ((ha.eventually_analyticAt.and hb.eventually_analyticAt).and h)
  have hf : AnalyticOnNhd ℝ f (Metric.ball (c,0) r) := fun _ hy => (he hy).1.1
  have hg : AnalyticOnNhd ℝ g (Metric.ball (c,0) r) := fun _ hy => (he hy).1.2
  obtain ⟨p,hp⟩ := positive_patch (c := c) (P := fun p : Dom d n =>
      p ∈ Metric.ball (c,0) r ∧ f p = g p) (by
    filter_upwards [Metric.ball_mem_nhds (c, (0 : Ang n)) hr] with y hy hy'
    exact ⟨hy,(he hy).2 hy'⟩)
  have hh := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (Metric.isConnected_ball hr).isPreconnected hp.self_of_nhds.1 (hp.mono fun _ h => h.2)
  filter_upwards [Metric.ball_mem_nhds (c,(0 : Ang n)) hr] with _ hy; exact hh hy

theorem Evaluates.unique (ha : Evaluates c [] a f) (hb : Evaluates c [] a g)
    (hf : AnalyticAt ℝ f (c,0)) (hg : AnalyticAt ℝ g (c,0)) : f =ᶠ[𝓝 (c,0)] g := by
  apply extend_positive hf hg
  filter_upwards [ha,hb] with p h h' hp
  exact (h hp).2.symm.trans (h' hp).2

abbrev Row := ℕ × ℕ × Mask × MExpr × MExpr × List MExpr

def Correct (r : Row) : Prop :=
  ∀ c : Ang r.1, Guards c r.2.2.2.2.2 → ∃ f : Fn r.1 r.2.1,
    AnalyticAt ℝ f (c,0) ∧ Evaluates c [] r.2.2.2.1 f ∧ Evaluates c r.2.2.1 r.2.2.2.2.1 f

theorem Correct.get {gs : List MExpr} (h : Correct (d,n,s,a,b,gs)) (hc : Guards c gs)
    (hf : AnalyticAt ℝ f (c,0)) (ha : Evaluates c [] a f) : Evaluates c s b f := by
  obtain ⟨g,hg,hg',hb⟩ := h c hc
  exact hb.congr (hg'.unique ha hg hf)

end Scalar.Tail.Asymptotic.Face
