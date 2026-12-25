import Scalar.ChartJetMaps

/-!
# Elementary coefficients after removable division

For the Euler operator in variable i, the equation
    m g + uᵢ ∂ᵢ g = h
determines the constant term of g from that of h when m is positive.
Differentiating gives the same equation for each derivative of g, with
m increased by one in direction i. Taking m = 1 treats a chart divided
by uᵢ after subtracting its restriction to the face.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

variable {d k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {c : Ang d}
  {f g : FunctionOn d ι}

private theorem commute (hf : AnalyticAt ℝ f (c,0)) (i j : ι) :
    dSmall i (dSmall j f) =ᶠ[𝓝 (c,0)] dSmall j (dSmall i f) := by
  filter_upwards [hf.eventually_analyticAt] with p hp
  have he (i j : ι) : dSmall i (dSmall j f) p = fderiv ℝ (fderiv ℝ f) p (smallAxis i) (smallAxis j) := by
    unfold dSmall
    rw [fderiv_clm_apply hp.fderiv.differentiableAt
      (differentiableAt_const (smallAxis (d := d) j)),fderiv_fun_const]
    simp
  rw [he,he]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega.eq _ _

theorem dSmall_euler (hf : AnalyticAt ℝ f (c,0)) (m : ℕ) (i j : ι) :
    dSmall j ((fun _ => (m:ℝ)) * f + (fun p => p.2 i) * dSmall i f) =ᶠ[𝓝 (c,0)]
      (fun _ => ((m + if i = j then 1 else 0 : ℕ):ℝ)) * dSmall j f +
        (fun p => p.2 i) * dSmall i (dSmall j f) := by
  let π : Domain d ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  filter_upwards [hf.eventually_analyticAt,commute hf j i] with p hp he
  have hc : DifferentiableAt ℝ (fun _ : Domain d ι => (m : ℝ)) p := differentiableAt_const _
  have hd := (analytic_D hp i).differentiableAt
  change dSmall j ((fun _ => (m:ℝ)) * f + (⇑π) * dSmall i f) p = _
  rw [dSmall,fderiv_add (hc.mul hp.differentiableAt) (π.differentiableAt.mul hd),
    fderiv_mul hc hp.differentiableAt,fderiv_mul π.differentiableAt hd,π.fderiv,fderiv_fun_const]
  have hv : π (smallAxis j) = if i = j then 1 else 0 := Pi.single_apply _ _ _
  have hv' : π p = p.2 i := rfl
  change dSmall j (dSmall i f) p = _ at he
  unfold dSmall at he ⊢
  simp only [add_apply,smul_apply,smul_eq_mul,
    Pi.add_apply,Pi.mul_apply,he,hv,hv']
  by_cases hij : i = j
  · subst j; simp; ring
  · simp [hij]

private theorem jet_euler (hf : AnalyticAt ℝ f (c,0)) {m : ℕ} (hm : 0 < m) (i : ι)
    (he : Jet c k ((fun _ => (m:ℝ)) * f + (fun p => p.2 i) * dSmall i f)) :
    Jet c k f := by
  induction k generalizing f m with
  | zero => trivial
  | succ k ih =>
    refine ⟨hf,?_,?_⟩
    · have hv := he.2.1.div (Coefficient.nat m) (by exact_mod_cast hm.ne')
      apply hv.congr
      refine Eventually.of_forall fun θ => ?_
      have hm' : (m:ℝ) ≠ 0 := by positivity
      simp [hm']
    · intro j
      exact ih (analytic_D hf j) (show 0 < m + (if i = j then 1 else 0) by omega)
        ((he.2.2 j).congr (dSmall_euler hf m i j))

theorem Prepared.remove_factor (hg : AnalyticAt ℝ g (c,0)) (i : ι)
    (he : Prepared c ((fun p => p.2 i) * g)) : Prepared c g := by
  let π : Domain d ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
  have heq : dSmall i ((⇑π)*g) =ᶠ[𝓝 (c,0)]
      (fun _ => ((1:ℕ):ℝ)) * g + (fun p => p.2 i) * dSmall i g := by
    filter_upwards [hg.eventually_analyticAt] with p hp
    rw [dSmall,fderiv_mul π.differentiableAt hp.differentiableAt,π.fderiv]
    have hv : π (smallAxis i) = 1 := Pi.single_eq_same _ _
    have hv' : π p = p.2 i := rfl
    simp [hv,hv',dSmall,add_comm]
  exact fun k => jet_euler hg Nat.one_pos i (((he.derivative i) k).congr heq)

/-- A finite construction using only the operations on charts. In the
last rule the numerator vanishes on the coordinate face, so division
has a removable value there. -/
inductive Constructed (c : Ang d) :
    {ι : Type} → [Fintype ι] → [DecidableEq ι] → FunctionOn d ι → Prop where
  | coeffTerm {ι : Type} [Fintype ι] [DecidableEq ι] {a : Ang d → ℝ}
      (ha : AnalyticAt ℝ a c) (hb : Coefficient c a) :
      Constructed c (fun p : Domain d ι => a p.1)
  | coord {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
      Constructed c (fun p : Domain d ι => p.2 i)
  | congr {ι : Type} [Fintype ι] [DecidableEq ι] {f g : FunctionOn d ι}
      (hf : Constructed c f) (he : f =ᶠ[𝓝 (c,0)] g) : Constructed c g
  | add {ι : Type} [Fintype ι] [DecidableEq ι] {f g : FunctionOn d ι}
      (hf : Constructed c f) (hg : Constructed c g) : Constructed c (f+g)
  | sub {ι : Type} [Fintype ι] [DecidableEq ι] {f g : FunctionOn d ι}
      (hf : Constructed c f) (hg : Constructed c g) : Constructed c (f-g)
  | mul {ι : Type} [Fintype ι] [DecidableEq ι] {f g : FunctionOn d ι}
      (hf : Constructed c f) (hg : Constructed c g) : Constructed c (f*g)
  | inv {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
      (hf : Constructed c f) (hn : f (c,0) ≠ 0) : Constructed c f⁻¹
  | sin {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
      (hf : Constructed c f) : Constructed c (fun p => Real.sin (f p))
  | cos {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
      (hf : Constructed c f) : Constructed c (fun p => Real.cos (f p))
  | exp {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
      (hf : Constructed c f) : Constructed c (fun p => Real.exp (f p))
  | substitute {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {f : FunctionOn d κ} (hf : Constructed c f) {n : κ → Index ι} (hn : ∀ j, n j ≠ 0) :
      Constructed c (Chart.substitute n f)
  | restrict {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
      (hf : Constructed c f) (i : ι) :
      Constructed c (fun p : Domain d ι => f (p.1,Function.update p.2 i 0))
  | remove_factor {ι : Type} [Fintype ι] [DecidableEq ι] {g : FunctionOn d ι}
      (hg : AnalyticAt ℝ g (c,0)) (i : ι) (he : Constructed c ((fun p => p.2 i) * g)) :
      Constructed c g

namespace Constructed

theorem prepared (h : Constructed c f) : Prepared c f := by
  induction h with
  | coeffTerm ha hb => exact fun _ => Jet.constant ha hb
  | coord i => exact fun _ => Jet.coord i
  | congr _ he ih => exact ih.congr he
  | add _ _ ih ij => exact fun k => (ih k).add (ij k)
  | sub _ _ ih ij => exact fun k => (ih k).sub (ij k)
  | mul _ _ ih ij => exact fun k => (ih k).mul (ij k)
  | inv _ hn ih => exact fun k => (ih k).inv hn
  | sin _ ih => exact fun k => (ih k).sin_cos.1
  | cos _ ih => exact fun k => (ih k).sin_cos.2
  | exp _ ih => exact fun k => (ih k).exp
  | substitute _ hn ih => exact ih.substitute hn
  | restrict _ i ih => exact ih.restrict i
  | remove_factor hg i _ ih => exact Prepared.remove_factor hg i ih

theorem analytic (h : Constructed c f) : AnalyticAt ℝ f (c,0) := h.prepared.analytic
theorem coeff (h : Constructed c f) : Coefficient c (fun θ => f (θ,0)) := h.prepared.coeff
theorem project {κ : Type} [Fintype κ] [DecidableEq κ] (h : Constructed c f) (e : ι → κ) :
    Constructed c (fun p : Domain d κ => f (p.1,fun i => p.2 (e i))) := by
  have hn (i : ι) : basis (e i) ≠ 0 := by
    intro h
    have := congrFun h (e i)
    simp [basis] at this
  apply (h.substitute hn).congr
  exact Eventually.of_forall fun p => by simp [Chart.substitute,mon_basis]

theorem zero : Constructed c (0 : FunctionOn d ι) := coeffTerm analyticAt_const .zero
theorem one : Constructed c (1 : FunctionOn d ι) := coeffTerm analyticAt_const .one

theorem pow (h : Constructed c f) (n : ℕ) : Constructed c (f^n) := by
  induction n with
  | zero => simpa using (one (c := c) (ι := ι))
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem mon (β : Index ι) : Constructed c (fun p : Domain d ι => Chart.mon p.2 β) := by
  classical
  have h (s : Finset ι) : Constructed c
      (∏ i ∈ s, (fun p : Domain d ι => p.2 i) ^ β i) := by
    induction s using Finset.induction with
    | empty => simpa using (one (c := c) (ι := ι))
    | insert i s hi ih => rw [Finset.prod_insert hi]; exact ((coord _).pow _).mul ih
  apply (h Finset.univ).congr
  exact Eventually.of_forall fun p => by simp [Chart.mon,Finset.prod_apply]

theorem sum {κ : Type} {F : κ → FunctionOn d ι} (s : Finset κ)
    (h : ∀ j ∈ s, Constructed c (F j)) : Constructed c (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (c := c) (ι := ι))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Constructed

variable {a : Series ι (Ang d)}

theorem Constructed.shift_basis (ha : Regular a c) (h : Constructed c (value a)) (i : ι) :
    Constructed c (value (seriesOps.shift (basis i) a)) := by
  apply Constructed.remove_factor (ha.shift _).analytic i
  have he := h.restrict i
  apply Constructed.congr (f := value a - (fun p => value a (p.1,Function.update p.2 i 0)))
    (h.sub he)
  filter_upwards [ha.toNormalAt.value_rest (basis i)] with p hp
  rw [value_coordinate,mon_basis] at hp
  rw [Pi.sub_apply,hp,sub_sub_cancel]
  rfl

theorem Constructed.shift (ha : Regular a c) (h : Constructed c (value a)) (β : Index ι) :
    Constructed c (value (seriesOps.shift β a)) := by
  induction β using WellFounded.induction (wellFounded_lt (α := Index ι)) with
  | h β ih =>
    by_cases hβ : β = 0
    · simpa [hβ,seriesOps] using h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hβ
    let γ := β - basis i
    have he : γ + basis i = β := tsub_add_cancel_of_le ((basis_le i β).mpr hi)
    have hlt : γ < β := by
      rw [← he]
      exact lt_add_of_pos_right _ (lt_of_le_of_ne (fun _ => Nat.zero_le _) fun h => by
        have := congrFun h i
        simp [basis] at this)
    have hh := Constructed.shift_basis (ha.shift γ) (ih γ hlt) i
    have heq : seriesOps.shift (basis i) (seriesOps.shift γ a) = seriesOps.shift β a := by
      ext n θ
      simp [seriesOps,← add_assoc,he]
    rwa [heq] at hh

theorem Constructed.rest (ha : Regular a c) (h : Constructed c (value a)) (β : Index ι) :
    Constructed c (value (seriesOps.rest β a)) := by
  have hh := Constructed.shift ha h β
  exact (h.sub ((Constructed.mon β).mul hh)).congr
    ((ha.toNormalAt.value_rest β).mono fun _ he => he.symm)

theorem Constructed.part (ha : Regular a c) (h : Constructed c (value a)) (l : List (Index ι))
    (β : Index ι) : Constructed c (value (seriesOps.part l a β)) := by
  induction l generalizing a with
  | nil => exact h
  | cons i l ih =>
    rw [Ops.part]
    split
    · exact Constructed.shift ha h _
    · exact ih (ha.rest i) (Constructed.rest ha h i)

theorem Constructed.factor (ha : Regular a c) (h : Constructed c (value a)) (β : Index ι) :
    Constructed c (bundle (Chart.factor a β)) := by
  let s := (minima a).erase β
  let F (γ : Index ι) : FunctionOn d (ι ⊕ ↥s) :=
    fun p => value (pieces a γ) (p.1,fun i => p.2 (.inl i))
  have hj (γ : Index ι) : Constructed c (F γ) :=
    (Constructed.part ha h _ γ).project Sum.inl
  have he : bundle (Chart.factor a β) = F β +
      ∑ γ : s, (fun p : Domain d (ι ⊕ ↥s) => p.2 (.inr γ)) * F γ := by
    ext p
    simp [bundle,Chart.factor,Chart.unit,F,s]
  rw [he]
  exact (hj β).add (Constructed.sum _ fun γ _ => (Constructed.coord _).mul (hj γ))

end Scalar.Tail.Asymptotic

namespace Scalar.Tail.Asymptotic
open Filter Chart
open scoped Topology

variable {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {c : Ang d} {f : FunctionOn d ι}

/-- At a generic angle, a chart with elementary jets admits an expansion
whose support is unchanged by evaluation at the angle. -/
theorem Constructed.generic (h : Constructed c f) (hc : Good c) :
    ∃ a : Series ι (Ang d), Regular a c ∧ Generic a c ∧ f =ᶠ[𝓝 (c,0)] value a := by
  classical
  obtain ⟨a,ha⟩ := regular_expansion_near h.analytic
  obtain ⟨r,hr,hw⟩ := Metric.mem_nhds_iff.mp ha
  have he := ha.self_of_nhds
  have hp := h.congr he.2
  have hz (n : Index ι) (hn : a n c = 0) :
      ∀ y ∈ Metric.ball c r, a n y = 0 := by
    have ha' : AnalyticOnNhd ℝ (a n) (Metric.ball c r) :=
      fun _ hy => (hw hy).1.coefficient_analytic n
    have hcoef : Coefficient c (a n) := by
      have hh := (Constructed.shift he.1 hp n).coeff
      simpa [seriesOps] using hh
    exact fun y hy => ha'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (Metric.isConnected_ball hr).isPreconnected (Metric.mem_ball_self hr)
      (hcoef.vanishes hc hn) hy
  let b : Series ι (Ang d) := fun n => if a n c = 0 then 0 else a n
  have hb : ∀ᶠ θ in 𝓝 c, ∀ n, a n θ = b n θ := by
    filter_upwards [Metric.ball_mem_nhds c hr] with y hy n
    unfold b
    split
    · exact hz n ‹_› _ hy
    · rfl
  refine ⟨b,he.1.congr hb,?_,he.2.trans ?_⟩
  · intro n hn
    unfold b at *
    split at hn
    · contradiction
    · rename_i hne
      simp [hne]
  · filter_upwards [(continuous_fst.tendsto (c,(0 : Variables ι))).eventually hb] with p hh
    exact tsum_congr fun n => congrArg (· * Chart.mon p.2 n) (hh n)

end Scalar.Tail.Asymptotic
