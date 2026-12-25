import Scalar.AnalyticVerifier

/-!
# Effective leading data for analytic outputs

The search neither assumes a regular presentation as input nor tests
the admissibility of the proposed presentations. The linear error
bound gives a finite independent check of every successful candidate.
-/

namespace Scalar

open Filter Numeric Set Nat Nat.Partrec.Code Expr.Compiler AnalyticReduction
open scoped Topology

namespace Series

variable {a c p : Expr} {k i t : ℕ} {m : Nat.Partrec.Code}

theorem validate_sound (sc : Schanuel) (hm : Presentation.GermMachine m)
    (ha : a.AnalyticInput)
    (h : validate m a.code k c.code i t (tag p,(raw p).code,box t p)) :
    JetData.Output (result k c.code t) a.field := by
  simp only [validate,residualCode_spec] at h
  obtain ⟨hk,hs,hv,he⟩ := h
  have hr := (enclosure_sound (residual a c (raw p) k) (n := t)
    (Box.pt_contains (1,0,i)) hv).1
  obtain ⟨b,hb,hb'⟩ := hm _ _ hr
  have hg := hb'.mp (Part.mem_unique hb (evaln_sound (Option.mem_def.mpr he)))
  rw [result,Expr.substituteCode_spec]
  exact small_output sc ha hr hg hs hk

theorem accepts_sound (sc : Schanuel) (hm : Presentation.GermMachine m)
    (ha : a.AnalyticInput) {z : ℕ} (h : accepts m a.code z) :
    JetData.Output (output z) a.field := by
  simp only [accepts,compile_decode] at h
  rw [← code_decode (unpack z).2.1] at h
  simp only [output]
  rw [← code_decode (unpack z).2.1]
  exact validate_sound sc hm ha h

theorem common_sample {u : Expr} (ha : a.AnalyticInput)
    (hc : c.Defined 0) (hu : ∀ᶠ y in 𝓝[≠] (0:ℝ), u.Defined y)
    (he : ∀ᶠ x in 𝓝[≠] (0:ℝ), a.eval x = x^k * (c.eval 0 + x*u.eval x)) :
    ∃ i : ℕ, (residual a c u k).Defined (val (1,0,i)) ∧
      ∀ᶠ x in 𝓝 (val (1,0,i)), (residual a c u k).eval x = 0 := by
  have ht : Tendsto (fun i : ℕ ↦ val (1,0,i)) atTop (𝓝 0) := window_converges.radius
  have hnear := (eventually_nhdsWithin_iff.mp (hu.and he)).eventually_nhds
  obtain ⟨i,hi⟩ := (ht.eventually hnear).exists
  have hn : val (1,0,i) ≠ 0 := by simp [val]; positivity
  obtain ⟨hd,_⟩ := hi.self_of_nhds hn
  refine ⟨i,⟨ha.1 _ hn,(monomial_spec _ _).1,freeze_defined hc _,trivial,hd⟩,?_⟩
  filter_upwards [hi,continuousAt_id.eventually_ne hn] with x hx hx'
  exact (residual_expr _ _ _ _ _).mpr (hx hx').2

theorem accepts_complete (hm : Presentation.GermMachine m)
    (ha : a.AnalyticInput) (hg : a.AdmissibleGerm) (hi : Isolated a.field) :
    ∃ z, accepts m a.code z := by
  obtain ⟨k,c,u,d,hk,hc,hn,hu,he⟩ := certificate_exists ha hg hi
  obtain ⟨p,rfl,hp⟩ := hu.recipe
  obtain ⟨i,hd,he'⟩ := common_sample ha hc hu.domain_limit.1 he
  obtain ⟨b,hb,hb'⟩ := hm _ _ hd
  obtain rfl := hb'.mpr he'
  obtain ⟨N,hN⟩ := evaln_complete.mp hb
  have hs := small_eventually hp (atZero_converges hc) hn
  obtain ⟨t,ht,hsmall,hv⟩ := ((eventually_ge_atTop N).and
    (hs.and (sample_converges hd).good)).exists
  refine ⟨pair k (pair c.code (pair p.code (pair i t))),?_⟩
  simp only [accepts,unpack,unpair_pair,normalize_code,compile_spec,validate,residualCode_spec]
  exact ⟨hk,hsmall,hv,Option.mem_def.mp (evaln_mono ht hN)⟩

end Series

/-- A partial recursive procedure on the original expression codes for
functions admitting some representation with only removable arguments
to the transcendental gates. -/
theorem Schanuel.admissible_leading (sc : Schanuel) :
    LeadingRoutine (fun a ↦ a.AnalyticInput ∧ a.AdmissibleGerm) := by
  obtain ⟨m,hm⟩ := sc.germ
  obtain ⟨s,hs,hfind⟩ := find_witness (Series.accepts_pr m)
  refine ⟨_,hs.map (Series.output_pr.comp Primrec.snd).to₂.to_comp,fun a ha hi ↦ ?_⟩
  obtain ⟨z,hz,hv⟩ := hfind _ (Series.accepts_complete hm ha.1 ha.2 hi)
  exact ⟨Series.output z,(Part.mem_map_iff _).mpr ⟨z,hz,rfl⟩,Series.accepts_sound sc hm ha.1 hv⟩

theorem Schanuel.analytic_leading (sc : Schanuel) (h : AnalyticDescent) :
    LeadingRoutine Expr.AnalyticInput := by
  obtain ⟨r,hr,he⟩ := sc.admissible_leading
  exact ⟨r,hr,fun a ha ↦ he a ⟨ha,h a ha⟩⟩

theorem Schanuel.analytic_local (sc : Schanuel) (h : AnalyticDescent) :
    Solves Expr.AnalyticInput (fun a ↦ LS a.field) ∧
    Solves Expr.AnalyticInput (fun a ↦ LAS a.field) :=
  (sc.analytic_leading h).stability (fun _ ha ↦ ha) sc.analytic_isolation

theorem Schanuel.analytic_radius (sc : Schanuel) (h : AnalyticDescent) :
    RationalProcedure (fun a ↦ a.AnalyticInput ∧ Isolated a.field) (fun a r ↦
      0 < r ∧ (∀ x : ℝ, x ≠ 0 → |x| ≤ r → a.field x ≠ 0) ∧
      (LAS a.field → Icc (-r) r ⊆ Basin a.field)) :=
  (sc.analytic_leading h).radius_procedure (fun _ ha ↦ ha)

end Scalar
