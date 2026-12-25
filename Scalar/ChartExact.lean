import Scalar.ChartLimits
import Scalar.FastLog

/-!
# Exact asymptotic charts

Every exponent comes from the rational span of the allowed exponential
arguments of smaller height. The leading chart is a finite construction
whose constant term stays separated from zero on a neighborhood.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter
open scoped Topology

variable {d : ℕ} {c : Ang d} {S : Set (Term d)} {A : Term d} {h : ℕ}
  {L : Submodule ℚ (Term d)}

theorem available_lower (ha : A ∈ available c S h) :
    ∃ j, (A = 0 ∨ j < h) ∧ TameWithin c S j A := by
  cases h with
  | zero =>
    have hz : available c S 0 = ⊥ := by simp [available]
    have he : A = 0 := by simpa [hz] using ha
    exact ⟨0,Or.inl he,he ▸ TameWithin.zero⟩
  | succ h => exact ⟨h,Or.inr (Nat.lt_succ_self _),available_tame ha⟩

theorem Weight.as_scale {hs : Separated c L} (v : Weight hs) :
    ∃ (q : ℚ) (H : Term d), H ∈ L ∧ model hs v =ᶠ[tube c] scale q H ∧
      (H = 0 ∨ Grows c H ∨ Grows c (-H)) ∧
      (0 < v → (H = 0 ∧ q < 0) ∨ Grows c (-H)) := by
  obtain ⟨a,E⟩ := v
  have hmem := L.neg_mem E.property
  refine ⟨-a,-E.val,hmem,?_,or_iff_not_imp_left.mpr (hs _ hmem),?_⟩
  · filter_upwards [positive_time c] with p hp
    change Real.exp (-((a:ℝ) * Real.log p.1 + E.val p)) = _
    simp [scale,Real.rpow_def_of_pos hp,← Real.exp_add]
    ring_nf
  · intro hv
    change 0 < index hs a E at hv
    simp only [neg_neg,neg_eq_zero,neg_lt_zero]
    by_cases hz : E.val = 0
    · left
      refine ⟨hz,?_⟩
      obtain ⟨p,hp,hp'⟩ := ((dominates_iff.mpr hv).pos.and
        ((show Tendsto Prod.fst (tube c) atTop from tendsto_fst).eventually
          (eventually_gt_atTop 1))).exists
      change 0 < (a:ℝ) * Real.log p.1 + E.val p at hp
      rw [hz,Pi.zero_apply,add_zero] at hp
      exact_mod_cast pos_of_mul_pos_left hp (Real.log_pos hp').le
    · right
      rcases hs _ E.property hz with h|h
      · exact h
      · have hn : 0 < -index hs a E :=
          dominates_iff.mp (Dominates.of_grows (hs := hs) (a := -a) (E := -E) h)
        exact (hv.not_ge (neg_pos.mp hn).le).elim

theorem TameWithin.exact_chart (ha : TameWithin c S h A) (hc : Good c) :
    (∀ᶠ p in tube c, A p = 0) ∨
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (q : ℚ) (H : Term d) (r : ι → ℚ) (E : ι → Term d) (f : FunctionOn d ι),
      H ∈ available c S h ∧ (H=0 ∨ Grows c H ∨ Grows c (-H)) ∧
      (∀ i, E i ∈ available c S h) ∧
      (∀ i, (E i = 0 ∧ r i < 0) ∨ Grows c (-E i)) ∧
      Prepared c f ∧ Constructed c f ∧ f (c,0) ≠ 0 ∧
      (∀ᶠ p in tube c, A p = scale q H p * f (p.2,fun i => scale (r i) (E i) p)) := by
  obtain ⟨L,_,hl,hs,hr⟩ := ha.represented hc
  have hm := Weight.scales hs
  rcases hr.normalize hc hm with hz|⟨b,C,⟨ι,_,_,v,f,hv,hf,hC⟩,⟨a,han,ht⟩,he⟩
  · exact Or.inl hz
  obtain ⟨q,H,hH,hb,hh,_⟩ := Weight.as_scale b
  choose r E hE hV _ ht' using fun i => Weight.as_scale (v i)
  have hz : f (c,0) = a := tendsto_nhds_unique
    (hf.analytic.continuousAt.tendsto.comp (hm.joint hv).self_of_nhds) (ht.congr' hC)
  refine Or.inr ⟨ι,_,_,q,H,r,E,f,hl hH,hh,fun i => hl (hE i),fun i => ht' i (hv i),
    hf.prepared,hf,hz ▸ han,?_⟩
  have hx : ∀ᶠ p in tube c, ∀ i, Weight.model hs (v i) p = scale (r i) (E i) p :=
    eventually_all.mpr hV
  filter_upwards [he,hC,hb,hx] with p hp hp' hp'' hx'
  rw [hp,Pi.mul_apply,hp',hp'']
  exact congrArg (fun z => scale q H p * f (p.2,z)) (funext hx')

theorem Constructed.unit_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {f : FunctionOn d ι}
    (hf : Constructed c f) (hn : f (c,0) ≠ 0) :
    ∀ᶠ y in 𝓝 (c,0), AnalyticAt ℝ f y ∧ 0 < f y * f (c,0) ∧ |f (c,0)| / 2 < |f y| := by
  have h := hf.analytic.continuousAt.tendsto
  exact hf.analytic.eventually_analyticAt.and
    (((h.mul_const _).eventually (lt_mem_nhds (mul_self_pos.mpr hn))).and
      (h.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hn)))))

end Scalar.Tail.Asymptotic
