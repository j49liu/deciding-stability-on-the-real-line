import Mathlib

/-!
# Removable division by a coordinate

Let P remove the component of a vector in a fixed direction v, so
x − P x = ℓ(x) v. In each multilinear term telescope the difference
between the values at x and P x. Each summand contains ℓ(x) as a
factor. Removing it gives a convergent power series for the quotient.
-/

noncomputable section
namespace Scalar.Tail.Chart.Division

open Filter
open scoped Topology NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private def mixed (P : E →L[ℝ] E) (i : Fin (n+1)) (j : Fin n) : E →L[ℝ] E :=
  if i.succAbove j < i then ContinuousLinearMap.id ℝ E else P

private def piece (P : E →L[ℝ] E) (v : E) (m : E [×(n+1)]→L[ℝ] ℝ)
    (i : Fin (n+1)) : E [×n]→L[ℝ] ℝ :=
  (m.curryMid i v).compContinuousLinearMap (mixed P i)

private def quotient (P : E →L[ℝ] E) (v : E) (p : FormalMultilinearSeries ℝ E ℝ) :
    FormalMultilinearSeries ℝ E ℝ := fun n => ∑ i, piece P v (p (n+1)) i

private theorem piece_bound (P : E →L[ℝ] E) (v : E) (m : E [×(n+1)]→L[ℝ] ℝ)
    (i : Fin (n+1)) : ‖piece P v m i‖ ≤ ‖m‖ * ‖v‖ * (1 + ‖P‖)^n := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · simpa only [ContinuousMultilinearMap.norm_curryMid] using (m.curryMid i).le_opNorm v
  · rw [show (1+‖P‖)^n = ∏ _ : Fin n, (1+‖P‖) by simp]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    unfold mixed
    split
    · exact ContinuousLinearMap.norm_id_le.trans (le_add_of_nonneg_right (norm_nonneg _))
    · exact le_add_of_nonneg_left zero_le_one

private theorem quotient_bound (P : E →L[ℝ] E) (v : E) (p : FormalMultilinearSeries ℝ E ℝ)
    (n : ℕ) : ‖quotient P v p n‖ ≤ 2^n * (‖p (n+1)‖ * ‖v‖ * (1+‖P‖)^n) := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => piece_bound P v (p (n+1)) i)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.lt_two_pow_self (n := n)

private theorem quotient_radius (P : E →L[ℝ] E) (v : E) (p : FormalMultilinearSeries ℝ E ℝ)
    (h : 0 < p.radius) : 0 < (quotient P v p).radius := by
  obtain ⟨r,hr,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hlt
  let s : ℝ≥0 := ⟨(r : ℝ)/(2*(1+‖P‖)),by positivity⟩
  have hs : 0 < (s : ℝ) := div_pos hr' (by positivity)
  have hp : 0 < (s : ENNReal) := by exact_mod_cast hs
  refine hp.trans_le ((quotient P v p).le_radius_of_bound (C * ‖v‖ / r) ?_)
  intro n
  apply (mul_le_mul_of_nonneg_right (quotient_bound P v p n) (pow_nonneg hs.le n)).trans
  rw [le_div_iff₀ hr']
  apply le_trans _ (mul_le_mul_of_nonneg_right (hC (n+1)) (norm_nonneg v))
  change 2^n * _ * ((r:ℝ)/(2*(1+‖P‖)))^n * _ ≤ _
  rw [div_pow,mul_pow,pow_succ]
  have hne : 1 + ‖P‖ ≠ 0 := by positivity
  field_simp
  exact le_of_eq (by ring)

private theorem quotient_apply (P : E →L[ℝ] E) (v : E) (p : FormalMultilinearSeries ℝ E ℝ)
    (x : E) (a : ℝ) (he : x - P x = a • v) (n : ℕ) :
    p (n+1) (fun _ => x) - p (n+1) (fun _ => P x) =
      a * quotient P v p n (fun _ => x) := by
  have ht := (p (n+1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ => x) (fun _ => P x) Finset.univ
  rw [Finset.piecewise_univ] at ht
  rw [quotient,sum_apply,Finset.mul_sum]
  refine ht.trans (Finset.sum_congr rfl ?_)
  intro i _
  let y : Fin n → E := fun j => mixed P i j x
  have hsmul :
      a * piece P v (p (n+1)) i (fun _ => x) = (p (n+1)).curryMid i (a • v) y := by
    rw [map_smul,smul_apply]
    rfl
  rw [hsmul,ContinuousMultilinearMap.curryMid_apply]
  change p (n+1) _ = p (n+1) _
  congr 1
  ext j
  rcases i.eq_self_or_eq_succAbove j with rfl|⟨j,rfl⟩
  · simp [he]
  · rw [Fin.insertNth_apply_succAbove]
    simp [y,mixed,(i.succAbove_ne j).symm]
    split <;> rfl

/-- An analytic representative of the quotient, including its removable values. -/
theorem factor {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (P : E →L[ℝ] E)
    (v : E) (ℓ : E →L[ℝ] ℝ) (he : ∀ y, y - P y = ℓ y • v)
    (hx : P x = x) (hℓ : ℓ x = 0) :
    ∃ g : E → ℝ, AnalyticAt ℝ g x ∧ ∀ᶠ y in 𝓝 x, f y - f (P y) = ℓ y * g y := by
  obtain ⟨p,hp⟩ := hf
  let q := quotient P v p
  have hq := (q.hasFPowerSeriesOnBall (quotient_radius P v p hp.radius_pos)).hasFPowerSeriesAt
  refine ⟨fun y => q.sum (y-x),hq.analyticAt.comp_of_eq (analyticAt_id.sub analyticAt_const)
    (sub_self x),?_⟩
  have hd : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 x)).sub_const x
  have hd' : Tendsto (fun y => P (y-x)) (𝓝 x) (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using (P.continuous.tendsto 0).comp hd
  filter_upwards [hd.eventually hp.eventually_hasSum, hd'.eventually hp.eventually_hasSum,
    hd.eventually hq.eventually_hasSum] with y ha hb hc
  have hs := (hasSum_nat_add_iff' 1).mpr (ha.sub hb)
  have hzero : p 0 (fun _ => y-x) = p 0 (fun _ => P (y-x)) :=
    congrArg (p 0) (Subsingleton.elim _ _)
  simp only [Finset.sum_range_one,hzero,sub_self,sub_zero] at hs
  have hg := hs.unique (show HasSum _ _ from by
    convert hc.mul_left (ℓ (y-x)) using 1
    ext n
    exact quotient_apply P v p _ _ (he (y-x)) n)
  simpa only [zero_add,map_sub,hx,hℓ,sub_zero,add_sub_cancel] using hg

end Scalar.Tail.Chart.Division
