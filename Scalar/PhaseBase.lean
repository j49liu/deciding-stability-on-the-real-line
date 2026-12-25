import Scalar.PhaseTransport

/-!
# The empty system

A bounded derivative in logarithmic time gives at most logarithmic
growth. At a good center, an unbounded tame term would grow at least
as fast as a positive power of time.
-/

noncomputable section
namespace Scalar.Tail.Insertion

open Asymptotic Filter Topology Real Set

private def basePoint (x : ℝ) : Point 0 := (x,([] : List ℝ).get)

private theorem base_tends : Tendsto basePoint atTop (tube ([] : List ℝ).get) :=
  tendsto_id.prodMk tendsto_const_nhds

private theorem base_deriv {a : MExpr} (x : ℝ) (ha : a.Defined (env (basePoint x))) :
    HasDerivAt (fun t => value a (basePoint t)) (value (rate [] a) (basePoint x)) x := by
  have hd := path_along (v := velocity []) (w := []) (p := basePoint x) rfl ha
  let F (t : ℝ) := a.eval (env (basePoint x + t • field (w := []) (velocity []) (basePoint x)))
  have hF : HasDerivAt F (value (rate [] a) (basePoint x)) 0 := hd
  have hf : HasDerivAt F (value (rate [] a) (basePoint x)) ((fun t => t-x) x) := by simpa using hF
  have hc := hf.comp x (h := fun t => t - x) ((hasDerivAt_id' x).sub_const x)
  rw [mul_one] at hc
  apply hc.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  have he : basePoint t =
      basePoint x + (t-x) • field (w := []) (velocity []) (basePoint x) := by
    apply Prod.ext
    · change t = x + (t-x)*1
      ring
    · exact Subsingleton.elim _ _
  exact congrArg (value a) he

private theorem linear_bound {F v : ℝ → ℝ} {B : ℝ}
    (h : ∀ᶠ x in atTop, HasDerivAt F (v x) x ∧ |v x| ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ x in atTop, |F x| ≤ D * x := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  have hB : 0 ≤ B := (abs_nonneg _).trans (hA A le_rfl).1.2
  have ha : 1 ≤ A := (hA A le_rfl).2
  refine ⟨B+|F A|+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A] with x hx
  have hd := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := v) (s := Ici A) (C := B)
    (fun t ht => (hA t ht).1.1.hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact (hA t ht).1.2)
    (convex_Ici A) (x := A) (y := x) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx)] at hd
  have hh : |F x| ≤ |F x - F A| + |F A| := by
    simpa using abs_add_le (F x - F A) (F A)
  nlinarith [abs_nonneg (F A)]

private theorem no_power {F : ℝ → ℝ} {C η D : ℝ} (hC : 0 < C) (hη : 0 < η) (hD : 0 < D)
    (hf : ∀ᶠ x in atTop, |F x| ≤ D*x)
    (h : ∀ᶠ x in atTop, C * (exp x)^η ≤ |F x|) : False := by
  have hlo := (isLittleO_log_rpow_atTop hη).def (show 0 < C/(2*D) by positivity)
  obtain ⟨x,hx,hg,hl⟩ := (hf.and (h.and (Real.tendsto_exp_atTop.eventually hlo))).exists
  simp only [Real.norm_eq_abs,Real.log_exp,abs_of_pos (Real.rpow_pos_of_pos (exp_pos _) _)] at hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hl
  nlinarith [le_abs_self x,mul_pos hC (Real.rpow_pos_of_pos (exp_pos x) η)]

theorem base_bounded {a : MExpr} (ha : Nice [] a)
    (hb : Bounded ([] : List ℝ).get (fun p => p.1 * value (rate [] a) p))
    (hg : Good ([] : List ℝ).get) : Bounded ([] : List ℝ).get (value a) := by
  obtain ⟨B,hB⟩ := hb
  let F (x : ℝ) := value a (basePoint (exp x))
  let v (x : ℝ) := value (rate [] a) (basePoint (exp x)) * exp x
  have ht := base_tends.comp Real.tendsto_exp_atTop
  have h : ∀ᶠ x in atTop, HasDerivAt F (v x) x ∧ |v x| ≤ B := by
    filter_upwards [ht.eventually ha.2,ht.eventually hB] with x hx hy
    refine ⟨(base_deriv (exp x) hx).comp x (Real.hasDerivAt_exp x),?_⟩
    unfold v
    rw [mul_comm]
    exact hy
  obtain ⟨D,hD,hf⟩ := linear_bound h
  obtain ⟨n,hn⟩ := ha.1.val
  rcases Asymptotic.trichotomy hg hn with ⟨f,_,_,hl⟩|⟨C,η,hC,hη,hg⟩|⟨C,η,hC,hη,hg⟩
  · exact Bounded.of_tendsto hl.self_of_nhds
  · exact (no_power hC hη hD hf ((ht.eventually hg).mono fun x hx =>
      hx.trans (le_abs_self (F x)))).elim
  · exact (no_power hC hη hD hf ((ht.eventually hg).mono fun x hx =>
      hx.trans (neg_le_abs (F x)))).elim

end Scalar.Tail.Insertion
