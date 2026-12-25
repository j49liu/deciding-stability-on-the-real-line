import Scalar.AnalyticRegular

/-!
# Removable singularities of quotients

Leading coefficients and order data for two regular expressions suffice
for their quotient, even when the denominator vanishes at zero. The
interval estimate uses the smaller of the certified radii.
-/

namespace Scalar

open Numeric Set Filter Nat
open scoped Topology

private theorem unit_error {a b c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h₁ : |a - c| < |c| / 8) (h₂ : |b - d| < |d| / 8) :
    b ≠ 0 ∧ |a / b - c / d| < |c / d| / 2 := by
  have hp := abs_pos.mpr hc
  have hq := abs_pos.mpr hd
  have hl : 7 * |d| / 8 < |b| := by
    have ht := abs_sub_le d b 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    linarith
  have hb : b ≠ 0 := abs_pos.mp (by linarith)
  refine ⟨hb,?_⟩
  rw [div_sub_div _ _ hb hd,abs_div,abs_mul,abs_div,
    div_lt_iff₀ (by positivity : 0 < |b| * |d|)]
  calc
    |a*d-b*c| = |(a-c)*d - (b-d)*c| := by ring_nf
    _ ≤ |(a-c)*d| + |(b-d)*c| := abs_sub _ _
    _ < |c| / 8 * |d| + |d| / 8 * |c| := by
      rw [abs_mul,abs_mul]
      exact add_lt_add (mul_lt_mul_of_pos_right h₁ hq) (mul_lt_mul_of_pos_right h₂ hp)
    _ < |c| / |d| / 2 * (|b| * |d|) := by
      field_simp
      linarith

theorem radius_le {m n : ℕ} (h : m ≤ n) : (radius n : ℝ) ≤ radius m := by
  simp only [radius,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h)

private theorem scaled_div {f g h : ℝ → ℝ} {k i j : ℕ}
    (ho : i = k + j) {x : ℝ} (hx : x ≠ 0) (he : g x = f x * h x)
    (hn : h x / x ^ j ≠ 0) :
    f x / x ^ k = (g x / x ^ i) / (h x / x ^ j) := by
  have hy : h x ≠ 0 := by intro hh; simp [hh] at hn
  rw [he,ho,pow_add]
  field_simp

/-- Equality is needed on the smaller interval only. In particular the
individual factors may have unrelated domains farther away. -/
theorem jet_division {f g h : ℝ → ℝ} {i j m n : ℕ} {c d : ℝ}
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hnf : analyticOrderAt f 0 ≠ ⊤)
    (hh : AnalyticAt ℝ h 0) (hg' : g =ᶠ[𝓝 0] f * h)
    (hg : JetBound g i c m) (hb : JetBound h j d n)
    (he : ∀ x : ℝ, x ≠ 0 → |x| ≤ (radius (max m n) : ℝ) → g x = f x * h x) :
    analyticOrderAt f 0 = ↑(i-j) ∧
    Tendsto (fun x ↦ f x / x ^ (i-j)) (𝓝[≠] 0) (𝓝 (c/d)) ∧
    LeadingBound f (i-j) (c/d) (radius (max m n)) := by
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp hnf
  have ho : i = k + j := by
    have hgo := hg.order
    rw [analyticOrderAt_congr hg',analyticOrderAt_mul hf hh,hb.order,← hk] at hgo
    exact_mod_cast hgo.symm
  rw [show i - j = k by omega]
  have hn := hb.coeff_ne
  have hc := hg.coeff_ne
  refine ⟨hk.symm,?_,Nat.pos_of_ne_zero ?_,div_ne_zero hc hn,radius_pos _,?_⟩
  · apply (hg.limit.div hb.limit hn).congr'
    have hp : (0 : ℝ) < radius (max m n) := by exact_mod_cast radius_pos _
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) hp),hb.limit.eventually_ne hn] with x hx hr hne
    have hr' : |x| < (radius (max m n) : ℝ) := by simpa [Metric.mem_ball,Real.dist_eq] using hr
    exact (scaled_div ho (x := x) hx (he x hx hr'.le) hne).symm
  · rintro rfl
    exact hf.analyticOrderAt_ne_zero.mpr hz (by simpa using hk.symm)
  · intro x hx hr
    obtain ⟨hne,he'⟩ := unit_error hc hn
      (hg.estimate x hx (hr.trans (radius_le (le_max_left _ _))))
      (hb.estimate x hx (hr.trans (radius_le (le_max_right _ _))))
    rwa [scaled_div ho hx (he x hx hr) hne]


namespace JetData
open Expr.Compiler

def quotient (q r : JetData) : JetData :=
  (q.1-r.1, bin 5 q.2.1 r.2.1, max q.2.2.1 r.2.2.1, decide (q.2.2.2 ≠ r.2.2.2))

theorem quotient_pr : Primrec₂ quotient := by
  open Primrec in
    have hl : Primrec (fun p : JetData × JetData ↦ p.1.2.2) := snd.comp (snd.comp .fst)
    have hr : Primrec (fun p : JetData × JetData ↦ p.2.2.2) := snd.comp (snd.comp .snd)
    exact ((nat_sub.comp (fst.comp .fst) (fst.comp .snd)).pair
      (((bin_pr 5).comp (fst.comp (snd.comp .fst)) (fst.comp (snd.comp .snd))).pair
        ((nat_max.comp (fst.comp hl) (fst.comp hr)).pair
        (Primrec.eq.comp (snd.comp hl) (snd.comp hr)).not.decide))).to₂

private theorem sign_div {b c : Bool} {x y : ℝ} (h : b = true ↔ x < 0)
    (h' : c = true ↔ y < 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    decide (b ≠ c) = true ↔ x / y < 0 := by
  rw [decide_eq_true_eq,div_neg_iff]
  cases b <;> cases c <;> simp_all <;> grind

theorem Exact.quotient_output {f g h : ℝ → ℝ} {q r : JetData}
    (hq : Exact q g) (hr : Exact r h)
    (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hn : analyticOrderAt f 0 ≠ ⊤)
    (hh : AnalyticAt ℝ h 0) (hg : g =ᶠ[𝓝 0] f * h)
    (he : ∀ x : ℝ, x ≠ 0 → |x| ≤ (radius (max q.2.2.1 r.2.2.1) : ℝ) → g x = f x * h x) :
    Output (quotient q r) f := by
  obtain ⟨c,hc,hcd,hcc,hcs,hcb⟩ := hq
  obtain ⟨d,hd,hdd,hdc,hds,hdb⟩ := hr
  refine ⟨.div c d,?_,fun x ↦ ⟨hcd x,hdd x,?_⟩,hcc.div hdc,?_,?_⟩
  · simp only [Expr.code,quotient,bin,hc,hd]
  · rw [hdc.constant]
    exact hdb.coeff_ne
  · exact sign_div hcs hds hcb.coeff_ne hdb.coeff_ne
  · exact jet_division hf hz hn hh hg hcb hdb he

end JetData

end Scalar
