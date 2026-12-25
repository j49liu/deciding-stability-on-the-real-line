import Scalar.AnalyticRadius
import Scalar.AnalyticOrder

/-!
# Effective estimates for an analytic unit

Shrink a rational interval around zero while increasing the precision
of interval evaluation. As soon as the interval enclosing the function
on this whole interval separates from zero by a factor of 32, the
variation relative to its value at zero is less than one eighth.
-/

namespace Scalar.Numeric

open Filter Set
open scoped Topology

def window (n : ℕ) : Box := (natQ 0,(1,0,n),true)
def radius (n : ℕ) : ℚ := 1 / (n + 1 : ℚ)
def probe (x n : ℕ) := enclose x (window n) n

def sharp (x n : ℕ) : Prop :=
  let b := probe x n
  b.Valid ∧ ltQ (mulQ (natQ 32) b.2.1) (absQ b.1)

def negative (x n : ℕ) : Bool := decide (ltQ (probe x n).1 (natQ 0))

theorem window_pr : Primrec window :=
  (Primrec.const _).pair (((Primrec.const _).pair ((Primrec.const _).pair .id)).pair (.const _))

theorem probe_pr : Primrec₂ probe :=
  ((enclose_pr.comp (Primrec.fst.pair ((window_pr.comp .snd).pair .snd))).of_eq
    (fun _ ↦ rfl)).to₂

theorem sharp_pr : PrimrecRel sharp := by
  have h : Primrec (fun p : ℕ × ℕ ↦ probe p.1 p.2) := probe_pr
  exact (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp h)) (.const true)).and
    (ltQ_pr.comp (mulQ_pr.comp (.const (natQ 32)) (Primrec.fst.comp (Primrec.snd.comp h)))
      (absQ_pr.comp (Primrec.fst.comp h)))

theorem negative_pr : Primrec₂ negative :=
  (ltQ_pr.comp (Primrec.fst.comp (probe_pr.comp .fst .snd)) (.const (natQ 0))).decide.to₂

@[simp] theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem window_contains {x : ℝ} {n : ℕ} (h : |x| ≤ (radius n : ℝ)) :
    (window n).Contains x := by simpa [window, Box.Contains, val,natQ,radius] using h

theorem window_converges : Box.Converges window atTop 0 := by
  refine ⟨?_,?_,.of_forall fun _ ↦ rfl⟩
  · simp only [window,nat_val,Nat.cast_zero]
    exact tendsto_const_nhds
  · simpa [window,val] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

theorem sharp_eventually {a : Expr} (ha : a.Defined 0) (hne : a.eval 0 ≠ 0) :
    ∀ᶠ n in atTop, sharp a.code n := by
  have hc := enclosure_converges window_converges tendsto_id ha
  have hl := hc.radius.const_mul 32
  rw [mul_zero] at hl
  filter_upwards [hc.good,hl.eventually_lt hc.center.abs (abs_pos.mpr hne)] with n hv hn
  refine ⟨hv,(ltQ_iff _ _).mpr ?_⟩
  simp only [mul_val,nat_val,Nat.cast_ofNat,abs_val]
  exact hn

def admissibleJet (p : ℕ × ℕ) (n : ℕ) : Prop :=
  (probe p.1 n).Valid ∧ sharp (Expr.Compiler.jetCode p.1 p.2) n

theorem admissibleJet_pr : PrimrecRel admissibleJet :=
  (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp
    (probe_pr.comp (Primrec.fst.comp .fst) .snd))) (.const true)).and
  (sharp_pr.comp (Expr.Compiler.jetCode_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)) .snd)

theorem valid_eventually {a : Expr} (ha : a.Defined 0) :
    ∀ᶠ n in atTop, (probe a.code n).Valid :=
  (enclosure_converges window_converges tendsto_id ha).good

theorem valid_on {a : Expr} {n : ℕ} (h : (probe a.code n).Valid) {x : ℝ}
    (hx : |x| ≤ (radius n : ℝ)) : a.Defined x :=
  (enclosure_sound a (n := n) (window_contains hx) h).1

theorem sharp_spec {a : Expr} {n : ℕ} (hs : sharp a.code n) :
    (negative a.code n = true ↔ a.eval 0 < 0) ∧
      ∀ x : ℝ, |x| ≤ (radius n : ℝ) → |a.eval x - a.eval 0| < |a.eval 0| / 8 := by
  let b := probe a.code n
  have hb : ∀ x : ℝ, |x| ≤ (radius n : ℝ) → |a.eval x - val b.1| ≤ val b.2.1 :=
    fun _ h ↦ (enclosure_sound a (n := n) (window_contains h) hs.1).2
  have h0 := hb 0 (by simpa using (radius_pos n).le)
  have hm : 32 * val b.2.1 < |val b.1| := by simpa [b,ltQ_iff] using hs.2
  have hp := (abs_nonneg _).trans h0
  constructor
  · simp only [negative,decide_eq_true_eq,ltQ_iff,nat_val,Nat.cast_zero]
    change val b.1 < 0 ↔ _
    have hh := abs_le.mp h0
    rcases le_total (val b.1) 0 with h|h
    · rw [abs_of_nonpos h] at hm
      exact iff_of_true (by linarith) (by linarith)
    · rw [abs_of_nonneg h] at hm
      exact iff_of_false (by linarith) (by linarith)
  · intro x hx
    have hh : |val b.1| ≤ |a.eval 0| + val b.2.1 := by
      have ht := abs_sub_le (val b.1) (a.eval 0) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at ht
      linarith
    linarith [abs_sub_le (a.eval x) (val b.1) (a.eval 0), abs_sub_comm (val b.1) (a.eval 0),
      hb x hx]

end Scalar.Numeric

namespace Scalar

open Nat Set Filter Numeric
open scoped Topology

/-- An estimate also valid for units of order zero. The stronger margin
allows division of two such estimates. -/
structure JetBound (f : ℝ → ℝ) (k : ℕ) (c : ℝ) (n : ℕ) : Prop where
  order : analyticOrderAt f 0 = k
  coeff_ne : c ≠ 0
  limit : Tendsto (fun x ↦ f x / x ^ k) (𝓝[≠] 0) (𝓝 c)
  estimate : ∀ x : ℝ, x ≠ 0 → |x| ≤ (radius n : ℝ) → |f x / x ^ k - c| < |c| / 8

theorem JetBound.leading {f : ℝ → ℝ} {k n : ℕ} {c : ℝ} (h : JetBound f k c n)
    (ha : AnalyticAt ℝ f 0) (h0 : f 0 = 0) : LeadingBound f k c (radius n) := by
  refine ⟨Nat.pos_of_ne_zero ?_,h.coeff_ne,radius_pos _,fun x hx hr ↦ ?_⟩
  · rintro rfl
    exact ha.analyticOrderAt_ne_zero.mpr h0 (by simpa using h.order)
  · linarith [h.estimate x hx hr,abs_pos.mpr h.coeff_ne]

theorem abs_on_segment {x y : ℝ} (h : y ∈ uIcc 0 x) : |y| ≤ |x| := by
  rw [abs_le]
  rcases le_total x 0 with hx|hx
  · rw [uIcc_of_ge hx] at h
    rw [abs_of_nonpos hx,neg_neg]
    exact ⟨h.1,h.2.trans (neg_nonneg.mpr hx)⟩
  · rw [uIcc_of_le hx] at h
    rw [abs_of_nonneg hx]
    exact ⟨(neg_nonpos.mpr hx).trans h.1,h.2⟩

private theorem taylor_ratio {f : ℝ → ℝ} {k : ℕ} {x : ℝ}
    (ha : AnalyticOnNhd ℝ f (uIcc 0 x))
    (hk : analyticOrderAt f 0 = k) (hx : x ≠ 0) :
    ∃ y, |y| ≤ |x| ∧ f x / x ^ k = iteratedDeriv k f y / k ! := by
  by_cases hz : f 0 = 0
  · exact taylor_quotient ha hz hk hx
  have hk' := (ha 0 left_mem_uIcc).analyticOrderAt_eq_zero.mpr hz
  rw [hk'] at hk
  have : k = 0 := by simpa using hk.symm
  subst k
  exact ⟨x,le_rfl,by simp⟩

theorem jet_limit {f : ℝ → ℝ} {k : ℕ} (ha : AnalyticAt ℝ f 0)
    (hk : analyticOrderAt f 0 = k) :
    Tendsto (fun x ↦ f x / x ^ k) (𝓝[≠] 0) (𝓝 (iteratedDeriv k f 0 / k !)) := by
  have hh : AnalyticAt ℝ (iteratedDeriv k f) 0 := by
    clear hk
    induction k with
    | zero => simpa using ha
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
  have hc : ContinuousAt (fun y ↦ iteratedDeriv k f y / k !) 0 := hh.continuousAt.div_const _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc ε hε
  obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℝ) (lt_min hδ hρ))] with x hx hx'
  have hx' : |x| < min δ ρ := by simpa [Metric.mem_ball,Real.dist_eq] using hx'
  have hs : AnalyticOnNhd ℝ f (uIcc 0 x) := by
    intro y hy
    apply hr
    simpa [Real.dist_eq] using (abs_on_segment hy).trans_lt (lt_min_iff.mp hx').2
  obtain ⟨y,hy,he⟩ := taylor_ratio hs hk (x := x) hx
  rw [he]
  apply hd
  simpa [Real.dist_eq] using hy.trans_lt (lt_min_iff.mp hx').1

theorem Expr.Defined.sharp_bound {a : Expr} {k n : ℕ} (ha : a.Defined 0)
    (hk : analyticOrderAt a.eval 0 = k) (hv : (probe a.code n).Valid)
    (hs : sharp ((Expr.diff^[k]) a).code n) :
    JetBound a.eval k ((a.coefficient k).eval 0) n ∧
      (negative ((Expr.diff^[k]) a).code n = true ↔ (a.coefficient k).eval 0 < 0) := by
  have hx := Expr.analyticAt_eval ha
  obtain ⟨hneg,hb⟩ := sharp_spec hs
  have hp : 0 < (k ! : ℝ) := by positivity
  rw [ha.jet_eval] at hb hneg
  rw [ha.coefficient_eval]
  have hd := (order_derivatives hx hk k le_rfl).not.mpr (lt_irrefl k)
  refine ⟨⟨hk,div_ne_zero hd hp.ne',jet_limit hx hk,fun x hn hr ↦ ?_⟩,
    hneg.trans (by rw [div_lt_iff₀ hp,zero_mul])⟩
  have hh : AnalyticOnNhd ℝ a.eval (uIcc 0 x) :=
    fun y hy ↦ Expr.analyticAt_eval (valid_on hv ((abs_on_segment hy).trans hr))
  obtain ⟨y,hy,he⟩ := taylor_ratio hh hk hn
  rw [he,← sub_div,abs_div,abs_div,abs_of_pos hp,div_right_comm _ _ (8:ℝ)]
  have hvy := hy.trans hr
  have hby := hb y hvy
  rw [(valid_on hv hvy).jet_eval] at hby
  exact div_lt_div_of_pos_right hby hp

end Scalar
