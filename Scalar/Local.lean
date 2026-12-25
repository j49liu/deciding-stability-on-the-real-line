import Scalar.Sign
import Scalar.Flat

/-! The reduction from isolated stability to two eventual signs. -/
namespace Scalar
open Filter Topology Set
open scoped ContDiff

/-- The local input need only agree with the formula sufficiently near zero.
The weaker smooth input promise used in the table is handled below. -/
def LocalInput (a : Expr) : Prop :=
  (∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x) ∧ LocallyLipschitz a.field ∧ Isolated a.field

namespace Tail

def right := Expr.div (.nat 1) .var
def left := Expr.div (.sub (.nat 0) (.nat 1)) .var

@[simp] theorem eval_right (t : ℝ) : right.eval t = t⁻¹ := by simp [right, Expr.eval]
@[simp] theorem eval_left (t : ℝ) : left.eval t = -t⁻¹ := by simp [left, Expr.eval, div_eq_mul_inv]

def Punctured (a : Expr) :=
  (∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x) ∧ Isolated a.field

theorem sides_punctured {a : Expr} (ha : Punctured a) :
    Promise (a.substitute right) ∧ Promise (a.substitute left) := by
  obtain ⟨hd,r,hr,hi⟩ := ha
  rw [eventually_nhdsWithin_iff] at hd
  obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.mp hd
  obtain ⟨m, hm⟩ := eventually_atTop.1 (show ∀ᶠ t : ℝ in atTop, t⁻¹ < min s r from
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds (lt_min hs hr)))
  have H (b : Expr) (hb : ∀ t : ℝ, 0 < t → b.Defined t ∧ |b.eval t| = t⁻¹) :
      Promise (a.substitute b) := by
    filter_upwards [eventually_ge_atTop m, eventually_gt_atTop (0:ℝ)] with t ht ht'
    obtain ⟨hbd, hv⟩ := hb t ht'
    have hn : b.eval t ≠ 0 := abs_pos.mp (hv.symm ▸ inv_pos.mpr ht')
    have ha' : a.Defined (b.eval t) :=
      hs' (by simpa [Real.dist_eq, hv] using (lt_min_iff.mp (hm t ht)).1) hn
    refine ⟨Expr.defined_substitute hbd ha', ?_⟩
    have hx := hi (b.eval t) hn (hv.trans_lt (lt_min_iff.mp (hm t ht)).2)
    simpa [Expr.eval_substitute, Expr.field, hn] using hx
  exact ⟨H right (fun t ht => by simp [right, Expr.eval, Expr.Defined, ht.ne', abs_of_pos ht]),
    H left (fun t ht => by simp [left, Expr.eval, div_eq_mul_inv, Expr.Defined, ht.ne', abs_of_pos ht])⟩

theorem sides {a : Expr} (ha : LocalInput a) :
    Promise (a.substitute right) ∧ Promise (a.substitute left) :=
  sides_punctured ⟨ha.1,ha.2.2⟩

def Inward (f : ℝ → ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, x ≠ 0 → |x| < r → x * f x < 0

theorem inward_signs (a : Expr) :
    Inward a.field ↔ Negative (a.substitute right) ∧ Positive (a.substitute left) := by
  constructor
  · rintro ⟨r,hr,h⟩
    have ht : ∀ᶠ t : ℝ in atTop, t⁻¹ < r :=
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds hr)
    constructor
    · filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with t ht hp
      have hpos := inv_pos.mpr hp
      have hh := h t⁻¹ hpos.ne' (by rwa [abs_of_pos hpos])
      simpa [Expr.eval_substitute, Expr.field, hpos.ne'] using
        (neg_of_mul_neg_right hh hpos.le)
    · filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with t ht hp
      have hn := neg_neg_of_pos (inv_pos.mpr hp)
      have hh := h (-t⁻¹) hn.ne (by rwa [abs_of_neg hn,neg_neg])
      simpa [Expr.eval_substitute, Expr.field, hn.ne] using
        (pos_of_mul_neg_right hh hn.le)
  · rintro ⟨hr,hl⟩
    obtain ⟨M,hM⟩ := eventually_atTop.1 (Filter.Eventually.and hr hl)
    have hpos : 0 < |M| + 1 := by positivity
    refine ⟨(|M|+1)⁻¹, by positivity, fun x hx hx' => ?_⟩
    have hh := (lt_inv_comm₀ (abs_pos.mpr hx) hpos).mp hx'
    have hv := hM |x|⁻¹ (by linarith [le_abs_self M])
    simp only [Expr.field, hx, ↓reduceIte]
    rcases hx.lt_or_gt with hn|hp
    · apply mul_neg_of_neg_of_pos hn
      simpa [Expr.eval_substitute, abs_of_neg hn] using hv.2
    · apply mul_neg_of_pos_of_neg hp
      simpa [Expr.eval_substitute, abs_of_pos hp] using hv.1

theorem las_signs {a : Expr} (ha : LocalInput a) :
    LAS a.field ↔ Negative (a.substitute right) ∧ Positive (a.substitute left) :=
  (las_iff ha.2.1 a.field_zero).trans (inward_signs a)

theorem inward_decision (h : Solves Promise Positive) :
    Solves Punctured (fun a => Inward a.field) := by
  have hr : Solves Punctured (fun a => Negative (a.substitute right)) :=
    h.negate.precompose (fun a => a.substitute right) _ (Expr.substituteCode_primrec right)
      (Expr.substituteCode_spec right) (fun _ ha => (sides_punctured ha).1)
      (fun _ ha => (negative_iff (sides_punctured ha).1).symm)
  have hl : Solves Punctured (fun a => Positive (a.substitute left)) :=
    h.precompose (fun a => a.substitute left) _ (Expr.substituteCode_primrec left)
      (Expr.substituteCode_spec left) (fun _ ha => (sides_punctured ha).2) (fun _ _ => Iff.rfl)
  obtain ⟨c,hc⟩ := hr.conj hl
  refine ⟨c, fun a ha => ?_⟩
  obtain ⟨b,hb,hv⟩ := hc a ha
  exact ⟨b,hb,hv.trans (inward_signs a).symm⟩

/-- A formula need only describe this field on a punctured neighborhood.
The same program works for every locally Lipschitz continuation. -/
def GermDecision : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ (a : Expr) (f : ℝ → ℝ), LocallyLipschitz f → f 0 = 0 →
    Isolated f → (∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x ∧ a.eval x = f x) →
    ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ LS f) ∧ (b = 1 ↔ LAS f)

theorem germ_decision (h : Solves Promise Positive) : GermDecision := by
  obtain ⟨c,hc⟩ := inward_decision h
  refine ⟨c,fun a f hl h0 hi he => ?_⟩
  have hd := he.mono fun _ h => h.1
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨s,hs,ha⟩ := Metric.eventually_nhds_iff.mp he
  have hv (x : ℝ) (hx : x ≠ 0) (hxs : |x| < s) : a.field x = f x := by
    simpa [Expr.field,hx] using (ha (by simpa [Real.dist_eq] using hxs) hx).2
  have his : Isolated a.field := by
    obtain ⟨r,hr,hd⟩ := hi
    refine ⟨min r s,lt_min hr hs,fun x hx hxr => ?_⟩
    rw [hv x hx (lt_min_iff.mp hxr).2]
    exact hd x hx (lt_min_iff.mp hxr).1
  have eq : Inward a.field ↔ Inward f := by
    constructor <;> rintro ⟨r,hr,hp⟩ <;> refine ⟨min r s,lt_min hr hs,fun x hx hxr => ?_⟩
    · rw [← hv x hx (lt_min_iff.mp hxr).2]; exact hp x hx (lt_min_iff.mp hxr).1
    · rw [hv x hx (lt_min_iff.mp hxr).2]; exact hp x hx (lt_min_iff.mp hxr).1
  obtain ⟨b,hb,hp⟩ := hc a ⟨hd,his⟩
  have hL := hp.trans (eq.trans (las_iff hl h0).symm)
  exact ⟨b,hb,hL.trans (ls_iff_las_of_isolated hl h0 hi).symm,hL⟩

theorem local_decisions (h : Solves Promise Positive) :
    Solves LocalInput (fun a => LS a.field) ∧ Solves LocalInput (fun a => LAS a.field) := by
  obtain ⟨c,hc⟩ := germ_decision h
  constructor <;> refine ⟨c, fun a ha => ?_⟩
  all_goals
    have he : ∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x ∧ a.eval x = a.field x := by
      filter_upwards [ha.1,self_mem_nhdsWithin] with x hx hn
      exact ⟨hx,by simp [Expr.field,show x ≠ 0 from hn]⟩
    obtain ⟨b,hb,hv,hs⟩ := hc a a.field ha.2.1 a.field_zero ha.2.2 he
    first | exact ⟨b,hb,hv⟩ | exact ⟨b,hb,hs⟩

theorem isolated_decisions (h : Solves Promise Positive) :
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LS a.field) ∧
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LAS a.field) := by
  have hv : ∀ a : Expr, a.Valid ∧ Isolated a.field → LocalInput a := by
    rintro a ⟨⟨hr,hs⟩,hi⟩
    refine ⟨?_,(hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz,hi⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hr x hx
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := local_decisions h
  exact ⟨⟨c,fun a ha => hc a (hv a ha)⟩,⟨d,fun a ha => hd a (hv a ha)⟩⟩

end Tail
end Scalar
