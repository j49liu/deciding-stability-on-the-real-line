import Scalar.AnalyticInterval

/-!
# The analytic decision and radius procedures on regular expressions

The data returned by one partial recursive machine include the order,
the code of a closed expression for the leading coefficient, the
denominator minus one of a rational radius, and the coefficient sign.
-/

namespace Scalar
open Nat Numeric Expr.Compiler Set Filter
open scoped Topology

/-- Substituting the constant zero changes no node of a closed term. -/
def Expr.ClosedTerm (a : Expr) := a.substitute (.nat 0) = a

theorem Expr.ClosedTerm.constant {a : Expr} (h : a.ClosedTerm) (x : ℝ) :
    a.eval x = a.eval 0 := by
  have he := eval_substitute a (.nat 0) x
  rw [show a.substitute (.nat 0) = a from h] at he
  simpa [eval] using he

theorem Expr.ClosedTerm.div {a b : Expr} (ha : a.ClosedTerm) (hb : b.ClosedTerm) :
    (a.div b).ClosedTerm := congrArg₂ Expr.div ha hb

theorem Expr.freeze_closed (a : Expr) : (AnalyticReduction.freeze a).ClosedTerm := by
  unfold ClosedTerm AnalyticReduction.freeze substitute
  induction a <;> simp [fold, *]

theorem Expr.coefficient_closed (a : Expr) (k : ℕ) : (a.coefficient k).ClosedTerm :=
  (freeze_closed _).div (b := .nat _) rfl

/-- In order, the fields are order, coefficient code, scale, and sign
(true for a negative coefficient). -/
abbrev JetData := ℕ × ℕ × ℕ × Bool

namespace JetData

def Exact (q : JetData) (f : ℝ → ℝ) : Prop :=
  ∃ c : Expr, c.code = q.2.1 ∧ c.Everywhere ∧
    c.ClosedTerm ∧
    (q.2.2.2 = true ↔ c.eval 0 < 0) ∧ JetBound f q.1 (c.eval 0) q.2.2.1

def Output (q : JetData) (f : ℝ → ℝ) : Prop :=
  ∃ c : Expr, c.code = q.2.1 ∧ c.Everywhere ∧ c.ClosedTerm ∧
    (q.2.2.2 = true ↔ c.eval 0 < 0) ∧
    analyticOrderAt f 0 = q.1 ∧
    Tendsto (fun x ↦ f x / x ^ q.1) (𝓝[≠] 0) (𝓝 (c.eval 0)) ∧
    LeadingBound f q.1 (c.eval 0) (radius q.2.2.1)

theorem Exact.output {q : JetData} {f : ℝ → ℝ} (h : Exact q f)
    (ha : AnalyticAt ℝ f 0) (hz : f 0 = 0) : Output q f := by
  obtain ⟨c,hc,hd,he,hs,hb⟩ := h
  exact ⟨c,hc,hd,he,hs,hb.order,hb.limit,hb.leading ha hz⟩

def pack (x k n : ℕ) : JetData := (k,coeffCode x k,n,negative (jetCode x k) n)

theorem pack_pr : Primrec₂ (fun p : ℕ × ℕ ↦ pack p.1 p.2) := by
  open Primrec in
    exact ((snd.comp .fst).pair ((coeffCode_pr.comp (fst.comp .fst) (snd.comp .fst)).pair
      (snd.pair (negative_pr.comp (jetCode_pr.comp (fst.comp .fst) (snd.comp .fst)) .snd)))).to₂

/-- Partial recursive extraction on any expression regular at zero
whose analytic germ is nonzero. This includes units of order zero. -/
theorem compute (h : ZeroTest) :
    ∃ r : ℕ →. JetData, Partrec r ∧ ∀ a : Expr, a.Defined 0 →
      analyticOrderAt a.eval 0 ≠ ⊤ → ∃ q ∈ r a.code, Exact q a.eval ∧
        ∀ x : ℝ, |x| ≤ (radius q.2.2.1 : ℝ) → a.Defined x := by
  obtain ⟨f,hf,horder⟩ := regular_order h
  obtain ⟨s,hs,hfind⟩ := find_witness admissibleJet_pr
  have hnext := hs.map pack_pr.to_comp
  refine ⟨_,hf.bind hnext.to₂,fun a ha ho ↦ ?_⟩
  obtain ⟨k,hk⟩ := ENat.ne_top_iff_exists.mp ho
  have hnz : ((Expr.diff^[k]) a).eval 0 ≠ 0 := by
    rw [ha.jet_eval]
    exact (order_derivatives (Expr.analyticAt_eval ha) hk.symm k le_rfl).not.mpr (lt_irrefl k)
  have hgood : ∃ n, admissibleJet (a.code,k) n := by
    simpa only [admissibleJet,jetCode_spec] using
      ((valid_eventually ha).and (sharp_eventually (ha.jet k) hnz)).exists
  obtain ⟨n,hn,hvalid,hsharp⟩ := hfind _ hgood
  rw [jetCode_spec] at hsharp
  obtain ⟨hb,hneg⟩ := ha.sharp_bound hk.symm hvalid hsharp
  refine ⟨pack a.code k n,Part.mem_bind_iff.mpr ⟨k,horder a ha k hk.symm,
    (Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩⟩,⟨a.coefficient k,(coeffCode_spec a k).symm,
    ha.coefficient_defined k,a.coefficient_closed k,?_,hb⟩,fun _ hx ↦ valid_on hvalid hx⟩
  · simpa only [pack,jetCode_spec] using hneg

def inwardBit (q : JetData) : ℕ := if q.1 % 2 = 1 ∧ q.2.2.2 = true then 1 else 0

theorem inwardBit_pr : Primrec inwardBit :=
  Primrec.ite ((Primrec.eq.comp (Primrec.nat_mod.comp .fst (.const _)) (.const _)).and
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp .snd)) (.const _))) (.const _) (.const _)

theorem Output.inward_iff {q : JetData} {f : ℝ → ℝ} (h : Output q f)
    (hf : LocallyLipschitz f) (hz : f 0 = 0) :
    (inwardBit q = 1 ↔ LS f) ∧ (inwardBit q = 1 ↔ LAS f) := by
  obtain ⟨c,_,_,_,hs,_,_,hb⟩ := h
  rw [hb.ls_iff_odd_neg hf hz,hb.las_iff_odd_neg hf hz]
  simp [inwardBit,Nat.odd_iff,hs]

end JetData

/-- Uniform version of the effective conclusions in Theorem 4.1 on a
specified analytic promise. Divergence on the zero germ is allowed. -/
def LeadingRoutine (D : Expr → Prop) : Prop :=
  ∃ r : ℕ →. JetData, Partrec r ∧ ∀ a : Expr, D a → Isolated a.field →
    ∃ q ∈ r a.code, JetData.Output q a.field

theorem regular_leading (h : ZeroTest) : LeadingRoutine Expr.RegularInput := by
  obtain ⟨r,hr,he⟩ := JetData.compute h
  refine ⟨r,hr,fun a ha hi ↦ ?_⟩
  have ho := (analytic_isolated_iff ha.analytic.2 a.field_zero ha.analytic.lipschitz).mp hi
  rw [ha.field_eq] at ho
  obtain ⟨q,hq,hb,_⟩ := he a (ha.1 0) ho
  rw [ha.field_eq]
  exact ⟨q,hq,hb.output (Expr.analyticAt_eval (ha.1 0)) ha.2⟩

namespace LeadingRoutine
variable {D : Expr → Prop}

/-- The same machine decides both local stability questions whenever
the origin is isolated. -/
theorem isolated_stability (h : LeadingRoutine D) (hd : ∀ a, D a → a.AnalyticInput) :
    Solves (fun a ↦ D a ∧ Isolated a.field) (fun a ↦ LS a.field) ∧
    Solves (fun a ↦ D a ∧ Isolated a.field) (fun a ↦ LAS a.field) := by
  obtain ⟨r,hr,he⟩ := h
  have hm := hr.map (JetData.inwardBit_pr.comp Primrec.snd).to₂.to_comp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  have ht : ∀ a : Expr, D a → Isolated a.field →
      ∃ b ∈ c.eval a.code, (b = 1 ↔ LS a.field) ∧ (b = 1 ↔ LAS a.field) := by
    intro a ha hi
    obtain ⟨q,hq,hb⟩ := he a ha hi
    rw [hc]
    exact ⟨_,(Part.mem_map_iff _).mpr ⟨q,hq,rfl⟩,
      hb.inward_iff (hd _ ha).lipschitz a.field_zero⟩
  constructor <;> refine ⟨c,fun a ha ↦ ?_⟩ <;>
    obtain ⟨b,hb,hl,has⟩ := ht a ha.1 ha.2
  · exact ⟨b,hb,hl⟩
  · exact ⟨b,hb,has⟩

theorem stability (h : LeadingRoutine D) (hd : ∀ a, D a → a.AnalyticInput)
    (hi : Solves D (fun a ↦ Isolated a.field)) :
    Solves D (fun a ↦ LS a.field) ∧ Solves D (fun a ↦ LAS a.field) := by
  obtain ⟨hl,ha⟩ := h.isolated_stability hd
  refine ⟨hi.branch hl 1 (fun _ hv hi ↦ ⟨hv,hi⟩) ?_,
    hi.branch ha 0 (fun _ hv hi ↦ ⟨hv,hi⟩) ?_⟩
  · intro a hv hi
    have hz := not_not.mp (mt (analytic_isolated_iff (hd _ hv).2 a.field_zero
      (hd _ hv).lipschitz).mpr hi)
    exact iff_of_true rfl (zero_germ_tests (hd _ hv).lipschitz a.field_zero hz).2.1
  · intro a hv hi
    exact iff_of_false zero_ne_one (fun h ↦ hi (h.isolated (hd _ hv).lipschitz a.field_zero))

theorem radius_procedure (h : LeadingRoutine D) (hd : ∀ a, D a → a.AnalyticInput) :
    RationalProcedure (fun a ↦ D a ∧ Isolated a.field) (fun a r ↦
      0 < r ∧ (∀ x : ℝ, x ≠ 0 → |x| ≤ r → a.field x ≠ 0) ∧
      (LAS a.field → Icc (-r) r ⊆ Basin a.field)) := by
  obtain ⟨r,hr,he⟩ := h
  have hc : Primrec (fun q : JetData ↦ ((1,0,q.2.2.1) : QCode)) :=
    (Primrec.const _).pair ((Primrec.const _).pair (Primrec.fst.comp (Primrec.snd.comp .snd)))
  refine ⟨_,hr.map (hc.comp Primrec.snd).to₂.to_comp,fun a ha ↦ ?_⟩
  obtain ⟨q,hq,_,_,_,_,_,_,_,hb⟩ := he a ha.1 ha.2
  refine ⟨_,(Part.mem_map_iff _).mpr ⟨q,hq,rfl⟩,?_⟩
  have hq' : BasinGap.rationalValue (1,0,q.2.2.1) = (radius q.2.2.1 : ℝ) := by
    simp [BasinGap.rationalValue,radius]
  change 0 < BasinGap.rationalValue (1,0,q.2.2.1) ∧ _
  dsimp only
  rw [hq']
  exact ⟨by exact_mod_cast hb.radius_pos,fun _ hx hr ↦ hb.ne_zero hx hr,
    hb.interval_subset (hd _ ha.1).lipschitz a.field_zero⟩

end LeadingRoutine

theorem Schanuel.regular_stability (sc : Schanuel) :
    Solves Expr.RegularInput (fun a ↦ LS a.field) ∧
    Solves Expr.RegularInput (fun a ↦ LAS a.field) := by
  obtain ⟨c,hc⟩ := sc.analytic_isolation
  exact (regular_leading sc.zeroTest).stability (fun _ ha ↦ ha.analytic)
    ⟨c,fun a ha ↦ hc a ha.analytic⟩

end Scalar
