import Scalar.AnalyticRadius
import Scalar.AnalyticResults
import Scalar.TailResults

/-!
# Oracle comparisons for promise problems

An oracle may diverge outside the promise. A one-query reduction uses
the same primitive recursive query and partial recursive postprocessing
for every oracle realizing the second problem. All reverse reductions
below use one query, without any transcendence hypothesis.
-/
namespace Scalar.Oracle
open scoped Computability ContDiff
open AnalyticReduction Tail Filter Topology Numeric

abbrev Task := (ℕ →. ℕ) → Prop

def decision (D P : Expr → Prop) : Task :=
  fun c => ∀ a, D a → ∃ b ∈ c a.code, b = 1 ↔ P a

def zero : Task := decision (fun a => a.Defined 0) (fun a => a.eval 0 = 0)

def OneQuery (A B : Task) : Prop :=
  ∃ (q : ℕ → ℕ) (p : ℕ × ℕ →. ℕ), Primrec q ∧ Partrec p ∧
    ∀ c, B c → A (fun n => (c (q n)).bind fun b => p (n,b))

def Reduces (A B : Task) : Prop := (∃ f, Partrec f ∧ A f) ∨ OneQuery A B

def Equivalent (A B : Task) : Prop := Reduces A B ∧ Reduces B A

theorem Reduces.turing {A B : Task} (h : Reduces A B) {c} (hc : B c) :
    ∃ f, A f ∧ f ≤ᵀ c := by
  rcases h with ⟨f,hf,ha⟩ | ⟨q,p,hq,hp,h⟩
  · exact ⟨f,ha,hf.turingReducible⟩
  refine ⟨_,h c hc,RecursiveIn.iff_nat.mpr ?_⟩
  have ho : Nat.RecursiveIn {c} (fun n => c (q n)) :=
    ((Nat.RecursiveIn.oracle c (Set.mem_singleton _)).comp
      (Primrec.nat_iff.mp hq).recursiveIn).of_eq (fun n => by simp; exact Part.bind_some (q n) c)
  have hd := (Partrec.nat_iff.mp (hp.comp Primrec.unpair.to_comp))
  apply (hd.recursiveIn.comp ((Primrec.nat_iff.mp Primrec.id).recursiveIn.pair ho)).of_eq
  intro n
  have hh (m : Part ℕ) : (Part.some (Nat.pair n) <*> m) = (Nat.pair n <$> m) := pure_seq _ _
  cases hval : c (q n) using Part.induction_on <;> simp [hh]

theorem ordinary {D P : Expr → Prop} (h : Solves D P) (B : Task) :
    Reduces (decision D P) B := by
  obtain ⟨c,hc⟩ := h
  exact Or.inl ⟨c.eval,Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c,rfl⟩),hc⟩

theorem ask {B : Task} {F : Expr → Expr} (hf : CanBuild F)
    (post : ℕ → ℕ) (hp : Primrec post)
    (h : ∀ c, B c → ∀ a : Expr, a.Defined 0 →
      ∃ b ∈ c (F a).code, post b = 1 ↔ a.eval 0 = 0) :
    OneQuery zero B := by
  obtain ⟨q,hq,hc⟩ := hf
  refine ⟨q,_,hq,(hp.comp Primrec.snd).to_comp.partrec,fun c hb a ha => ?_⟩
  obtain ⟨b,hb',he⟩ := h c hb a ha
  exact ⟨_,Part.mem_bind_iff.mpr ⟨b,by rwa [hc],Part.mem_some _⟩,he⟩

theorem isolation : OneQuery zero (decision Expr.AnalyticInput (fun a => Isolated a.field)) := by
  apply ask CanBuild.lin_code (fun b => if b = 1 then 0 else 1)
    (Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const 0) (.const 1))
  intro c h a ha
  obtain ⟨b,hb,he⟩ := h _ (lin_input ha)
  exact ⟨b,hb,by simp [he,lin_isolated]⟩

theorem analytic_ls : OneQuery zero (decision Expr.AnalyticInput (fun a => LS a.field)) := by
  apply ask CanBuild.cub_code id Primrec.id
  intro c h a ha
  obtain ⟨b,hb,he⟩ := h _ (cub_input ha)
  exact ⟨b,hb,he.trans (cub_ls ha)⟩

theorem analytic_las : OneQuery zero (decision Expr.AnalyticInput (fun a => LAS a.field)) := by
  apply ask CanBuild.cub_code id Primrec.id
  intro c h a ha
  obtain ⟨b,hb,he⟩ := h _ (cub_input ha)
  exact ⟨b,hb,he.trans (cub_las ha)⟩

/-- Only the germ of the field is given to the oracle. -/
def germ (P : (ℝ → ℝ) → Prop) : Task :=
  fun c => ∀ (a : Expr) (f : ℝ → ℝ), LocallyLipschitz f → f 0 = 0 →
    Isolated f → (∀ᶠ x in 𝓝[≠] (0:ℝ), a.Defined x ∧ a.eval x = f x) →
    ∃ b ∈ c a.code, b = 1 ↔ P f

theorem germ_flat {P : (ℝ → ℝ) → Prop} {c} (hc : germ P c) :
    decision flatInput (fun a => P a.field) c := by
  rintro a ⟨⟨⟨hr,hs⟩,_⟩,hi⟩
  apply hc a _ (hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz a.field_zero hi
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ⟨hr x hx,by simp [Expr.field,show x ≠ 0 from hx]⟩

theorem flat_ls : OneQuery zero (decision flatInput (fun a => LS a.field)) := by
  apply ask flatCub_code id Primrec.id
  intro c h a ha
  have hp := flatCub_input ha
  obtain ⟨b,hb,he⟩ := h _ hp
  have hl := (hp.1.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  exact ⟨b,hb,he.trans ((ls_iff_las_of_isolated hl (Expr.field_zero _) hp.2).trans
    (flatCub_las ha))⟩

theorem flat_las : OneQuery zero (decision flatInput (fun a => LAS a.field)) := by
  apply ask flatCub_code id Primrec.id
  intro c h a ha
  obtain ⟨b,hb,he⟩ := h _ (flatCub_input ha)
  exact ⟨b,hb,he.trans (flatCub_las ha)⟩

theorem OneQuery.germ {P : (ℝ → ℝ) → Prop}
    (h : OneQuery zero (decision flatInput (fun a => P a.field))) : OneQuery zero (germ P) := by
  obtain ⟨q,p,hq,hp,h⟩ := h
  exact ⟨q,p,hq,hp,fun c hc => h c (germ_flat hc)⟩

/-- The sign of 1 − c²t tests whether c vanishes. -/
theorem sign : OneQuery zero (decision Promise Positive) := by
  let F := fun a : Expr => Expr.sub (.nat 1) (.mul (.mul (freeze a) (freeze a)) .var)
  have hf : CanBuild F := (CanBuild.const _).sub
    ((CanBuild.frozen.mul CanBuild.frozen).mul (CanBuild.const _))
  apply ask hf id Primrec.id
  intro c h a ha
  have hd (t : ℝ) : (F a).Defined t := by simp [F,Expr.Defined,freeze_defined ha]
  have he (t : ℝ) : (F a).eval t = 1 - a.eval 0 ^ 2 * t := by simp [F,Expr.eval,sq]
  by_cases hz : a.eval 0 = 0
  · have hh (t : ℝ) : 0 < (F a).eval t := by simp [he,hz]
    obtain ⟨b,hb,hb'⟩ := h (F a) (Eventually.of_forall fun t => ⟨hd t,(hh t).ne'⟩)
    exact ⟨b,hb,hb'.trans (iff_of_true (Eventually.of_forall hh) hz)⟩
  · have hn : Negative (F a) := by
      filter_upwards [eventually_gt_atTop (1 / a.eval 0 ^ 2)] with t ht
      rw [he,sub_neg,mul_comm]
      exact (div_lt_iff₀ (sq_pos_iff.mpr hz)).mp ht
    have hpr : Promise (F a) := hn.mono fun t ht => ⟨hd t,ht.ne⟩
    obtain ⟨b,hb,hb'⟩ := h _ hpr
    exact ⟨b,hb,hb'.trans (iff_of_false ((negative_iff hpr).mp hn) hz)⟩

/-- The oracle is free to supply either kind of radius on each input. -/
def radius : Task := fun c => ∀ a, analyticBoundedSink a →
  ∃ r : QCode, Encodable.encode r ∈ c a.code ∧ 0 < val r ∧
    ((∀ x, x ≠ 0 → |x| < val r → a.field x ≠ 0) ∨ Set.Ioo (-val r) (val r) ⊆ Basin a.field)

theorem one_radius : OneQuery zero radius := by
  let decode := fun p : ℕ × ℕ => (p.1,(Encodable.decode (α := QCode) p.2).getD default)
  have hd : Primrec decode :=
    Primrec.fst.pair (Primrec.option_getD_default.comp (Primrec.decode.comp Primrec.snd))
  obtain ⟨f,hf,hfind⟩ := find_witness closeEnough_pr
  obtain ⟨g,hg,he⟩ := CanBuild.radial_code
  refine ⟨g,_,hg,(hf.map compareHalf_pr.to_comp).comp hd.to_comp,fun c hc a ha => ?_⟩
  obtain ⟨r,hr,hpos,hgood⟩ := hc _ (radial_sink ha)
  obtain ⟨n,hn,hclose⟩ := hfind _ (enough_exists ha hpos)
  refine ⟨_,Part.mem_bind_iff.mpr ⟨_,by rw [he]; exact hr,?_⟩,
    compareHalf_spec hclose (radial_gap ha hgood)⟩
  simp only [decode,Encodable.encodek,Option.getD_some]
  exact (Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩

/-- Sections 4 and 7. The upper directions use ordinary algorithms.
The lower directions accept arbitrary correct partial oracles. -/
def LocalEquivalences : Prop :=
  Equivalent (decision Expr.AnalyticInput (fun a => Isolated a.field)) zero ∧
  Equivalent (decision Expr.AnalyticInput (fun a => LS a.field)) zero ∧
  Equivalent (decision Expr.AnalyticInput (fun a => LAS a.field)) zero ∧
  Equivalent (decision Promise Positive) zero ∧
  Equivalent (germ LS) zero ∧ Equivalent (germ LAS) zero ∧
  Equivalent (decision flatInput (fun a => LS a.field)) zero ∧
  Equivalent (decision flatInput (fun a => LAS a.field)) zero

theorem equivalences (sc : Schanuel) : LocalEquivalences := by
  obtain ⟨hi,hl,ha⟩ := sc.analytic_decisions
  obtain ⟨hs,ht⟩ := sc.flat_stability
  obtain ⟨c,hc⟩ := sc.local_germ
  have hr : Partrec c.eval := Partrec.nat_iff.mpr (Nat.Partrec.Code.exists_code.mpr ⟨c,rfl⟩)
  refine ⟨⟨ordinary hi _,.inr isolation⟩,⟨ordinary hl _,.inr analytic_ls⟩,
    ⟨ordinary ha _,.inr analytic_las⟩,⟨ordinary sc.eventual_sign _,.inr sign⟩,
    ⟨.inl ⟨_,hr,?_⟩,.inr flat_ls.germ⟩,⟨.inl ⟨_,hr,?_⟩,.inr flat_las.germ⟩,
    ⟨ordinary hs _,.inr flat_ls⟩,⟨ordinary ht _,.inr flat_las⟩⟩
  all_goals
    intro a f hf hz hi he
    obtain ⟨b,hb,h1,h2⟩ := hc a f hf hz hi he
    first | exact ⟨b,hb,h1⟩ | exact ⟨b,hb,h2⟩

end Scalar.Oracle
