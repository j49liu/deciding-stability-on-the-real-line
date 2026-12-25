import Scalar.AnalyticQuotient
import Scalar.CompactNormalize

/-!
# Finding regular presentations of singular germs

The input may have essential singularities at intermediate gates. A
search over pairs of ordinary expressions succeeds whenever the input
germ is a quotient of two expressions regular at zero. The search needs
no syntactic description of how such a presentation is obtained.
-/

namespace Scalar
open Filter Set Numeric Nat Nat.Partrec.Code Expr.Compiler
open scoped Topology

/-- A promise on the function, including no presentation data. -/
def Expr.QuotientGerm (a : Expr) : Prop :=
  ∃ g h : Expr, g.Defined 0 ∧ h.Defined 0 ∧ analyticOrderAt h.eval 0 ≠ ⊤ ∧
    g.eval =ᶠ[𝓝[≠] 0] a.field * h.eval

def Expr.QuotientInput (a : Expr) := a.AnalyticInput ∧ a.QuotientGerm

theorem Expr.RegularInput.quotient {a : Expr} (ha : a.RegularInput) : a.QuotientInput := by
  refine ⟨ha.analytic,a,.nat 1,ha.1 0,trivial,?_,?_⟩
  · rw [Ne, analyticOrderAt_eq_top]
    simp [eval]
    exact NeBot.ne inferInstance
  · rw [ha.field_eq]
    filter_upwards with x
    simp [eval]

namespace Presentation

structure Represents (a g h : Expr) : Prop where
  numerator : g.Defined 0
  denominator : h.Defined 0
  nonzero : analyticOrderAt h.eval 0 ≠ ⊤
  identity : ∀ x : ℝ, x ≠ 0 → g.Defined x → h.Defined x → g.eval x = a.field x * h.eval x

theorem Represents.germ {a g h : Expr} (p : Represents a g h) :
    g.eval =ᶠ[𝓝[≠] 0] a.field * h.eval := by
  filter_upwards [self_mem_nhdsWithin,p.numerator.near.filter_mono nhdsWithin_le_nhds,
    p.denominator.near.filter_mono nhdsWithin_le_nhds] with x hx hg hh
  exact p.identity x hx hg hh

theorem Represents.full {a g h : Expr} (p : Represents a g h) (ha : a.AnalyticInput) :
    g.eval =ᶠ[𝓝 0] a.field * h.eval := by
  have hg := (Expr.analyticAt_eval p.numerator).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hh := (ha.2.mul (Expr.analyticAt_eval p.denominator)).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact eventuallyEq_nhds_of_eventuallyEq_nhdsNE p.germ
    (tendsto_nhds_unique (hg.congr' p.germ) hh)

def residual (a g h : Expr) := g.sub (a.mul h)

def GermMachine (c : Nat.Partrec.Code) : Prop :=
  ∀ (a : Expr) (r : ℝ), a.Defined r →
    ∃ b : ℕ, b ∈ c.eval a.code ∧ (b = 1 ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0)

def check (c : Nat.Partrec.Code) (x g h b t : ℕ) : Prop :=
  (probe g t).Valid ∧ (probe h t).Valid ∧ evaln t c h = some b ∧ b ≠ 1 ∧
    evaln t c (bin 3 g (bin 4 x h)) = some 1

theorem check_pr {α : Type} [Primcodable α] (c : Nat.Partrec.Code)
    {x g h b t : α → ℕ} (hx : Primrec x) (hg : Primrec g) (hh : Primrec h)
    (hb : Primrec b) (ht : Primrec t) :
    PrimrecPred (fun y ↦ check c (x y) (g y) (h y) (b y) (t y)) := by
  open Primrec in
    have hz := (bin_pr 3).comp hg ((bin_pr 4).comp hx hh)
    exact (Primrec.eq.comp (snd.comp (snd.comp (probe_pr.comp hg ht))) (.const true)).and
      ((Primrec.eq.comp (snd.comp (snd.comp (probe_pr.comp hh ht))) (.const true)).and
      ((Primrec.eq.comp (primrec_evaln.comp ((ht.pair (.const c)).pair hh))
        (option_some.comp hb)).and ((Primrec.eq.comp hb (.const 1)).not.and
      (Primrec.eq.comp (primrec_evaln.comp ((ht.pair (.const c)).pair hz)) (.const (some 1))))))

def test (c : Nat.Partrec.Code) (x n : ℕ) : Prop :=
  check c x (Expr.Compiler.normalize n.unpair.1.unpair.1)
    (Expr.Compiler.normalize n.unpair.1.unpair.2) n.unpair.2.unpair.1 n.unpair.2.unpair.2

theorem test_pr (c : Nat.Partrec.Code) : PrimrecRel (test c) := by
  open Primrec in
    have l := Primrec.unpair.comp (fst.comp (Primrec.unpair.comp (snd (α := ℕ) (β := ℕ))))
    have r := Primrec.unpair.comp (snd.comp (Primrec.unpair.comp (snd (α := ℕ) (β := ℕ))))
    exact check_pr c .fst (normalize_pr.comp (fst.comp l)) (normalize_pr.comp (snd.comp l))
      (fst.comp r) (snd.comp r)

variable {a g h : Expr} {c : Nat.Partrec.Code}

private theorem defined_zero {a : Expr} {n : ℕ} (hv : (probe a.code n).Valid) : a.Defined 0 :=
  valid_on hv (by simpa using (radius_pos n).le)

theorem check_sound (hc : GermMachine c) (ha : a.Regular) {b t : ℕ}
    (ht : check c a.code g.code h.code b t) : Represents a g h := by
  obtain ⟨hg,hh,he,hb,hr⟩ := ht
  refine ⟨defined_zero hg,defined_zero hh,?_,?_⟩
  · obtain ⟨d,hd,hd'⟩ := hc h 0 (defined_zero hh)
    intro hz
    have hm : b ∈ c.eval h.code := evaln_sound (Option.mem_def.mpr he)
    exact hb ((Part.mem_unique hm hd).trans (hd'.mpr (analyticOrderAt_eq_top.mp hz)))
  · intro x hx hgx hhx
    have hd : (residual a g h).Defined x := ⟨hgx,ha x hx,hhx⟩
    have hm : 1 ∈ c.eval (residual a g h).code := evaln_sound (Option.mem_def.mpr hr)
    obtain ⟨d,hd,hd'⟩ := hc _ x hd
    have hv := (hd'.mp (Part.mem_unique hd hm)).self_of_nhds
    simpa [residual,Expr.eval,Expr.field,hx,sub_eq_zero] using hv

private theorem residual_zero (hc : GermMachine c) (ha : a.Regular)
    (hg : g.Defined 0) (hh : h.Defined 0) (he : g.eval =ᶠ[𝓝[≠] 0] a.field * h.eval) :
    1 ∈ c.eval (residual a g h).code := by
  have he' := (eventually_nhdsWithin_iff.mp he).eventually_nhds
  have ht := ((hg.near.and hh.near).and he').filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨x,⟨⟨hgx,hhx⟩,hx'⟩,hx⟩ := (ht.and self_mem_nhdsWithin).exists
  have hd : (residual a g h).Defined x := ⟨hgx,ha _ hx,hhx⟩
  obtain ⟨d,hd,hd'⟩ := hc _ x hd
  have hz : d = 1 := by
    apply hd'.mpr
    filter_upwards [hx',continuousAt_id.eventually_ne (show x ≠ 0 from hx)] with y hy hy'
    have hy' : y ≠ 0 := hy'
    simpa [residual,Expr.eval,Expr.field,hy',sub_eq_zero] using hy hy'
  exact hz ▸ hd

theorem test_complete (hc : GermMachine c) (ha : a.Regular) (hq : a.QuotientGerm) :
    ∃ n, test c a.code n := by
  obtain ⟨g,h,hg,hh,hn,he⟩ := hq
  obtain ⟨b,hb,hb'⟩ := hc h 0 hh
  have hb1 : b ≠ 1 := fun h ↦ hn (analyticOrderAt_eq_top.mpr (hb'.mp h))
  obtain ⟨j,hj⟩ := evaln_complete.mp hb
  obtain ⟨k,hk⟩ := evaln_complete.mp (residual_zero hc ha hg hh he)
  obtain ⟨t,ht,ht',hg',hh'⟩ := ((eventually_ge_atTop j).and
    ((eventually_ge_atTop k).and ((valid_eventually hg).and (valid_eventually hh)))).exists
  refine ⟨pair (pair g.code h.code) (pair b t),?_⟩
  simp only [test,unpair_pair,normalize_code]
  exact ⟨hg',hh',Option.mem_def.mp (evaln_mono ht hj),hb1,Option.mem_def.mp (evaln_mono ht' hk)⟩

theorem find (sc : Schanuel) : ∃ p : ℕ →. (ℕ × ℕ), Partrec p ∧
    ∀ a : Expr, a.Regular → a.QuotientGerm →
      ∃ g h : Expr, (g.code,h.code) ∈ p a.code ∧ Represents a g h := by
  obtain ⟨c,hc⟩ := sc.germ
  obtain ⟨s,hs,hfind⟩ := find_witness (test_pr c)
  have hu := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hp := (normalize_pr.comp (Primrec.fst.comp hu)).pair
    (normalize_pr.comp (Primrec.snd.comp hu))
  refine ⟨_,hs.map (hp.comp Primrec.snd).to₂.to_comp,fun a ha hq ↦ ?_⟩
  obtain ⟨n,hn,ht⟩ := hfind _ (test_complete hc ha hq)
  refine ⟨Expr.Compiler.decode n.unpair.1.unpair.1,Expr.Compiler.decode n.unpair.1.unpair.2,
    (Part.mem_map_iff _).mpr ⟨n,hn,?_⟩,check_sound hc ha (b := n.unpair.2.unpair.1)
      (t := n.unpair.2.unpair.2) ?_⟩
  · rw [code_decode,code_decode]
  · rw [code_decode,code_decode]
    exact ht

end Presentation

/-- The search and both derivative computations use only the original
expression code as input. -/
theorem Schanuel.quotient_leading (sc : Schanuel) : LeadingRoutine Expr.QuotientInput := by
  obtain ⟨p,hp,hfind⟩ := Presentation.find sc
  obtain ⟨f,hf,hjet⟩ := JetData.compute sc.zeroTest
  have hh := (hf.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × ℕ) (β := JetData)))).map
    (JetData.quotient_pr.comp (Primrec.snd.comp .fst) .snd).to₂.to_comp
  have hg := (hf.comp (Computable.fst (α := ℕ) (β := ℕ))).bind hh.to₂
  refine ⟨_,hp.bind (hg.comp Computable.snd).to₂,fun a ha hi ↦ ?_⟩
  obtain ⟨g,h,hp',he⟩ := hfind a ha.1.1 ha.2
  have hnf := (analytic_isolated_iff ha.1.2 a.field_zero ha.1.lipschitz).mp hi
  have hnh := he.nonzero
  have hha := Expr.analyticAt_eval he.denominator
  have hng : analyticOrderAt g.eval 0 ≠ ⊤ := by
    rw [analyticOrderAt_congr (he.full ha.1),analyticOrderAt_mul ha.1.2 hha]
    obtain ⟨i,hi⟩ := ENat.ne_top_iff_exists.mp hnf
    obtain ⟨j,hj⟩ := ENat.ne_top_iff_exists.mp hnh
    rw [← hi,← hj,← ENat.natCast_add]
    exact ENat.natCast_ne_top _
  obtain ⟨q,hq,hq',hdq⟩ := hjet g he.numerator hng
  obtain ⟨r,hr,hr',hdr⟩ := hjet h he.denominator hnh
  refine ⟨JetData.quotient q r,Part.mem_bind_iff.mpr ⟨_,hp',Part.mem_bind_iff.mpr
    ⟨q,hq,(Part.mem_map_iff _).mpr ⟨r,hr,rfl⟩⟩⟩,
    hq'.quotient_output hr' ha.1.2 a.field_zero hnf hha (he.full ha.1) ?_⟩
  exact fun x hx hw ↦ he.identity x hx (hdq x (hw.trans (radius_le (le_max_left _ _))))
    (hdr x (hw.trans (radius_le (le_max_right _ _))))

theorem Schanuel.quotient_stability (sc : Schanuel) :
    Solves Expr.QuotientInput (fun a ↦ LS a.field) ∧
    Solves Expr.QuotientInput (fun a ↦ LAS a.field) := by
  obtain ⟨c,hc⟩ := sc.analytic_isolation
  exact sc.quotient_leading.stability (fun _ ha ↦ ha.1) ⟨c,fun a ha ↦ hc a ha.1⟩

theorem Schanuel.quotient_radius (sc : Schanuel) :
    RationalProcedure (fun a ↦ a.QuotientInput ∧ Isolated a.field) (fun a r ↦
      0 < r ∧ (∀ x : ℝ, x ≠ 0 → |x| ≤ r → a.field x ≠ 0) ∧
      (LAS a.field → Icc (-r) r ⊆ Basin a.field)) :=
  sc.quotient_leading.radius_procedure (fun _ ha ↦ ha.1)

end Scalar
