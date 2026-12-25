import Scalar.CompactGrid
import Scalar.CompactSearch

/-!
# The compact decision procedure

The formula is parametrized so that its full range is already attained
on [0,2]. Meshes certify strict positivity, and a search for an implicit
zero certifies its failure. Interleaving both gives a partial recursive
procedure on expression codes.
-/

namespace Scalar.Grid

open Set Machine Window

/-- Positivity on [0,2] determines positivity on the full line. -/
def Restricted (a : Expr) :=
  a.Everywhere ∧ ((∀ x ∈ Icc (0:ℝ) 2, 0 < a.eval x) → ∀ x, 0 < a.eval x)

open Classical in
private noncomputable def trial (b : ℕ → ℕ) (g n : ℕ) : Option ℕ :=
  if Pass g n then some 1 else
  if BoundedTrace (b (detectCode g)) n then some 0 else none

private theorem trial_pr {b : ℕ → ℕ} (hb : Primrec b) : Primrec₂ (trial b) := by
  classical
  exact (Primrec.ite (pass_pr.comp Primrec.fst Primrec.snd) (.const (some 1))
    (Primrec.ite (boundedTrace_primrecRel.comp ((hb.comp detect_pr).comp .fst) .snd)
      (.const (some 0)) (.const none))).to₂

theorem decision (h : SimpleImplicitZeros) :
    ∃ c : ℕ →. ℕ, Partrec c ∧ ∀ a : Expr, Restricted a →
      ∃ y ∈ c a.code, (y = 1 ↔ ∀ x, 0 < a.eval x) := by
  obtain ⟨Z,hZ,hz⟩ := h.realZeros
  obtain ⟨b,hb,he⟩ := bounded_matrix hZ
  refine ⟨_,Partrec.rfindOpt (trial_pr hb).to_comp,fun a ha => ?_⟩
  have hn : (¬ ∃ n, BoundedTrace (b (detectCode a.code)) n) ↔ ∀ x, 0 < a.eval x := by
    rw [← predicate_iff_exists_bound,← he,detect_code,hz _ (detect_everywhere ha.1)]
    exact detect_iff ha.1
  have hd : (Nat.rfindOpt (trial b a.code)).Dom := by
    rw [Nat.rfindOpt_dom]
    by_cases hp : ∀ x, 0 < a.eval x
    · obtain ⟨n,hn⟩ := complete ha.1 (fun x _ => hp x)
      exact ⟨n,1,by simp [trial,hn]⟩
    · obtain ⟨n,hn⟩ := not_not.mp (mt hn.mp hp)
      refine ⟨n,0,?_⟩
      have hf : ¬Pass a.code n := fun h => hp (ha.2 (sound h))
      simp [trial,hf,hn]
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨n,ht⟩ := Nat.rfindOpt_spec hy
  refine ⟨y,hy,?_⟩
  by_cases hp : Pass a.code n
  · exact iff_of_true (by simpa [trial,hp,Option.mem_def,eq_comm] using ht) (ha.2 (sound hp))
  · by_cases hh : BoundedTrace (b (detectCode a.code)) n
    · have hy' : y = 0 := by simpa [trial,hp,hh,Option.mem_def,eq_comm] using ht
      exact iff_of_false (by simp [hy']) (fun h => hn.mpr h ⟨n,hh⟩)
    · simp [trial,hp,hh] at ht

end Scalar.Grid

namespace Scalar

open Numeric Set

/-- A zero tag tests nonvanishing, one tests positivity and every larger tag
tests negativity. Each answer is uniform in signed rational endpoints. -/
def CompactTests : Prop :=
  ∃ c : (ℕ × ℕ × QCode × QCode) →. ℕ, Partrec c ∧
    ∀ (a : Expr) (k : ℕ) (l r : QCode), (∀ x ∈ Icc (val l) (val r), a.Defined x) →
      ∃ y ∈ c (a.code,k,l,r), (y = 1 ↔ ∀ x ∈ Icc (val l) (val r),
        if k = 0 then a.eval x ≠ 0 else if k = 1 then 0 < a.eval x else a.eval x < 0)

namespace CompactTests

open Window Expr.Compiler

def rat (l : QCode) : Expr := .sub (ratio l.1 l.2.2) (ratio l.2.1 l.2.2)

theorem rat_eval (l : QCode) (x : ℝ) : (rat l).eval x = val l := by
  rw [rat, Expr.eval, ratio_eval, ratio_eval, ← sub_div]
  rfl

def arg (l r : QCode) : Expr :=
  let s := Expr.sin .var
  .add (rat l) (.mul (.sub (rat r) (rat l)) (.mul s s))

theorem arg_eval (l r : QCode) (x : ℝ) :
    (arg l r).eval x = path (val l) (val r) x := by
  simp only [arg,Expr.eval,rat_eval,path]

theorem arg_defined (l r : QCode) (x : ℝ) : (arg l r).Defined x := by
  have h (q : QCode) : (rat q).Defined x := ⟨ratio_defined _ _ _,ratio_defined _ _ _⟩
  exact ⟨h l,⟨⟨h r,h l⟩,⟨trivial,trivial⟩⟩⟩

theorem arg_mem {l r : QCode} (h : val l ≤ val r) (x : ℝ) :
    (arg l r).eval x ∈ Icc (val l) (val r) := by
  rw [arg_eval,← path_range h]
  exact mem_range_self _

theorem covered {l r : QCode} {x : ℝ} (hx : x ∈ Icc (val l) (val r)) :
    ∃ t ∈ Icc (0:ℝ) 2, (arg l r).eval t = x := by
  have h0 : path (val l) (val r) 0 = val l := by simp [path]
  have hπ : path (val l) (val r) (Real.pi/2) = val r := by simp [path]
  have hc : Continuous (path (val l) (val r)) := by unfold path; fun_prop
  have hx' : x ∈ Icc (path (val l) (val r) 0) (path (val l) (val r) (Real.pi/2)) := by rwa [h0,hπ]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by positivity) hc.continuousOn hx'
  exact ⟨t,⟨ht.1,ht.2.trans (by linarith [Real.pi_lt_four])⟩,by rw [arg_eval, he]⟩

def sign (a : Expr) (k : ℕ) :=
  if k = 0 then a.mul a else if k = 1 then a else Expr.sub (.nat 0) a

def formula (a : Expr) (k : ℕ) (l r : QCode) :=
  (if ltQ r l then Expr.nat 1 else sign a k).substitute (arg l r)

theorem formula_eval (a : Expr) (k : ℕ) {l r : QCode}
    (h : ¬ ltQ r l) (x : ℝ) :
    0 < (formula a k l r).eval x ↔
      let y := (arg l r).eval x
      if k = 0 then a.eval y ≠ 0 else if k = 1 then 0 < a.eval y else a.eval y < 0 := by
  rw [formula, ite_eq_right h, Expr.eval_substitute]
  unfold sign
  split_ifs
  · rw [Expr.eval,← pow_two,sq_pos_iff]
  · rfl
  · simp [Expr.eval]

theorem characterization (a : Expr) (k : ℕ) (l r : QCode)
    (ha : ∀ x ∈ Icc (val l) (val r), a.Defined x) :
    Grid.Restricted (formula a k l r) ∧
    ((∀ x, 0 < (formula a k l r).eval x) ↔
      ∀ x ∈ Icc (val l) (val r), if k = 0 then a.eval x ≠ 0
      else if k = 1 then 0 < a.eval x else a.eval x < 0) := by
  by_cases h : ltQ r l
  · have he (x : ℝ) : (formula a k l r).eval x = 1 := by
      simp [formula,h,Expr.eval_substitute,Expr.eval]
    refine ⟨⟨fun x => ?_, fun _ x => by rw [he]; norm_num⟩,?_⟩
    · rw [formula,ite_eq_left h]
      exact Expr.defined_substitute (arg_defined _ _ _) (by trivial)
    · simp [he,Icc_eq_empty_of_lt ((ltQ_iff _ _).mp h)]
  have ho : val l ≤ val r := le_of_not_gt (mt (ltQ_iff _ _).mpr h)
  have hs (x : ℝ) := arg_mem ho x
  refine ⟨⟨fun x => ?_,fun hp x => ?_⟩,⟨fun hp x hx => ?_,fun hp x => ?_⟩⟩
  · rw [formula,ite_eq_right h]
    apply Expr.defined_substitute (arg_defined _ _ _)
    have hd := ha _ (hs x)
    unfold sign
    split_ifs
    · exact ⟨hd,hd⟩
    · exact hd
    · exact ⟨trivial,hd⟩
  · obtain ⟨t,ht,he⟩ := covered (hs x)
    have hh := (formula_eval a k h t).mp (hp _ ht)
    rw [he] at hh
    exact (formula_eval a k h x).mpr hh
  · obtain ⟨t,ht,rfl⟩ := covered hx
    exact (formula_eval _ _ h t).mp (hp t)
  · exact (formula_eval _ _ h x).mpr (hp _ (hs x))

private theorem rat_pr : Primrec fun q => (rat q).code := by
  have a : Primrec (fun q : QCode => q.1) := .fst
  have b : Primrec (fun q : QCode => q.2.1) := Primrec.fst.comp .snd
  have d : Primrec (fun q : QCode => (Expr.nat (q.2.2+1)).code) :=
    (tag_pr 0).comp (Primrec.succ.comp (Primrec.snd.comp .snd))
  exact (bin_pr 3).comp ((bin_pr 5).comp ((tag_pr 0).comp a) d)
    ((bin_pr 5).comp ((tag_pr 0).comp b) d)

private abbrev Input := ℕ × ℕ × QCode × QCode

private def pairCodes (p : Input) : ℕ × ℕ :=
  let (a,k,l,r) := p
  (if ltQ r l then (Expr.nat 1).code else
      if k = 0 then bin 4 a a else if k = 1 then a else bin 3 (Expr.nat 0).code a,
    (arg l r).code)

private theorem pairCodes_pr : Primrec pairCodes := by
  have a : Primrec (fun p : Input => p.1) := .fst
  have k : Primrec (fun p : Input => p.2.1) := Primrec.fst.comp .snd
  have l : Primrec (fun p : Input => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have r : Primrec (fun p : Input => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have hs := Primrec.ite (ltQ_pr.comp r l) (.const (Expr.nat 1).code)
    (Primrec.ite (Primrec.eq.comp k (.const 0)) ((bin_pr 4).comp a a)
      (Primrec.ite (Primrec.eq.comp k (.const 1)) a ((bin_pr 3).comp (.const (Expr.nat 0).code) a)))
  have ht := (bin_pr 2).comp (rat_pr.comp l)
    ((bin_pr 4).comp ((bin_pr 3).comp (rat_pr.comp r) (rat_pr.comp l))
      (.const (Expr.mul (.sin .var) (.sin .var)).code))
  exact hs.pair ht

private def compile (p : Input) := substitutePartial (pairCodes p).1 (pairCodes p).2
private theorem compile_partrec : Partrec compile :=
  substitutePartial_partrec.comp (Primrec.fst.comp pairCodes_pr).to_comp
    (Primrec.snd.comp pairCodes_pr).to_comp

private theorem compile_code (a : Expr) (k : ℕ) (l r : QCode) :
    compile (a.code,k,l,r) = Part.some (formula a k l r).code := by
  have h : (pairCodes (a.code,k,l,r)).1 =
      (if ltQ r l then Expr.nat 1 else sign a k).code := by
    simp only [pairCodes,sign]
    split_ifs <;> rfl
  have hh : (pairCodes (a.code,k,l,r)).2 = (arg l r).code := by simp only [pairCodes]
  rw [compile,h,hh,substitutePartial_code,formula]

end CompactTests

theorem SimpleImplicitZeros.compactTests (h : SimpleImplicitZeros) : CompactTests := by
  obtain ⟨c,hc,hg⟩ := Grid.decision h
  have hr := CompactTests.compile_partrec.bind (g := fun _ n => c n)
    (hc.comp Computable.snd).to₂
  refine ⟨_,hr,fun a k l r ha => ?_⟩
  obtain ⟨ht,he⟩ := CompactTests.characterization a k l r ha
  obtain ⟨y,hy,hy'⟩ := hg _ ht
  rw [CompactTests.compile_code, Part.bind_some]
  exact ⟨y,hy,hy'.trans he⟩

/-- Lemma 3.3, conditional on the analytic certificate construction. -/
theorem ImplicitCertificates.compactTests (h : ImplicitCertificates) (sc : Schanuel) :
    CompactTests := (h.simpleImplicitZeros sc).compactTests

end Scalar

namespace Scalar.CompactTests

open Set Numeric

/-- The positive search needs only interval enclosures. It uses no exact
identity or transcendence theorem. -/
theorem accepts_re :
    ∃ p : (ℕ × ℕ × QCode × QCode) → Prop, REPred p ∧
      ∀ (a : Expr) (k : ℕ) (l r : QCode), (∀ x ∈ Icc (val l) (val r), a.Defined x) →
        (p (a.code,k,l,r) ↔ ∀ x ∈ Icc (val l) (val r),
          if k = 0 then a.eval x ≠ 0 else if k = 1 then 0 < a.eval x else a.eval x < 0) := by
  have h := exists_re (P := Grid.Pass) (PrimrecPred.computablePred Grid.pass_pr)
  let run := fun x : Input => (compile x).bind fun n =>
    Part.assert (∃ j, Grid.Pass n j) (fun _ => Part.some ())
  have hr : Partrec run := compile_partrec.bind ((Partrec.comp h Computable.snd).to₂)
  refine ⟨_,hr.dom_re,fun a k l r ha => ?_⟩
  obtain ⟨ht,he⟩ := characterization a k l r ha
  simp only [run,compile_code,Part.bind_some]
  simp only [Part.assert,Part.some,exists_const_iff,and_true,nonempty_prop]
  rw [← he]
  constructor
  · rintro ⟨n,hn⟩
    exact ht.2 (Grid.sound hn)
  · exact fun h => Grid.complete ht.1 (fun x _ => h x)

end Scalar.CompactTests
