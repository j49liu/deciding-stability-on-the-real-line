import Scalar.AnalyticProgram

/-!
# Correctness of the recursive queries

A call on a proper subexpression difference either terminates within
the current time bound and gives the right answer, or is deferred to
a later round. The same argument applies to each grouped identity.
-/

namespace Scalar.Recognition
open Scalar.Germ Scalar.Right Filter Nat.Partrec Nat.Partrec.Code
open scoped Topology Classical

def SolvesAt (c : Code) (x : ℕ) (P : Prop) := ∃ b ∈ c.eval x, b = 1 ↔ P

def BelowDepth (c : Code) (d : ℕ) :=
  ∀ a : Expr, depth a.multi < d → a.Regular → SolvesAt c a.code (Finite a)

variable {c g : Code} {d t x y : ℕ} {l s : Terms}

theorem SolvesAt.bounded {P : Prop} (h : SolvesAt c x P) :
    (∀ᶠ t in atTop, (evaln t c x).isSome = true) ∧
    ∀ t, (evaln t c x).isSome = true → (evaln t c x = some 1 ↔ P) := by
  obtain ⟨b,hb,he⟩ := h
  constructor
  · obtain ⟨k,hk⟩ := evaln_complete.mp hb
    filter_upwards [eventually_ge_atTop k] with t ht
    rw [Option.mem_def.mp (evaln_mono ht hk)]
    rfl
  · intro t ht
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp ht
    have hvb := Part.mem_unique (evaln_sound (Option.mem_def.mpr hv)) hb
    rw [hv,hvb,Option.some.injEq,he]

theorem query_spec (ih : BelowDepth c d) (hx : Short d x) (hy : Short d y) :
    (∀ᶠ t in atTop, (query c t x y).isSome = true) ∧
    ∀ t, (query c t x y).isSome = true →
      (query c t x y = some 1 ↔ Finite ((Germ.read x).sub (Germ.read y))) := by
  by_cases hn : x = y
  · subst y
    have h : Finite ((Germ.read x).sub (Germ.read x)) :=
      ⟨_,analyticAt_const (v := 0),.of_forall fun _ ↦ sub_self _⟩
    simp [query,h]
  have hm := ih _ (hx.diff_lt hy hn) (diff_regular hx.regular hy.regular)
  rw [show ((Germ.read x).sub (Germ.read y)).code = minus x y from by
    rw [Expr.code,hx.code,hy.code]; rfl] at hm
  simp only [query,ite_eq_right hn]
  exact hm.bounded

theorem ready_eventually (ih : BelowDepth c d) (hs : ∀ u ∈ s, GoodAtom d u) :
    ∀ᶠ t in atTop, ready c t s = true := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true]
  apply (eventually_all_finite s.finite_toSet).mpr
  intro u hu
  apply (eventually_all_finite s.finite_toSet).mpr
  intro v hv
  exact (query_spec ih (hs u hu).1 (hs v hv).1).1.and
    (query_spec ih (hs u hu).2 (hs v hv).2).1

theorem agree_spec (ih : BelowDepth c d) (hs : ∀ u ∈ s, GoodAtom d u)
    (h : ready c t s = true) {u r : Germ.Atom} (hu : u ∈ s) (hr : r ∈ s) :
    agree c t u r = decide (Projection.same exponent r u) := by
  simp only [ready,List.all_eq_true,compared,Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h u hu r hr
  apply Bool.eq_iff_iff.mpr
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq,same_iff (hs u hu) (hs r hr)]
  exact and_congr ((query_spec ih (hs u hu).1 (hs r hr).1).2 t h₁)
    ((query_spec ih (hs u hu).2 (hs r hr).2).2 t h₂)

noncomputable def groupInputs (x : ℕ) (l s : Terms) (r : Germ.Atom) :=
  groupCode x (Projection.group exponent r l) (Projection.group exponent r s)

theorem queryCode_eq (ih : BelowDepth c d) (hs : ∀ u ∈ l ++ s, GoodAtom d u)
    (h : ready c t (l ++ s) = true) {r : Germ.Atom} (hr : r ∈ s) :
    queryCode c t x l s r = groupInputs x l s r := by
  have he := fun {u} (hu : u ∈ l ++ s) ↦
    agree_spec ih hs h hu (List.mem_append_right _ hr)
  unfold queryCode groupInputs Projection.group
  exact congrArg₂ (groupCode x)
    (List.filter_congr fun _ hu ↦ he (List.mem_append_left _ hu))
    (List.filter_congr fun _ hu ↦ he (List.mem_append_right _ hu))

variable {a : Expr}

theorem check_real (hg : Presentation.GermMachine g)
    {f : ℝ → ℝ} (h : Codes x f) : SolvesAt g x (∀ᶠ t in U, f t = 0) := by
  obtain ⟨a,rfl,ha,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := hg a 1 (ha 1 one_ne_zero)
  refine ⟨b,hb,?_⟩
  constructor
  · intro h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨v,hv,hv'⟩ := hg a t (ha t (show 0 < t from ht).ne')
    rw [← he]
    exact (hv'.mp ((Part.mem_unique hv hb).trans h1)).self_of_nhds
  · intro h0
    obtain ⟨r,hr,hs⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
      ((eventually_nhdsWithin_iff.mp h0).eventually_nhds.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨v,hv,hv'⟩ := hg a r (ha r (show 0 < r from hr).ne')
    refine (Part.mem_unique hb hv).trans (hv'.mpr ?_)
    filter_upwards [hs,isOpen_Ioi.mem_nhds hr] with t ht ht'
    rw [he]
    exact ht ht'

theorem check_complex (hg : Presentation.GermMachine g)
    {f : ℝ → ℂ} {p : PairCode} (h : ComplexCodes p f) :
    (∀ᶠ t in atTop, queried g t p = true) ∧
    ∀ t, queried g t p = true → (passed g t p = true ↔ ∀ᶠ x in U, f x = 0) := by
  obtain ⟨hr,hr'⟩ := (check_real hg h.1).bounded
  obtain ⟨hi,hi'⟩ := (check_real hg h.2).bounded
  simp only [queried,passed,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨hr.and hi,fun t hq ↦ ?_⟩
  rw [hr' t hq.1,hi' t hq.2]
  constructor
  · rintro ⟨h,k⟩
    filter_upwards [h,k] with x hx hy
    exact Complex.ext hx hy
  · intro h
    exact ⟨h.mono fun _ hx ↦ by simp [hx],h.mono fun _ hx ↦ by simp [hx]⟩

theorem group_checks (hg : Presentation.GermMachine g) (ha : a.Regular)
    (hs : ∀ u ∈ l ++ s, GoodAtom d u) (r : Germ.Atom) :
    (∀ᶠ t in atTop, queried g t (groupInputs a.code l s r) = true) ∧
    ∀ t, queried g t (groupInputs a.code l s r) = true →
      (passed g t (groupInputs a.code l s r) = true ↔
        sum (Projection.group exponent r l) = j (elt ha) * sum (Projection.group exponent r s)) := by
  have hl : ∀ u ∈ Projection.group exponent r l, GoodAtom d u :=
    fun _ hu ↦ hs _ (List.mem_append_left _ (List.mem_filter.mp hu).1)
  have hr : ∀ u ∈ Projection.group exponent r s, GoodAtom d u :=
    fun _ hu ↦ hs _ (List.mem_append_right _ (List.mem_filter.mp hu).1)
  simpa only [field_test ha hl hr,groupInputs,sub_eq_zero] using check_complex hg (group_sound ha hl hr)

theorem checks_eventually (hg : Presentation.GermMachine g) (ha : a.Regular)
    (ih : BelowDepth c d) (hs : ∀ u ∈ l ++ s, GoodAtom d u) :
    ∀ᶠ t in atTop, (ready c t (l ++ s) &&
      s.all (fun r ↦ queried g t (queryCode c t a.code l s r))) = true := by
  have hq : ∀ᶠ t in atTop, ∀ r ∈ s, queried g t (groupInputs a.code l s r) = true :=
    (eventually_all_finite s.finite_toSet).mpr fun r _ ↦ (group_checks hg ha hs r).1
  filter_upwards [ready_eventually ih hs,hq] with t hr ht
  simp only [Bool.and_eq_true,List.all_eq_true]
  refine ⟨hr,fun r h ↦ ?_⟩
  rw [queryCode_eq ih hs hr h]
  exact ht _ h

theorem all_iff (hg : Presentation.GermMachine g) (ha : a.Regular)
    (ih : BelowDepth c (depth a.multi)) (t : ℕ) :
    let l := (Germ.expand a.multi).1
    let s := (Germ.expand a.multi).2
    (ready c t (l ++ s) &&
      s.all (fun r ↦ queried g t (queryCode c t a.code l s r))) = true →
    (s.all (fun r ↦ passed g t (queryCode c t a.code l s r)) = true ↔ InBase a) := by
  intro l s ht
  simp only [Bool.and_eq_true,List.all_eq_true] at ht
  refine Iff.trans ?_ (base_test ha).symm
  rw [List.all_eq_true]
  have hs := expand_good ha
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  have he := queryCode_eq (x := a.code) ih hs ht.1 hr
  have hq := ht.2 r hr
  rw [he] at hq ⊢
  exact (group_checks hg ha hs r).2 t hq

end Scalar.Recognition
