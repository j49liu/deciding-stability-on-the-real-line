import Scalar.BasinFinite

/-!
# Individual computability of an isolated equilibrium

A fixed isolating interval provides nonuniform data. At every precision
one can find a narrow rational gap by verifying nonvanishing on the
compact pieces outside it. No equality test is used.
-/

namespace Scalar

open Set Numeric Denumerable Filter
open scoped Topology ContDiff

def ComputableReal (x : ℝ) : Prop :=
  ∃ q : ℕ → QCode, Computable q ∧ ∀ n, |val (q n) - x| ≤ 1 / (2:ℝ)^n

namespace ComputableReal

private def eps (n : ℕ) : QCode := (1,0,2^n-1)
private theorem eps_pr : Primrec eps :=
  (Primrec.const 1).pair ((Primrec.const 0).pair (Primrec.nat_sub.comp Endpoint.pow_two_primrec
    (.const 1)))

private theorem eps_val (n : ℕ) : val (eps n) = 1 / (2:ℝ)^n := by
  simp [val,eps,Nat.cast_sub (by exact Nat.two_pow_pos _ : 1 ≤ 2^n)]

private abbrev Search := ℕ × ℕ × QCode × QCode → ℕ
private abbrev W := QCode × ℕ

private def condition (B : Search) (a : ℕ) (l r : QCode) (n : ℕ) (w : W) : Prop :=
  ltQ w.1 r ∧ ltQ l (addQ w.1 (eps n)) ∧
    Machine.BoundedTrace (B (a,0,l,w.1)) w.2 ∧
    Machine.BoundedTrace (B (a,0,addQ w.1 (eps n),r)) w.2

private theorem condition_pr {B : Search} (hB : Primrec B) (a : ℕ) (l r : QCode) :
    PrimrecRel (condition B a l r) := by
  have u : Primrec (fun p : ℕ × W => p.2.1) := Primrec.fst.comp .snd
  have k : Primrec (fun p : ℕ × W => p.2.2) := Primrec.snd.comp .snd
  have v := addQ_pr.comp u (eps_pr.comp .fst)
  have hleft := hB.comp ((Primrec.const a).pair ((Primrec.const 0).pair ((Primrec.const l).pair u)))
  have hright := hB.comp ((Primrec.const a).pair ((Primrec.const 0).pair (v.pair (.const r))))
  exact (ltQ_pr.comp u (.const r)).and ((ltQ_pr.comp (.const l) v).and
    ((Machine.boundedTrace_primrecRel.comp hleft k).and
      (Machine.boundedTrace_primrecRel.comp hright k)))

theorem isolated_zero {a : Expr} {l r : QCode} {x : ℝ}
    (hx : x ∈ Icc (val l) (val r)) (hz : a.eval x = 0)
    (hd : ∀ t ∈ Icc (val l) (val r), a.Defined t)
    (hu : ∀ t ∈ Icc (val l) (val r), a.eval t = 0 → t = x) :
    ComputableReal x := by
  obtain ⟨p,hp,he⟩ := CompactTests.accepts_re
  obtain ⟨B,hB,hb⟩ := bounded_matrix hp
  let T (n j : ℕ) := condition B a.code l r n (ofNat W j)
  have ht : PrimrecRel T :=
    (condition_pr hB a.code l r).comp .fst ((Primrec.ofNat W).comp .snd)
  obtain ⟨c,hc,hc'⟩ := find_witness ht
  have test (v w : QCode) (h : Icc (val v) (val w) ⊆ Icc (val l) (val r)) :
      Machine.Predicate (B (a.code,0,v,w)) ↔ ∀ t ∈ Icc (val v) (val w), a.eval t ≠ 0 := by
    rw [← hb,he _ _ _ _ (fun _ h' => hd _ (h h'))]
    simp
  have search (n : ℕ) : ∃ j, T n j := by
    have hε : 0 < val (eps n) := by rw [eps_val]; positivity
    obtain ⟨q,hlo,hhi⟩ := BasinEnumeration.rational_between (show x - val (eps n) < x by linarith)
    have hhi' : x < val (addQ q (eps n)) := by rw [add_val]; linarith
    have hl : Icc (val l) (val q) ⊆ Icc (val l) (val r) :=
      Icc_subset_Icc le_rfl (hhi.le.trans hx.2)
    have hr : Icc (val (addQ q (eps n))) (val r) ⊆ Icc (val l) (val r) :=
      Icc_subset_Icc (hx.1.trans hhi'.le) le_rfl
    obtain ⟨i,hi⟩ := (Machine.predicate_iff_exists_bound _).mp
      ((test _ _ hl).mpr fun t h ht => (h.2.trans_lt hhi).ne (hu t (hl h) ht))
    obtain ⟨j,hj⟩ := (Machine.predicate_iff_exists_bound _).mp
      ((test _ _ hr).mpr fun t h ht => (hhi'.trans_le h.1).ne' (hu t (hr h) ht))
    refine ⟨Encodable.encode (q,max i j),?_⟩
    simp only [T,ofNat_encode]
    exact ⟨(ltQ_iff _ _).mpr (hhi.trans_le hx.2),(ltQ_iff _ _).mpr (hx.1.trans_lt hhi'),
      Machine.boundedTrace_mono (le_max_left _ _) hi,
      Machine.boundedTrace_mono (le_max_right _ _) hj⟩
  choose f hf hv using fun n => hc' n (search n)
  have hcf := hc.of_eq_tot hf
  refine ⟨_,((Primrec.fst.comp (Primrec.ofNat W)).to_comp.comp hcf),fun n => ?_⟩
  let w := ofNat W (f n)
  have hw : condition B a.code l r n w := hv n
  change |val w.1 - x| ≤ _
  have h₁ : val w.1 < x := by
    by_contra! h
    have hl : Icc (val l) (val w.1) ⊆ Icc (val l) (val r) :=
      Icc_subset_Icc le_rfl ((ltQ_iff _ _).mp hw.1).le
    exact (test _ _ hl).mp (Machine.boundedTrace_sound hw.2.2.1) x ⟨hx.1,h⟩ hz
  have h₂ : x < val (addQ w.1 (eps n)) := by
    by_contra! h
    have hr : Icc (val (addQ w.1 (eps n))) (val r) ⊆ Icc (val l) (val r) :=
      Icc_subset_Icc ((ltQ_iff _ _).mp hw.2.1).le le_rfl
    exact (test _ _ hr).mp (Machine.boundedTrace_sound hw.2.2.2) x ⟨h,hx.2⟩ hz
  rw [add_val,eps_val] at h₂
  rw [abs_of_neg (sub_neg.mpr h₁)]
  linarith

/-- The interior of the right basin contains no competing equilibria,
so its finite boundary is an isolated analytic zero. -/
theorem right {a : Expr} {R : ℝ} (ha : a.Valid) (hs : LAS a.field) (hR : 0 < R)
    (h : ∀ t : ℝ, 0 < t → (t ∈ Basin a.field ↔ t < R)) :
    ComputableReal R := by
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hn (t : ℝ) (ht : 0 < t) (hu : t < R) : a.eval t ≠ 0 := by
    have hv := (mem_basin_iff_pos hf a.field_zero ht).mp ((h t ht).mpr hu) t ht le_rfl
    simpa only [Expr.field,ite_eq_right ht.ne'] using hv.ne
  have hz : a.eval R = 0 := by
    by_contra hi
    apply lt_irrefl R
    apply (h R hR).mp
    apply (mem_basin_iff_no_zero_pos hf a.field_zero hs.1 hR).mpr
    intro t ht ht'
    rw [Expr.field,ite_eq_right ht.ne']
    rcases ht'.eq_or_lt with rfl|hu
    · exact hi
    exact hn _ ht hu
  have hu : ∀ᶠ t in 𝓝[≠] R, a.eval t ≠ 0 := by
    rcases (Expr.analyticAt_eval (ha.1 R hR.ne')).eventually_eq_zero_or_eventually_ne_zero
      with he|he
    · obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp he
      obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hR (show R - ε < R by linarith))
      obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
      exact (hn t ht₁ ht' (hb (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith))).elim
    exact he
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu)
  obtain ⟨l,hl,hl'⟩ := BasinEnumeration.rational_between
    (max_lt hR (show R - ε < R by linarith))
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
  obtain ⟨r,hr,hr'⟩ := BasinEnumeration.rational_between (show R < R+ε by linarith)
  refine isolated_zero (l := l) (r := r) ⟨hl'.le,hr.le⟩ hz
    (fun t ht => ha.1 t (hl₁.trans_le ht.1).ne') ?_
  intro t ht hzero
  by_contra hneq
  apply hb (y := t) _ (mem_compl_singleton_iff.mpr hneq) hzero
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [ht.1,ht.2]

end ComputableReal

theorem BasinGap.individual {a : ℕ → Expr} {R : ℕ → ℝ}
    (h : BasinGap (fun e => (a e).field) R) (ha : ∀ e, (a e).Valid) (e : ℕ) :
    ComputableReal (R e) := by
  apply ComputableReal.right (ha e) (h.las e) (h.pos e)
  intro t ht
  have hn : -R e < t := by linarith [h.pos e]
  simp [h.basin e,hn]

end Scalar
