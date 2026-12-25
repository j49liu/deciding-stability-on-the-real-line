import Scalar.BasinFinite
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Simple equilibria and the bounded basin

A sink with a bounded basin has a competing equilibrium on each side.
With four equilibria in total, a strict inward sample followed by an
outward sample must bracket the first equilibrium on that side. We
search for these signs using rational enclosures alone.
-/

namespace Scalar

open Set Numeric Endpoint Denumerable
open scoped ContDiff Topology

/-- Bound on the total number of distinct equilibria, including the origin. -/
def FourSink (a : Expr) : Prop :=
  BoundedSink a ∧ (∀ x, a.field x = 0 → deriv a.field x ≠ 0) ∧
    ∃ s : Finset ℝ, s.card ≤ 4 ∧ ∀ x, a.field x = 0 → x ∈ s

namespace FourSink

variable {a : Expr}

/-- The outward velocity in coordinates measured from the origin. -/
private noncomputable def drift (a : Expr) (d : ℕ) :=
  if d = 0 then a.field else reflectField a.field

private theorem side (ha : FourSink a) (d : ℕ) :
    LocallyLipschitz (drift a d) ∧ drift a d 0 = 0 ∧ LS (drift a d) ∧
    (∀ t, 0 < t → (t ∈ Basin (drift a d) ↔ t < sideRadius a.field d)) ∧
    (∀ t, drift a d t = 0 → deriv (drift a d) t ≠ 0) := by
  have hf := (ha.1.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have h := (ha.1.sideRadius_spec d).2
  by_cases hd : d = 0
  · simp only [drift,sidePoint,hd,ite_true] at h ⊢
    exact ⟨hf,a.field_zero,ha.1.2.1.1,h,ha.2.1⟩
  simp only [drift,sidePoint,hd,ite_false] at h ⊢
  refine ⟨locallyLipschitz_reflectField hf,by simp [reflectField,a.field_zero],
    ha.1.2.1.1.reflect,fun t ht => ?_,fun t ht => ?_⟩
  · simpa using (mem_basin_reflect_iff (f := a.field) (x := -t)).trans (h t ht)
  · have hp := ha.2.1 (-t) (by simpa [reflectField] using ht)
    have hder := ((differentiableAt_of_deriv_ne_zero hp).hasDerivAt.comp t
      (hasDerivAt_neg t)).neg
    change deriv (-(a.field ∘ Neg.neg)) t ≠ 0
    rw [hder.deriv]
    simpa using hp

private theorem first_zero (ha : FourSink a) (d : ℕ) :
    drift a d (sideRadius a.field d) = 0 ∧
    ∀ t, 0 < t → t < sideRadius a.field d → drift a d t < 0 := by
  obtain ⟨hf,h0,hls,hside,_⟩ := side ha d
  have hp := (ha.1.sideRadius_spec d).1
  have hneg (t : ℝ) (ht : 0 < t) (hr : t < sideRadius a.field d) :=
    (mem_basin_iff_pos hf h0 ht).mp ((hside t ht).mpr hr) t ht le_rfl
  refine ⟨?_,hneg⟩
  by_contra hn
  apply lt_irrefl (sideRadius a.field d)
  apply (hside _ hp).mp
  apply (mem_basin_iff_no_zero_pos hf h0 hls hp).mpr
  intro y hy h
  rcases h.eq_or_lt with rfl|hlt
  · exact hn
  · exact (hneg _ hy hlt).ne

/-- A simple endpoint cannot be a local maximum of the velocity. -/
private theorem outward (ha : FourSink a) (d : ℕ) {b : ℝ}
    (hb : sideRadius a.field d < b) :
    ∃ x ∈ Ioo (sideRadius a.field d) b, 0 < drift a d x := by
  obtain ⟨hz,hneg⟩ := first_zero ha d
  have hp := (ha.1.sideRadius_spec d).1
  by_contra! hn
  apply (side ha d).2.2.2.2 _ hz
  apply IsLocalMax.deriv_eq_zero
  filter_upwards [Ioo_mem_nhds hp hb] with x hx
  change drift a d x ≤ drift a d (sideRadius a.field d)
  rcases lt_trichotomy x (sideRadius a.field d) with h|h|h
  · exact (hneg x hx.1 h).le.trans_eq hz.symm
  · exact h ▸ le_rfl
  · exact (hn x ⟨h,hx.2⟩).trans_eq hz.symm

private theorem excludes_five (ha : FourSink a) {v w x y z : ℝ}
    (h₁ : v < w) (h₂ : w < x) (h₃ : x < y) (h₄ : y < z)
    (hv : a.field v = 0) (hw : a.field w = 0) (hx : a.field x = 0)
    (hy : a.field y = 0) (hz : a.field z = 0) : False := by
  classical
  obtain ⟨s,hc,hs⟩ := ha.2.2
  have ht : ({v,w,x,y,z} : Finset ℝ) ⊆ s := by
    simp [Finset.insert_subset_iff,hs _ hv,hs _ hw,hs _ hx,hs _ hy,hs _ hz]
  have hk : ({v,w,x,y,z} : Finset ℝ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp <;> grind
  have := (Finset.card_le_card ht).trans hc
  omega

private theorem excludes_three (ha : FourSink a) (d : ℕ) {x y z : ℝ}
    (h₁ : 0 < x) (h₂ : x < y) (h₃ : y < z)
    (hx : drift a d x = 0) (hy : drift a d y = 0) (hz : drift a d z = 0) :
    False := by
  by_cases hd : d = 0
  · simp only [drift,hd,ite_true] at hx hy hz
    exact excludes_five ha (neg_neg_of_pos (ha.1.sideRadius_spec 1).1) h₁ h₂ h₃
      (by simpa [drift,reflectField] using (first_zero ha 1).1) a.field_zero hx hy hz
  simp only [drift,hd,ite_false,reflectField,neg_eq_zero] at hx hy hz
  exact excludes_five ha (neg_lt_neg h₃) (neg_lt_neg h₂) (neg_neg_of_pos h₁)
    (ha.1.sideRadius_spec 0).1 hz hy hx a.field_zero (first_zero ha 0).1

private theorem brackets_first (ha : FourSink a) (d : ℕ) {l u : ℝ}
    (hl : 0 < l) (hlu : l < u) (hin : drift a d l < 0) (hout : 0 < drift a d u) :
    l < sideRadius a.field d ∧ sideRadius a.field d < u := by
  obtain ⟨hz,hneg⟩ := first_zero ha d
  have hf := (side ha d).1.continuous
  constructor
  · by_contra! hle
    have hlt := hle.lt_of_ne (fun h => hin.ne (h ▸ hz))
    obtain ⟨s,⟨hrs,hsl⟩,hs⟩ := outward ha d hlt
    obtain ⟨y,⟨hsy,hyl⟩,hy⟩ := intermediate_value_Ioo' hsl.le hf.continuousOn
      (show (0:ℝ) ∈ Ioo _ _ from ⟨hin,hs⟩)
    obtain ⟨z,⟨hlz,_⟩,hz'⟩ := intermediate_value_Ioo hlu.le hf.continuousOn
      (show (0:ℝ) ∈ Ioo _ _ from ⟨hin,hout⟩)
    exact excludes_three ha d (ha.1.sideRadius_spec d).1 (hrs.trans hsy)
      (hyl.trans hlz) hz hy hz'
  · by_contra! hle
    rcases hle.eq_or_lt with h|h
    · exact hout.ne' (h.symm ▸ hz)
    · exact hout.not_ge (hneg u (hl.trans hlu) h).le

/-- A strict outward sign can be witnessed at a rational radius. -/
private theorem outward_rational (ha : FourSink a) (d : ℕ) {b : ℝ}
    (hb : sideRadius a.field d < b) :
    ∃ u : QCode, sideRadius a.field d < val u ∧ val u < b ∧ 0 < drift a d (val u) := by
  obtain ⟨x,hx,hpos⟩ := outward ha d hb
  have hop : IsOpen (Ioo (sideRadius a.field d) b ∩ {t | 0 < drift a d t}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const (side ha d).1.continuous)
  obtain ⟨l,r,hlr,hsub⟩ := hop.exists_Ioo_subset ⟨x,hx,hpos⟩
  obtain ⟨u,hl,hr⟩ := BasinEnumeration.rational_between hlr
  obtain ⟨⟨hR,hb⟩,hp⟩ := hsub (show val u ∈ Ioo l r from ⟨hl,hr⟩)
  exact ⟨u,hR,hb,hp⟩

private theorem dyadic_strict {R : ℝ} (hR : 0 < R) (p : ℕ) :
    ∃ n, dyadic n p - 1 / 2^p < R ∧ R < dyadic n p + 1 / 2^p := by
  obtain ⟨n,hn,hmin,_⟩ := exists_least_grid hR p
  refine ⟨n,?_,lt_of_le_of_lt hn (lt_add_of_pos_right _ (by positivity))⟩
  cases n with
  | zero => simpa [dyadic] using hR
  | succ n =>
    rw [dyadic, add_div, add_sub_cancel_right]
    simpa [dyadic] using hmin n (by omega)

private abbrev Input := ℕ × ℕ × ℕ
private abbrev Witness := ℕ × QCode × QCode × ℕ × ℕ

private def dyad (n p : ℕ) : QCode := (n+1,0,2^p-1)

private theorem dyad_val (n p : ℕ) : val (dyad n p) = dyadic n p := by
  simp only [dyad,val,Nat.cast_add,Nat.cast_zero,Nat.cast_one,sub_zero]
  exact dyadic_eq _ _

private theorem eps_val (p : ℕ) : val (dyad 0 p) = 1 / 2^p := by
  simp [dyad_val,dyadic]

/-- The witness records a dyadic approximation, a rational bracket, and
independent precisions for two certified strict sign tests. -/
private def candidate (t : Input) (w : Witness) : Prop :=
  let q := dyad w.1 t.2.2
  let ε := dyad 0 t.2.2
  let l := w.2.1
  let u := w.2.2.1
  let i := w.2.2.2.1
  let j := w.2.2.2.2
  ltQ (natQ 0) l ∧ ltQ l u ∧ ltQ (subQ q ε) l ∧ ltQ u (addQ q ε) ∧
    ((t.2.1 = 0 ∧ signTests.neg t.1 l i ∧ signTests.pos t.1 u j) ∨
     (t.2.1 ≠ 0 ∧ signTests.pos t.1 (negQ l) i ∧ signTests.neg t.1 (negQ u) j))

private theorem candidate_pr : PrimrecRel candidate := by
  have f : Primrec (fun z : Input × Witness => z.1.1) := Primrec.fst.comp .fst
  have d : Primrec (fun z : Input × Witness => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have p : Primrec (fun z : Input × Witness => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  have n : Primrec (fun z : Input × Witness => z.2.1) := Primrec.fst.comp .snd
  have l : Primrec (fun z : Input × Witness => z.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have r : Primrec (fun z : Input × Witness => z.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have u := Primrec.fst.comp r
  have i := Primrec.fst.comp (Primrec.snd.comp r)
  have j := Primrec.snd.comp (Primrec.snd.comp r)
  have hden := Primrec.nat_sub.comp (pow_two_primrec.comp p) (.const 1)
  have q := (Primrec.succ.comp n).pair ((Primrec.const 0).pair hden)
  have ε := (Primrec.const 1).pair ((Primrec.const 0).pair hden)
  have right := (Primrec.eq.comp d (.const 0)).and
    ((signTests.primNeg.comp (f.pair (l.pair i))).and
      (signTests.primPos.comp (f.pair (u.pair j))))
  have left := (Primrec.eq.comp d (.const 0)).not.and
    ((signTests.primPos.comp (f.pair ((negQ_pr.comp l).pair i))).and
      (signTests.primNeg.comp (f.pair ((negQ_pr.comp u).pair j))))
  exact (ltQ_pr.comp (.const (natQ 0)) l).and ((ltQ_pr.comp l u).and
    ((ltQ_pr.comp (subQ_pr.comp q ε) l).and
      ((ltQ_pr.comp u (addQ_pr.comp q ε)).and (right.or left))))

private theorem signs (ha : FourSink a) (d : ℕ) {l u : QCode}
    (hl : 0 < val l) (hu : 0 < val u) :
    (∃ i j,
      (d = 0 ∧ signTests.neg a.code l i ∧ signTests.pos a.code u j) ∨
      (d ≠ 0 ∧ signTests.pos a.code (negQ l) i ∧ signTests.neg a.code (negQ u) j)) ↔
      drift a d (val l) < 0 ∧ 0 < drift a d (val u) := by
  by_cases hd : d = 0
  · simp only [hd,ne_eq,not_true_eq_false,false_and,or_false,true_and,drift,ite_true,
      Expr.field,hl.ne',hu.ne',ite_false]
    simp only [exists_and_left,exists_and_right,signTests.neg_iff,signTests.pos_iff]
    simp [ha.1.1.1 _ hl.ne',ha.1.1.1 _ hu.ne']
  · simp only [hd,ne_eq,not_false_eq_true,false_and,false_or,true_and,drift,ite_false,
      reflectField,Expr.field,neg_lt_zero,neg_pos,neg_eq_zero,hl.ne',hu.ne']
    simp only [exists_and_left,exists_and_right,signTests.pos_iff,signTests.neg_iff]
    simp [ha.1.1.1 _ (neg_ne_zero.mpr hl.ne'),ha.1.1.1 _ (neg_ne_zero.mpr hu.ne')]

private theorem candidate_exists (ha : FourSink a) (d p : ℕ) :
    ∃ w, candidate (a.code,d,p) w := by
  have hR := (ha.1.sideRadius_spec d).1
  obtain ⟨n,hlo,hhi⟩ := dyadic_strict hR p
  obtain ⟨l,hmin,hlr⟩ := BasinEnumeration.rational_between (max_lt hR hlo)
  obtain ⟨hl,hq⟩ := max_lt_iff.mp hmin
  obtain ⟨u,hru,hu,hout⟩ := outward_rational ha d hhi
  obtain ⟨i,j,hij⟩ := (signs ha d hl (hR.trans hru)).mpr
    ⟨(first_zero ha d).2 _ hl hlr,hout⟩
  refine ⟨(n,l,u,i,j),?_,?_,?_,?_,hij⟩
  · simpa [ltQ_iff] using hl
  · exact (ltQ_iff _ _).mpr (hlr.trans hru)
  · simpa [ltQ_iff,eps_val,dyad_val,dyadic] using hq
  · simpa [ltQ_iff,eps_val,dyad_val,dyadic] using hu

private theorem candidate_sound (ha : FourSink a) (d p : ℕ) (w : Witness)
    (hw : candidate (a.code,d,p) w) :
    (0 < val w.2.1 ∧ val w.2.1 < sideRadius a.field d) ∧
    |dyadic w.1 p - sideRadius a.field d| ≤ 1 / 2^p := by
  rcases hw with ⟨h₁,h₂,h₃,h₄,hs⟩
  have hl : 0 < val w.2.1 := by simpa [ltQ_iff] using h₁
  have hlu : val w.2.1 < val w.2.2.1 := (ltQ_iff _ _).mp h₂
  have hlo : dyadic w.1 p - 1 / 2^p < val w.2.1 := by
    simpa [ltQ_iff,eps_val,dyad_val,dyadic] using h₃
  have hhi : val w.2.2.1 < dyadic w.1 p + 1 / 2^p := by
    simpa [ltQ_iff,eps_val,dyad_val,dyadic] using h₄
  obtain ⟨hin,hout⟩ := (signs ha d hl (hl.trans hlu)).mp ⟨_,_,hs⟩
  obtain ⟨hlr,hru⟩ := brackets_first ha d hl hlu hin hout
  exact ⟨⟨hl,hlr⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem search :
    ∃ c : Input →. Witness, Partrec c ∧ ∀ a : Expr, FourSink a → ∀ d p,
      ∃ w ∈ c (a.code,d,p),
        (0 < val w.2.1 ∧ val w.2.1 < sideRadius a.field d) ∧
        |dyadic w.1 p - sideRadius a.field d| ≤ 1 / 2^p := by
  let T (t : Input) (n : ℕ) := candidate t (ofNat Witness n)
  have ht : PrimrecRel T := candidate_pr.comp .fst ((Primrec.ofNat Witness).comp .snd)
  obtain ⟨c,hc,hfind⟩ := find_witness ht
  refine ⟨_,hc.map ((Primrec.ofNat Witness).comp .snd).to₂.to_comp,fun a ha d p => ?_⟩
  obtain ⟨w,hw⟩ := candidate_exists ha d p
  obtain ⟨n,hn,hv⟩ := hfind (a.code,d,p) ⟨Encodable.encode w,by simpa only [T,ofNat_encode]⟩
  exact ⟨ofNat Witness n, (Part.mem_map_iff _).mpr ⟨n,hn,rfl⟩,
    candidate_sound ha d p _ hv⟩

/-- Compute either endpoint by a strict two-sided bracket at the requested precision. -/
theorem endpoints : EndpointRoutine FourSink := by
  obtain ⟨c,hc,h⟩ := search
  refine ⟨_,hc.map (Primrec.fst.comp .snd).to₂.to_comp,fun a ha d _ p => ?_⟩
  obtain ⟨w,hw,_,he⟩ := h a ha d p
  exact ⟨w.1,(Part.mem_map_iff _).mpr ⟨w,hw,rfl⟩,he⟩

private def lower (r l : Witness) :=
  if ltQ r.2.1 l.2.1 then r.2.1 else l.2.1

private theorem lower_pr : Primrec₂ lower := by
  have f : Primrec (fun w : Witness => w.2.1) := Primrec.fst.comp .snd
  exact (Primrec.ite (ltQ_pr.comp (f.comp .fst) (f.comp .snd))
    (f.comp .fst) (f.comp .snd)).to₂

/-- Take the smaller of the two positive inner samples. -/
theorem inner : InnerRoutine FourSink := by
  obtain ⟨c,hc,h⟩ := search
  have hroutine := hc.comp ((Computable.id (α := ℕ)).pair (.const (0,0)))
  have hlroutine := hc.comp ((Computable.fst (α := ℕ) (β := Witness)).pair (.const (1,0)))
  have routine := hroutine.bind (hlroutine.map (lower_pr.comp (Primrec.snd.comp .fst) .snd).to₂.to_comp).to₂
  refine ⟨_,routine,fun a ha => ?_⟩
  obtain ⟨r,hr,⟨hrp,hrr⟩,_⟩ := h a ha 0 0
  obtain ⟨l,hl,⟨hlp,hlr⟩,_⟩ := h a ha 1 0
  refine ⟨lower r l,Part.mem_bind_iff.mpr ⟨r,hr,(Part.mem_map_iff _).mpr ⟨l,hl,rfl⟩⟩,?_⟩
  have he : val (lower r l) = min (val r.2.1) (val l.2.1) := by
    simp only [lower,ltQ_iff]
    split <;> rename_i he
    · exact (min_eq_left he.le).symm
    · exact (min_eq_right (le_of_not_gt he)).symm
  change InnerRadius a (val (lower r l))
  rw [he]
  refine ⟨lt_min hrp hlp,fun x hx => ?_⟩
  rcases lt_trichotomy x 0 with hn|hz|hp
  · have hlt := neg_lt_neg hx.1
    rw [neg_neg] at hlt
    have hm := ((ha.1.sideRadius_spec 1).2 _ (neg_pos.mpr hn)).mpr
      ((hlt.trans_le (min_le_right _ _)).trans hlr)
    simpa [sidePoint] using hm
  · rw [hz]
    exact zero_mem_basin ((ha.1.1.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz)
      a.field_zero
  · exact ((ha.1.sideRadius_spec 0).2 _ hp).mpr
      ((hx.2.trans_le (min_le_left _ _)).trans hrr)

end FourSink
end Scalar
