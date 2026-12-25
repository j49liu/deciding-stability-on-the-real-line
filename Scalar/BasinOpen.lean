import Scalar.BasinRadius
import Scalar.AnalyticRadius

/-!
# Effective openness is equivalent to a uniform inner-radius routine

The enumeration consists of codes for pairs of rationals. Its union
is required to equal the basin on the promised domain.
-/

namespace Scalar

open Set Numeric Denumerable
open scoped ContDiff

def BasinEnumeration (D : Expr → Prop) : Prop :=
  ∃ p : (ℕ × QCode × QCode) → Prop, REPred p ∧ ∀ a : Expr, D a → ∀ x : ℝ,
    (x ∈ Basin a.field ↔ ∃ l r, p (a.code,l,r) ∧ x ∈ Ioo (val l) (val r))

namespace BasinEnumeration

theorem rational_between {x y : ℝ} (h : x < y) : ∃ q : QCode, x < val q ∧ val q < y := by
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn h
  let q := (a.num.toNat,(-a.num).toNat,a.den-1)
  have hq : val q = (a:ℝ) := by
    have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg a.num)
    push_cast at he
    rw [Rat.cast_def]
    simp only [val,q,he,Nat.cast_pred a.den_pos,sub_add_cancel]
  exact ⟨q,hq.symm ▸ ha,hq.symm ▸ hb⟩

theorem intervals {a : Expr} (ha : a.Valid) (hs : LAS a.field) (x : ℝ) :
    x ∈ Basin a.field ↔ ∃ l r, (val l ∈ Basin a.field ∧ val r ∈ Basin a.field) ∧
      x ∈ Ioo (val l) (val r) := by
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hv (x : ℝ) := mem_basin_iff_radii (x := x) hf a.field_zero hs
  constructor
  · intro hx
    have ho : IsOpen (Basin a.field) := by
      have he : Basin a.field = {t : ℝ | ((-t : ℝ) : EReal) < leftRadius a.field} ∩
          {t : ℝ | (t : EReal) < rightRadius a.field} := Set.ext hv
      rw [he]
      exact (isOpen_lt (continuous_coe_real_ereal.comp continuous_neg) continuous_const).inter
        (isOpen_lt continuous_coe_real_ereal continuous_const)
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp ho x hx
    obtain ⟨l,hl,hl'⟩ := rational_between (show x - ε < x by linarith)
    obtain ⟨r,hr,hr'⟩ := rational_between (show x < x + ε by linarith)
    refine ⟨l,r,⟨hb ?_,hb ?_⟩,hl',hr⟩ <;> rw [Metric.mem_ball,Real.dist_eq,abs_lt] <;>
      constructor <;> linarith
  · rintro ⟨l,r,⟨hl,hr⟩,hx,hy⟩
    exact (hv x).mpr ⟨(EReal.coe_lt_coe_iff.mpr (neg_lt_neg hx)).trans ((hv _).mp hl).1,
      (EReal.coe_lt_coe_iff.mpr hy).trans ((hv _).mp hr).2⟩

private theorem endpoints_re {p : ℕ × QCode → Prop} (hp : REPred p) :
    REPred (fun t : ℕ × QCode × QCode => p (t.1,t.2.1) ∧ p (t.1,t.2.2)) := by
  obtain ⟨a,ha,he⟩ := bounded_matrix hp
  let P (x : ℕ × QCode × QCode) (n : ℕ) := Machine.BoundedTrace (a (x.1,x.2.1)) n ∧
    Machine.BoundedTrace (a (x.1,x.2.2)) n
  have hP : PrimrecRel P :=
    (Machine.boundedTrace_primrecRel.comp ((ha.comp
      (Primrec.fst.pair (Primrec.fst.comp .snd))).comp .fst) .snd).and
      (Machine.boundedTrace_primrecRel.comp ((ha.comp
        (Primrec.fst.pair (Primrec.snd.comp .snd))).comp .fst) .snd)
  apply (exists_re (P := P) hP.computablePred).of_eq
  intro x
  rw [he,he]
  constructor
  · rintro ⟨n,h₁,h₂⟩
    exact ⟨Machine.boundedTrace_sound h₁, Machine.boundedTrace_sound h₂⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨n,hn⟩ := (Machine.predicate_iff_exists_bound _).mp h₁
    obtain ⟨m,hm⟩ := (Machine.predicate_iff_exists_bound _).mp h₂
    exact ⟨max n m,Machine.boundedTrace_mono (le_max_left _ _) hn,
      Machine.boundedTrace_mono (le_max_right _ _) hm⟩

theorem of_radius {D : Expr → Prop} (hd : ∀ a, D a → a.Valid ∧ LAS a.field)
    (h : InnerRoutine D) : BasinEnumeration D := by
  obtain ⟨p,hp,he⟩ := InnerRadius.membership_re
  obtain ⟨r,hr,hs⟩ := h
  have hf : Primrec (fun p : (ℕ × QCode) × QCode => (p.1.1,p.2,p.1.2)) :=
    (Primrec.fst.comp .fst).pair (Primrec.snd.pair (Primrec.snd.comp .fst))
  let run := fun a : ℕ × QCode => (r a.1).bind fun b =>
    Part.assert (p (a.1,b,a.2)) (fun _ => Part.some ())
  have hh : Partrec run :=
    (hr.comp Computable.fst).bind (Partrec.comp hp hf.to_comp).to₂
  refine ⟨_,endpoints_re hh.dom_re,fun a ha x => ?_⟩
  obtain ⟨hb,hl⟩ := hd a ha
  obtain ⟨q,hq,hq'⟩ := hs _ ha
  have hv (t : QCode) : (run (a.code,t)).Dom ↔ val t ∈ Basin a.field := by
    simp only [run,Part.eq_some_iff.mpr hq,Part.bind_some]
    simp only [Part.assert,Part.some,exists_const_iff,and_true,nonempty_prop]
    exact he _ hb q hq' t
  simp only [hv]
  exact intervals hb hl x

private abbrev Candidate := QCode × QCode × ℕ

private def inside (b : ℕ × QCode × QCode → ℕ) (a : ℕ) (w : Candidate) :=
  Machine.BoundedTrace (b (a,w.1,w.2.1)) w.2.2 ∧ ltQ w.1 (natQ 0) ∧ ltQ (natQ 0) w.2.1

private theorem inside_pr {b : ℕ × QCode × QCode → ℕ} (hb : Primrec b) :
    PrimrecRel (inside b) := by
  have l : Primrec (fun t : ℕ × Candidate => t.2.1) := Primrec.fst.comp .snd
  have r : Primrec (fun t : ℕ × Candidate => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have n : Primrec (fun t : ℕ × Candidate => t.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact (Machine.boundedTrace_primrecRel.comp (hb.comp (Primrec.fst.pair (l.pair r))) n).and
    ((ltQ_pr.comp l (.const (natQ 0))).and (ltQ_pr.comp (.const (natQ 0)) r))

private def extract (w : Candidate) :=
  if ltQ (negQ w.1) w.2.1 then negQ w.1 else w.2.1

private theorem extract_pr : Primrec extract := by
  have l := negQ_pr.comp (Primrec.fst (β := QCode × ℕ))
  have r : Primrec (fun t : Candidate => t.2.1) := Primrec.fst.comp .snd
  exact Primrec.ite (ltQ_pr.comp l r) l r

theorem radius {D : Expr → Prop} (hd : ∀ a, D a → a.Valid)
    (h : BasinEnumeration D) : InnerRoutine D := by
  obtain ⟨P,hP,he⟩ := h
  obtain ⟨b,hb,hb'⟩ := bounded_matrix hP
  let T (a n : ℕ) := inside b a (ofNat Candidate n)
  have ht : PrimrecRel T := (inside_pr hb).comp .fst ((Primrec.ofNat Candidate).comp .snd)
  obtain ⟨c,hc,hc'⟩ := find_witness ht
  have hg := hc.map ((extract_pr.comp (Primrec.ofNat Candidate)).comp .snd).to₂.to_comp
  refine ⟨_,hg,fun a ha => ?_⟩
  have hf := ((hd _ ha).2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  obtain ⟨l,r,hp,hz⟩ := (he _ ha _).mp (zero_mem_basin hf a.field_zero)
  obtain ⟨k,hk⟩ := (Machine.predicate_iff_exists_bound _).mp ((hb' _).mp hp)
  have hex : ∃ n, T a.code n := by
    refine ⟨Encodable.encode (l,r,k),?_⟩
    simp only [T,ofNat_encode]
    exact ⟨hk,by simpa [ltQ_iff] using hz.1,by simpa [ltQ_iff] using hz.2⟩
  obtain ⟨n,hn,hv⟩ := hc' a.code hex
  let w := ofNat Candidate n
  have hw : inside b a.code w := hv
  have hl : val w.1 < 0 := by simpa [ltQ_iff] using hw.2.1
  have hr : 0 < val w.2.1 := by simpa [ltQ_iff] using hw.2.2
  have hv' : val (extract w) = min (-val w.1) (val w.2.1) := by
    simp only [extract,ltQ_iff,neg_val]
    split <;> rename_i h
    · rw [neg_val,min_eq_left h.le]
    · rw [min_eq_right (le_of_not_gt h)]
  refine ⟨extract w,by rw [Part.eq_some_iff.mpr hn,Part.map_some]; exact Part.mem_some _,?_⟩
  change InnerRadius a (val (extract w))
  rw [hv']
  refine ⟨lt_min (neg_pos.mpr hl) hr,fun x hx => (he _ ha x).mpr
    ⟨w.1,w.2.1,(hb' _).mpr (Machine.boundedTrace_sound hw.1),?_⟩⟩
  exact ⟨by linarith [hx.1,min_le_left (-val w.1) (val w.2.1)],
    hx.2.trans_le (min_le_right _ _)⟩

end BasinEnumeration

theorem inner_iff_enumeration {D : Expr → Prop} (hd : ∀ a, D a → a.Valid ∧ LAS a.field) :
    InnerRoutine D ↔ BasinEnumeration D :=
  ⟨BasinEnumeration.of_radius hd,BasinEnumeration.radius (fun a ha => (hd a ha).1)⟩

theorem no_basin_enumeration : ¬ BasinEnumeration BoundedSink :=
  fun h => no_inner_radius (BasinEnumeration.radius (fun _ ha => ha.1) h)

end Scalar
