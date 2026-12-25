import Scalar.BasinOpen
import Scalar.AnalyticRegular

/-!
# Finite endpoint computation from rational membership

Scan the dyadic grid until the first failed membership test. Only the
requested endpoint needs to be finite. The other side may be unbounded.
-/

namespace Scalar

open Numeric Set Endpoint
open scoped ContDiff

def FiniteSide (a : Expr) (d : ℕ) :=
  (if d = 0 then rightRadius a.field else leftRadius a.field) ≠ ⊤

def EndpointRoutine (D : Expr → Prop) : Prop :=
  ∃ c : (ℕ × ℕ × ℕ) →. ℕ, Partrec c ∧
    ∀ a : Expr, D a → ∀ d : ℕ, FiniteSide a d → ∀ p,
      ∃ n ∈ c (a.code,d,p), |dyadic n p - sideRadius a.field d| ≤ 1 / 2^p

namespace FiniteSide

theorem spec {a : Expr} {d : ℕ} (h : FiniteSide a d)
    (ha : a.Valid) (hs : LAS a.field) :
    0 < sideRadius a.field d ∧
      ∀ t : ℝ, 0 < t → (sidePoint d t ∈ Basin a.field ↔ t < sideRadius a.field d) := by
  have hf := (ha.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  have hi := hs.isolated hf a.field_zero
  let r := if d = 0 then rightRadius a.field else leftRadius a.field
  have hr : 0 < r := by
    dsimp [r]
    split
    · exact hi.rightRadius_pos
    · exact hi.leftRadius_pos
  have he : (↑(sideRadius a.field d) : EReal) = r :=
    EReal.coe_toReal h (ne_of_gt (bot_lt_of_lt hr))
  refine ⟨EReal.coe_pos.mp (he.symm ▸ hr),fun t ht => ?_⟩
  rw [mem_basin_iff_radii hf a.field_zero hs,← EReal.coe_lt_coe_iff,he]
  have ht' : ((-t : ℝ) : EReal) < 0 := by exact_mod_cast neg_neg_of_pos ht
  by_cases hd : d = 0
  · simp only [sidePoint,r,hd,ite_true,and_iff_right (ht'.trans hi.leftRadius_pos)]
  · simp only [sidePoint,r,hd,ite_false,neg_neg,and_iff_left (ht'.trans hi.rightRadius_pos)]

private abbrev Input := ℕ × ℕ × ℕ

private def query (a : Input) (n : ℕ) : ℕ × QCode :=
  let q := (n+1,0,2^a.2.2-1)
  (a.1,if a.2.1 = 0 then q else negQ q)

private theorem query_pr : Primrec₂ query := by
  have n : Primrec (fun p : Input × ℕ => p.2) := .snd
  have d : Primrec (fun p : Input × ℕ => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp .fst)
  have p : Primrec (fun p : Input × ℕ => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp .fst)
  have q := (Primrec.succ.comp n).pair ((Primrec.const 0).pair
    (Primrec.nat_sub.comp (pow_two_primrec.comp p) (.const 1)))
  exact ((Primrec.fst.comp .fst).pair
    (Primrec.ite (Primrec.eq.comp d (.const 0)) q (negQ_pr.comp q))).to₂

private theorem query_val (a : Input) (n : ℕ) :
    val (query a n).2 = sidePoint a.2.1 (dyadic n a.2.2) := by
  have h : val (n+1,0,2^a.2.2-1) = dyadic n a.2.2 := by
    rw [val]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sub_zero]
    exact dyadic_eq _ _
  simp only [query,sidePoint]
  split <;> simp [h]

theorem endpoints {D : Expr → Prop} (hd : ∀ a, D a → a.Valid ∧ LAS a.field)
    (hc : MembershipRoutine D) : EndpointRoutine D := by
  obtain ⟨c,hc,he⟩ := hc
  let step (a : Input) (n : ℕ) := (c (query a n)).map (fun y => decide (y ≠ 1))
  have hr : Partrec₂ step := by
    have hf : Primrec (fun y : ℕ => decide (y ≠ 1)) :=
      (Primrec.eq.comp .id (.const 1)).not.decide
    exact ((hc.comp (Primrec.to_comp query_pr)).map (hf.comp .snd).to₂.to_comp).to₂
  refine ⟨_,Partrec.rfind hr,fun a ha d h p => ?_⟩
  obtain ⟨hpos,hs⟩ := h.spec (hd _ ha).1 (hd _ ha).2
  let z := (a.code,d,p)
  have hg (n : ℕ) : step z n = Part.some (decide (¬dyadic n p < sideRadius a.field d)) := by
    obtain ⟨y,hy,hv⟩ := he a ha (query z n).2
    change y ∈ c (query z n) at hy
    rw [query_val,hs _ (by unfold dyadic; positivity)] at hv
    simp only [step,Part.eq_some_iff.mpr hy,Part.map_some]
    simp [hv,z]
  obtain ⟨n,hn,hm,he⟩ := exists_least_grid hpos p
  refine ⟨n,Nat.mem_rfind.mpr ⟨?_,?_⟩,he⟩
  · rw [hg n]
    simp [hn]
  · intro m hmn
    rw [hg m]
    simp [hm m hmn]

end FiniteSide

theorem LeadingRoutine.inner {D : Expr → Prop} (h : LeadingRoutine D)
    (hd : ∀ a, D a → a.AnalyticInput) :
    InnerRoutine (fun a => D a ∧ LAS a.field) := by
  obtain ⟨r,hr,he⟩ := h.radius_procedure hd
  refine ⟨r,hr,fun a ha => ?_⟩
  obtain ⟨b,hb,hp,_,hs⟩ := he a ⟨ha.1,ha.2.isolated (hd _ ha.1).lipschitz a.field_zero⟩
  exact ⟨b,hb,hp,Ioo_subset_Icc_self.trans (hs ha.2)⟩

theorem LeadingRoutine.basin {D : Expr → Prop} (h : LeadingRoutine D)
    (hd : ∀ a, D a → a.AnalyticInput) (hc : CompactTests) :
    let P := fun a => D a ∧ LAS a.field
    InnerRoutine P ∧ BasinEnumeration P ∧ MembershipRoutine P ∧ EndpointRoutine P := by
  let P := fun a => D a ∧ LAS a.field
  have ht (a : Expr) (ha : P a) : a.Valid ∧ LAS a.field := ⟨(hd _ ha.1).valid,ha.2⟩
  have hi := h.inner hd
  have hm := hi.membership (fun _ ha => (ht _ ha).1) hc
  exact ⟨hi,(inner_iff_enumeration ht).mp hi,hm,FiniteSide.endpoints ht hm⟩

end Scalar
