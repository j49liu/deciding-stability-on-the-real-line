import Scalar.TubeVerify
import Scalar.TubeRepresent

/-! # Certifying the scales using only lower exponential heights -/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

variable {d h k m : ℕ} {c : Ang d} {a : MExpr} {A H : Term d} {q : ℚ}

def SmallScale (c : Ang d) (q : ℚ) (H : Term d) : Prop :=
  H = 0 ∧ q < 0 ∨ Grows c (-H)

def LargeScale (c : Ang d) (q : ℚ) (H : Term d) : Prop :=
  H = 0 ∧ 0 < q ∨ Grows c H

theorem scale_cases (q : ℚ) (h : H = 0 ∨ Grows c H ∨ Grows c (-H)) :
    SmallScale c q H ∨ LargeScale c q H ∨ (H = 0 ∧ q = 0) := by
  unfold SmallScale LargeScale
  grind

def Mode (k : ℕ) := k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4

theorem Need.permits {B : Term d} {y : ℝ} (hk : Mode k) (h : Need c k A)
    (he : A =ᶠ[tube c] scale q H * B) (hy : y ≠ 0) (hb : Tendsto B (tube c) (𝓝 y)) :
    Permits k y := by
  rcases hy.lt_or_gt with hy|hy
  · refine Or.inr ⟨?_,hy⟩
    by_contra hn
    have hi := h.positive (by unfold Mode at hk; omega)
    obtain ⟨p,hp,hp',hp'',hp'''⟩ := (hi.and (he.and
      ((scale_pos c q H).and (hb.eventually_lt_const hy)))).exists
    rw [hp',Pi.mul_apply] at hp
    exact (mul_neg_of_pos_of_neg hp'' hp''').not_gt hp
  · exact Or.inl hy

theorem Need.smallScale {B : Term d} {y : ℝ} (h : Need c 3 A)
    (hh : H = 0 ∨ Grows c H ∨ Grows c (-H)) (he : A =ᶠ[tube c] scale q H * B)
    (hy : y ≠ 0) (hb : Tendsto B (tube c) (𝓝 y)) : SmallScale c q H := by
  have ht : Tendsto (scale q H) (tube c) (𝓝 0) := by
    have hl := (h.small rfl).div hb hy
    rw [zero_div] at hl
    refine hl.congr' ?_
    filter_upwards [he,hb.eventually_ne hy] with p hp hp'
    rw [Pi.div_apply,hp,Pi.mul_apply,mul_div_cancel_right₀ _ hp']
  rcases scale_cases q hh with h'|h'|⟨rfl,rfl⟩
  · exact h'
  · exact (not_tendsto_atTop_of_tendsto_nhds ht (scale_large h').tendsto).elim
  · have hu : Tendsto (scale 0 (0 : Term d)) (tube c) (𝓝 1) := by
      refine tendsto_const_nhds.congr' (.of_forall fun p => ?_)
      simp [scale]
    exact (zero_ne_one (tendsto_nhds_unique ht hu)).elim

theorem Need.largeScale {B : Term d} {y : ℝ} (h : Need c 4 A)
    (hh : H = 0 ∨ Grows c H ∨ Grows c (-H)) (he : A =ᶠ[tube c] scale q H * B)
    (hb : Tendsto B (tube c) (𝓝 y)) : LargeScale c q H := by
  rcases scale_cases q hh with h'|h'|⟨rfl,rfl⟩
  · have ht := ((scale_small h').mul hb).congr' he.symm
    exact (not_tendsto_atTop_of_tendsto_nhds ht (h.large rfl).tendsto).elim
  · exact h'
  · have he' : A =ᶠ[tube c] B := by simpa [scale,Filter.EventuallyEq] using he
    exact (not_tendsto_atTop_of_tendsto_nhds (hb.congr' he'.symm) (h.large rfl).tendsto).elim

namespace Context
variable {X : Context c}

def Stage (X : Context c) (h : ℕ) :=
  ∀ {a : MExpr} {k : ℕ}, Tame c h (value a) → X.Verified 0 a →
    Mode k → Need c k (value a) → X.Verified k a

theorem Stage.domain (hh : X.Stage h) (ha : Domain c a)
    (ht : ∀ b ∈ denoms a, Tame c h (value b)) : X.Verified 0 a := by
  apply domain_by_denominators ha
  intro b hb _ hd hn
  exact hh (ht b hb) hd (Or.inl rfl) ⟨fun _ => hn,by simp,by simp,by simp⟩

theorem Stage.growth (hh : X.Stage h) (ha : Tame c h (value a)) (hd : X.Verified 0 a)
    (hg : Grows c (value a)) : X.Verified 4 a :=
  hh ha hd (by simp [Mode]) ⟨by simp,by simp,by simp,fun _ => hg⟩

structure ScalarScale (X : Context c) (m : ℕ) (q : ℚ) (H : Term d) (u : MExpr) : Prop where
  eq : value u =ᶠ[tube c] scale q H ∘ retime m
  pos : X.Verified 2 u
  small : SmallScale c q H → X.Verified 3 u
  large : LargeScale c q H → X.Verified 4 u

theorem scale_zero (X : Context c) (q : ℚ) :
    ∀ᶠ m in multiples, ∃ u, X.ScalarScale m q 0 u := by
  filter_upwards [multiples_pos,multiple_den q] with m hm hq
  obtain ⟨i,j,he⟩ := rational_power hq
  have hd := X.verify_nat 0
  refine ⟨monomial i j (.nat 0),?_,hd.monoPos i j,?_,?_⟩
  · have hz : value (d := d) (.nat 0) = (0 : Term d) ∘ retime m := by
      ext p; simp [value,MExpr.eval]
    exact (monomial_value _ _ _).trans (by rw [hz,← he]; exact shifted_power.symm)
  · intro hs
    have hn : q < 0 := hs.elim And.right fun h =>
      (h.not_bounded ⟨0,.of_forall fun p => by simp⟩).elim
    refine hd.monoSmall (Or.inl ⟨rfl,?_⟩)
    have h := mul_neg_of_pos_of_neg (by positivity : (0:ℚ) < m) hn
    rw [he,sub_neg] at h
    exact_mod_cast h
  · intro hs
    have hn : 0 < q := hs.elim And.right fun h =>
      (h.not_bounded ⟨0,.of_forall fun p => by simp⟩).elim
    refine hd.monoLarge (Or.inl ⟨rfl,?_⟩)
    have h := mul_pos (by positivity : (0:ℚ) < m) hn
    rw [he,sub_pos] at h
    exact_mod_cast h

theorem scale_lower (q : ℚ) (hh : ∀ j < h, X.Stage j)
    (ht : H ∈ available c Set.univ h) :
    ∀ᶠ m in multiples, ∃ u, X.ScalarScale m q H u := by
  by_cases hz : H = 0
  · exact hz ▸ X.scale_zero q
  obtain ⟨j,hj,hH⟩ := available_lower ht
  have hstage : X.Stage j := hh j (hj.resolve_left hz)
  filter_upwards [multiples_pos,multiple_den q,write_tame hH] with m hm hq hw
  obtain ⟨i,r,he⟩ := rational_power hq
  obtain ⟨a,ha,hd,ht⟩ := hw
  have hv := hstage.domain hd ht
  have ha' : Tame c j (value a) := (retime_tame hm hH).congr ha.symm
  refine ⟨monomial i r a,?_,hv.monoPos i r,?_,?_⟩
  · refine (monomial_value _ _ _).trans (EventuallyEq.trans ?_ shifted_power.symm)
    rw [he]
    filter_upwards [ha] with p hp
    simp only [scale,hp]
  · intro hs
    have hg : Grows c (-H) := hs.resolve_left fun h => hz h.1
    have hneg : X.Verified 0 (neg a) := hstage.domain (domain_neg.mpr hd)
      (by simpa [neg,denoms] using ht)
    refine hv.monoSmall (Or.inr (hstage.growth (by rw [value_neg]; exact ha'.neg) hneg ?_))
    rw [value_neg]
    exact (grows_iff ha.neg).mpr ((grows_retime hm).mpr hg)
  · intro hs
    have hg : Grows c H := hs.resolve_left fun h => hz h.1
    exact hv.monoLarge (Or.inr (hstage.growth ha' hv ((grows_iff ha).mpr
      ((grows_retime hm).mpr hg))))

end Context
end Scalar.Tail.Tubes
