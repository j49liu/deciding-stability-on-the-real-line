import Scalar.ChartNormalize

/-! # Algebra and order of expressions admitting a chart representation -/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Chart
open scoped Topology

variable {d : ℕ} {c : Ang d} {V : Type} [AddCommGroup V] [LinearOrder V]
  [Module ℚ V] {M : V → Term d} {A B : Term d}

theorem Charted.rep (ha : Charted c M A) (hm : Scales c M) : Rep c M A := by
  refine ⟨0,A,ha,?_⟩
  filter_upwards [hm.zero] with p hp
  simp [hp]

omit [Module ℚ V] in
theorem Rep.atom (v : V) : Rep c M (M v) :=
  ⟨v,1,.one,by simp⟩

theorem Rep.mul (ha : Rep c M A) (hb : Rep c M B) (hm : Scales c M) :
    Rep c M (A * B) := by
  obtain ⟨v,C,hC,he⟩ := ha
  obtain ⟨w,D,hD,hf⟩ := hb
  refine ⟨v+w,C*D,hC.mul hD,?_⟩
  filter_upwards [he,hf,hm.add v w] with p hp hp' h
  simp only [Pi.mul_apply,hp,hp',h]
  ring

omit [Module ℚ V] in
theorem Rep.neg (ha : Rep c M A) : Rep c M (-A) := by
  obtain ⟨v,C,hC,he⟩ := ha
  refine ⟨v,-C,hC.neg,?_⟩
  filter_upwards [he] with p hp
  simp [hp]

variable [IsOrderedAddMonoid V]

theorem Rep.add_of_le {C D : Term d} {v w : V} (hm : Scales c M)
    (hC : Charted c M C) (hD : Charted c M D) (he : A =ᶠ[tube c] M v * C)
    (hf : B =ᶠ[tube c] M w * D) (hle : v ≤ w) : Rep c M (A+B) := by
  have hg : Charted c M (M (w-v)) := by
    rcases hle.eq_or_lt with rfl|hlt
    · rw [sub_self]
      exact Charted.one.congr (EventuallyEq.symm hm.zero)
    · exact .small (sub_pos.mpr hlt)
  refine ⟨v,C+M (w-v)*D,hC.add (hg.mul hD),?_⟩
  filter_upwards [he,hf,hm.add v (w-v)] with p hp hp' h
  rw [add_sub_cancel] at h
  simp only [Pi.add_apply,Pi.mul_apply,hp,hp',h]
  ring

theorem Rep.add (ha : Rep c M A) (hb : Rep c M B) (hm : Scales c M) :
    Rep c M (A+B) := by
  obtain ⟨v,C,hC,he⟩ := ha
  obtain ⟨w,D,hD,hf⟩ := hb
  rcases le_total v w with h|h
  · exact add_of_le hm hC hD he hf h
  · rw [add_comm]
    exact add_of_le hm hD hC hf he h

theorem Rep.sub (ha : Rep c M A) (hb : Rep c M B) (hm : Scales c M) :
    Rep c M (A-B) := by simpa only [sub_eq_add_neg] using ha.add hb.neg hm

variable [PosSMulMono ℚ V]

theorem Rep.inv (ha : Rep c M A) (hc : Good c) (hm : Scales c M)
    (hn : ∀ᶠ p in tube c, A p ≠ 0) : Rep c M A⁻¹ := by
  rcases ha.normalize hc hm with hz|⟨v,C,hC,hL,he⟩
  · obtain ⟨p,hp,hp'⟩ := (hn.and hz).exists
    exact (hp hp').elim
  refine ⟨0-v,C⁻¹,hC.inv hm hL,?_⟩
  filter_upwards [he,hm.ratio 0 v,hm.zero] with p hp hr hz
  rw [Pi.mul_apply,hr,hz]
  simp [hp,mul_comm]

theorem Rep.div (ha : Rep c M A) (hb : Rep c M B) (hc : Good c) (hm : Scales c M)
    (hn : ∀ᶠ p in tube c, B p ≠ 0) : Rep c M (A/B) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hc hm hn) hm

theorem Grows.mul_limit {a : ℝ} (h : Grows c A) (ha : 0 < a)
    (hb : Tendsto B (tube c) (𝓝 a)) {F : Term d} (he : F =ᶠ[tube c] A*B) :
    Grows c F := by
  have hp := h.tendsto.eventually (eventually_ge_atTop 0)
  obtain ⟨C,η,hC,hη,hg⟩ := h
  refine ⟨C * (a/2),η,by positivity,hη,?_⟩
  filter_upwards [hb.eventually (le_mem_nhds (half_lt_self ha)),he,hg,hp] with p hv hw hu hp'
  rw [hw,Pi.mul_apply,mul_right_comm]
  exact mul_le_mul hu hv (by positivity) hp'

theorem Rep.classify (ha : Rep c M A) (hc : Good c) (hm : Scales c M) :
    Charted c M A ∨ Grows c A ∨ Grows c (-A) := by
  rcases ha.normalize hc hm with hz|⟨v,C,hC,⟨a,ha',ht⟩,he⟩
  · exact Or.inl (Charted.zero.congr hz.symm)
  rcases lt_trichotomy v 0 with h|rfl|h
  · right
    rcases ha'.lt_or_gt with hn|hp
    · right
      apply (hm.grows v h).mul_limit (neg_pos.mpr hn) ht.neg
      filter_upwards [he] with p hp
      simp [hp]
    · exact Or.inl ((hm.grows v h).mul_limit hp ht he)
  · left
    apply hC.congr
    filter_upwards [he,hm.zero] with p hp hz
    simp [hp,hz]
  · exact Or.inl (((Charted.small h).mul hC).congr he.symm)

theorem Rep.of_bounded (ha : Rep c M A) (hc : Good c) (hm : Scales c M)
    (hb : Bounded c A) : Charted c M A := by
  rcases ha.classify hc hm with h|h|h
  · exact h
  · exact (h.not_bounded hb).elim
  · exact (h.not_bounded hb.neg).elim

theorem Rep.eventual_sign (ha : Rep c M A) (hc : Good c) (hm : Scales c M) :
    (∀ᶠ p in tube c, A p = 0) ∨ (∀ᶠ p in tube c, 0 < A p) ∨ (∀ᶠ p in tube c, A p < 0) := by
  rcases ha.normalize hc hm with hz|⟨v,C,_,⟨a,ha',ht⟩,he⟩
  · exact Or.inl hz
  right
  rcases ha'.lt_or_gt with hn|hp
  · right
    filter_upwards [he,hm.pos v,ht.eventually (gt_mem_nhds hn)] with p h h' h''
    rw [h,Pi.mul_apply]
    exact mul_neg_of_pos_of_neg h' h''
  · left
    filter_upwards [he,hm.pos v,ht.eventually (lt_mem_nhds hp)] with p h h' h''
    rw [h,Pi.mul_apply]
    exact mul_pos h' h''

end Scalar.Tail.Asymptotic
