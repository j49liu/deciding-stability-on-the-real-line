import Scalar.ChartExact
import Scalar.FastVariation

/-! # The tame factorization used in the variation argument -/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter
open scoped Topology

theorem Good.factors {d : ℕ} {c : Ang d} (hc : Good c) : Factors c := by
  intro h G hg hu
  obtain ⟨L,_,hl,hs,hr⟩ := hg.represented hc
  rcases hr.normalize hc (Weight.scales hs) with hz|⟨v,U,_,⟨b,hb,ht⟩,he⟩
  · have hB : Bounded c G := by
      refine ⟨0,?_⟩
      filter_upwards [hz] with p hp
      simp [hp]
    rcases hu with hp|hp
    · exact (hp.not_bounded hB).elim
    · exact (hp.not_bounded hB.neg).elim
  obtain ⟨q,H,hH,hs',_⟩ := Weight.as_scale v
  obtain ⟨j,hj,hH'⟩ := available_lower (hl hH)
  have hscale := scale_tame q hH'
  have hn := scale_ne c q H
  have hq : Tame c (max h (j+1)) (G / scale q H) :=
    (hg.mono Set.Subset.rfl (le_max_left _ _)).div
      (hscale.mono Set.Subset.rfl (le_max_right _ _)) hn
  refine ⟨q,j,_,H,U,b,hj,hH',hq.congr ?_,ht,hb,he.trans (hs'.mul EventuallyEq.rfl)⟩
  filter_upwards [he,hn,hs'] with p hp hn' hs''
  rw [Pi.div_apply,hp,Pi.mul_apply,hs'',mul_comm,mul_div_cancel_right₀ _ hn']

end Scalar.Tail.Asymptotic
