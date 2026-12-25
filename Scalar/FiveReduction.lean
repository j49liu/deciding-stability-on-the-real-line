import Scalar.FiveBasin
import Scalar.BasinFinite
import Scalar.Results

/-!
# Uniform impossibility with at most five hyperbolic equilibria

Each conclusion applies to algorithms on the promised inputs. The
membership upper bound uses the compact test. The other implications
of the crossing construction are independent of that test.
-/
namespace Scalar

open Set Numeric Endpoint

namespace FiveGap
variable {F : ℕ → ℝ → ℝ} {R : ℕ → ℝ} (h : FiveGap F R)
include h

theorem no_rational_inner (q : ℕ → QCode) (hq : Computable q)
    (hp : ∀ e, 0 < val (q e)) (hi : ∀ e, val (q e) ≤ R e) : False := by
  let b e := (q e).2.2 + 1
  have hb : Computable b := Computable.succ.comp (Computable.snd.comp (Computable.snd.comp hq))
  apply Machine.no_first_bound b hb
  intro e n hn
  have hb0 : 0 < (b e : ℝ) := by unfold b; positivity
  have hlow : 1 ≤ R e * (b e : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hi e) hb0.le)
    have hnum := (div_pos_iff_of_pos_right
      (show 0 < ((q e).2.2:ℝ) + 1 by positivity)).mp (hp e)
    have hlt : (q e).2.1 < (q e).1 := by exact_mod_cast sub_pos.mp hnum
    have hle : ((q e).2.1:ℝ) + 1 ≤ (q e).1 := by exact_mod_cast Nat.succ_le_of_lt hlt
    simp only [val,b,Nat.cast_add,Nat.cast_one,div_mul_cancel₀ _ (by positivity :
      ((q e).2.2:ℝ)+1 ≠ 0)]
    linarith
  have hle : (n:ℝ) ≤ (b e:ℝ) := calc
    (n:ℝ) ≤ n * (R e * (b e:ℝ)) := le_mul_of_one_le_right (by positivity) hlow
    _ = n * R e * (b e:ℝ) := (mul_assoc _ _ _).symm
    _ ≤ (b e:ℝ) := mul_le_of_le_one_left hb0.le (h.halt e n hn).2
  exact_mod_cast hle

theorem no_rational_approx (q : ℕ → QCode) (hq : Computable q)
    (ha : ∀ e, |val (q e) - R e| ≤ 1/4) : False := by
  have ht : ComputablePred (fun e => ltQ (2,0,2) (q e)) :=
    ComputablePred.computable_of_manyOneReducible ⟨q, hq, fun _ => Iff.rfl⟩
      (ltQ_pr.comp (.const (2,0,2)) .id).computablePred
  apply Machine.predicate_not_computable
  apply ht.not.of_eq
  intro e
  obtain ⟨hl,hu⟩ := abs_le.mp (ha e)
  rw [ltQ_iff, show val (2,0,2) = 2/3 by norm_num [val]]
  constructor
  · intro hn
    by_contra he
    linarith [h.nonhalt e he]
  · intro he
    linarith [h.small he]

end FiveGap

namespace FiveData
variable {H : ℕ → ℝ → ℝ} (h : FiveData H)
include h

theorem no_inner : ¬InnerRoutine FiveSink := by
  obtain ⟨a,R,ha,hd,hg⟩ := h.reduction
  rintro ⟨c,hc,hp⟩
  choose q hq hv using fun e => hp (a e) (hd e)
  apply hg.no_rational_inner q ((hc.comp ha).of_eq_tot hq) (fun e => (hv e).1)
  intro e
  by_contra! hh
  have hm := (hv e).2 (show R e ∈ Ioo _ _ from ⟨by linarith [hg.pos e,(hv e).1],hh⟩)
  have hm' : R e ∈ Ioo (-1) (R e) := (hg.basin e) ▸ hm
  exact lt_irrefl _ hm'.2

theorem no_quarter :
    ¬RationalProcedure FiveSink (fun a r => |r - sideRadius a.field 0| ≤ 1/4) := by
  obtain ⟨a,R,ha,hd,hg⟩ := h.reduction
  rintro ⟨c,hc,hp⟩
  choose q hq hv using fun e => hp (a e) (hd e)
  apply hg.no_rational_approx q ((hc.comp ha).of_eq_tot hq)
  intro e
  rw [← hg.side]
  exact hv e

theorem no_endpoint : ¬EndpointRoutine FiveSink := by
  obtain ⟨a,R,ha,hd,hg⟩ := h.reduction
  rintro ⟨c,hc,hp⟩
  have hf (e : ℕ) : FiniteSide (a e) 0 := by
    have hr : rightRadius (a e).field = (R e : EReal) := hg.right e
    simp [FiniteSide, hr]
  choose b hb hv using fun e => hp (a e) (hd e) 0 (hf e) 2
  have hbc : Computable b := (hc.comp (ha.pair (.const (0,2)))).of_eq_tot hb
  apply hg.no_rational_approx (fun e => (b e + 1,0,3))
    ((Computable.succ.comp hbc).pair (.const (0,3)))
  intro e
  rw [← hg.side]
  have he := hv e
  norm_num [val,dyadic] at he ⊢
  exact he

theorem half_hard : HardFor PiOne FiveSink (fun a => (1/2 : ℝ) ∈ Basin a.field) := by
  intro p hp
  obtain ⟨b,hb,hr⟩ := bounded_matrix (p := fun e => ¬p e) hp
  obtain ⟨a,R,ha,hd,hg⟩ := h.reduction
  refine ⟨a ∘ b,ha.comp hb.to_comp,fun e => ⟨hd _, ?_⟩⟩
  simpa using (not_congr (hr e)).trans (hg.half_iff (b e)).symm

theorem no_half : ¬Solves FiveSink (fun a => (1/2 : ℝ) ∈ Basin a.field) := by
  have hp : PiOne (fun e => ¬Machine.Predicate e) :=
    Machine.predicate_re.of_eq fun _ => not_not.symm
  intro hs
  apply Machine.predicate_not_computable
  simpa using ((h.half_hard _ hp).pullback hs).not

theorem half_complete (hc : CompactFailures) :
    CompleteFor PiOne FiveSink (fun a => (1/2 : ℝ) ∈ Basin a.field) := by
  obtain ⟨p,hp,ha⟩ := (Scalar.half_complete hc).1
  exact ⟨⟨p,hp,fun a hv => ha a hv.1⟩,h.half_hard⟩

end FiveData
end Scalar
