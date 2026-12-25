import Scalar.BasinIndividual
import Scalar.Results

/-!
# The boundedness problem with an explicit inner radius

On the odd entire family the fixed radius 1/2 works for every input.
A failure of global attraction bounds the basin on both sides.
-/

namespace Scalar

open Set Filter Real
open scoped Topology ContDiff

theorem FastEntire.inner {a : Expr} (h : FastEntire a) : InnerRadius a (1/2) := by
  obtain ⟨_,_,_,_,_,hf,hd⟩ := h
  refine ⟨by norm_num,fun x hx => ?_⟩
  obtain ⟨γ,hγ⟩ := hf x
  have hb := hd x γ (abs_lt.mpr hx).le hγ
  have ht := tendsto_id.const_mul_atTop_of_neg (show -(9/16 : ℝ) < 0 by norm_num)
  have hu := (tendsto_exp_atBot.comp ht).mul_const |x|
  rw [zero_mul] at hu
  exact ⟨γ,hγ,(tendsto_zero_iff_abs_tendsto_zero _).mpr
    (squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      ((eventually_ge_atTop (0:ℝ)).mono hb) hu)⟩

theorem FastEntire.bounded_iff {a : Expr} (h : FastEntire a) :
    Bornology.IsBounded (Basin a.field) ↔ ¬GAS a.field := by
  obtain ⟨hv,_,ho,_,hs,_,_⟩ := h
  have hf := (hv.2.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  constructor
  · intro hb hg
    obtain ⟨C,hC⟩ := hb.exists_norm_le
    have he := hC _ (hg.2 (|C|+1))
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)] at he
    linarith [le_abs_self C]
  · intro hn
    rw [gas_iff hf a.field_zero] at hn
    push Not at hn
    obtain ⟨x,hx,hx'⟩ := hn
    have he : 0 ≤ |x| * a.field |x| := by
      rcases abs_choice x with he|he
      · rwa [he]
      · rwa [he,ho x,neg_mul_neg]
    have hp := abs_pos.mpr hx
    apply (show IsCompact (Icc (-|x|) |x|) from isCompact_Icc).isBounded.subset
    intro y hy
    constructor
    · by_contra! h
      have h₁ := (mem_basin_iff_neg hf a.field_zero (h.trans (neg_neg_of_pos hp))).mp hy
        (-|x|) h.le (neg_neg_of_pos hp)
      rw [ho] at h₁
      exact he.not_gt (mul_neg_of_pos_of_neg hp (neg_pos.mp h₁))
    · by_contra! h
      have h₁ := (mem_basin_iff_pos hf a.field_zero (hp.trans h)).mp hy _ hp h.le
      exact he.not_gt (mul_neg_of_pos_of_neg hp h₁)

theorem no_bounded_entire :
    ¬Solves (fun a => FastEntire a ∧ InnerRadius a (1/2))
      (fun a => Bornology.IsBounded (Basin a.field)) := by
  intro h
  obtain ⟨a,ha,he⟩ := gas_entire_hard (fun e => ¬Machine.Predicate e)
    (Machine.predicate_re.of_eq (fun _ => not_not.symm))
  have hs := h.pullback ha fun e => ⟨(he e).1,(he e).1.inner⟩
  apply Machine.predicate_not_computable
  exact hs.of_eq fun e => (he e).1.bounded_iff.trans ((not_congr (he e).2.symm).trans not_not)

end Scalar
