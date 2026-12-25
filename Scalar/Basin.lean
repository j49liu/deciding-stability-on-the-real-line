import Scalar.Flat
import Scalar.Phase
import Scalar.Computation

/-!
# A family of scalar sinks encoding halting in the basin radius

Theorem 8.3 of *Deciding stability on the real line*. The halting case
bounds every possible answer to the problem of finding an inner radius.
-/

namespace Scalar
noncomputable section

open Set Real
open scoped ContDiff

/-- The fixed factors insert two zeros at ±1. -/
def basinField (q : ℝ → ℝ) : ℝ → ℝ :=
  damp (fun x => -x * q x⁻¹ ^ 2 * ((1 - x ^ 2) * (1 + x ^ 2)⁻¹) ^ 2)

/-- The quantitative separation used in Theorem 8.3. -/
structure BasinGap (F : ℕ → ℝ → ℝ) (R : ℕ → ℝ) : Prop where
  zero : ∀ e, F e 0 = 0
  smooth : ∀ e, ContDiff ℝ ∞ (F e)
  flat : ∀ e n, iteratedDeriv n (F e) 0 = 0
  odd : ∀ e x, F e (-x) = - F e x
  complete : ∀ e x, ∃ γ, Trajectory (F e) x γ
  finite : ∀ e, {x | F e x = 0}.Finite
  las : ∀ e, LAS (F e)
  not_gas : ∀ e, ¬GAS (F e)
  pos : ∀ e, 0 < R e
  le_one : ∀ e, R e ≤ 1
  basin : ∀ e, Basin (F e) = Ioo (-(R e)) (R e)
  nonhalt : ∀ e, ¬Machine.Predicate e → R e = 1
  halt : ∀ e n, Machine.First e n → R e ≤ 1 / (π * max 1 (n : ℝ))

variable {q : ℝ → ℝ}

@[simp] theorem basinField_zero (q : ℝ → ℝ) : basinField q 0 = 0 :=
  damp_zero _

@[simp] theorem basinField_one (q : ℝ → ℝ) : basinField q 1 = 0 := by
  simp [basinField, damp]

theorem basinField_odd (hq : ∀ t, q (-t) = q t) (x : ℝ) :
    basinField q (-x) = - basinField q x := by
  simp [basinField, damp, hq, Even.neg_pow (by decide : Even 4)]

theorem basinField_inward (q : ℝ → ℝ) (x : ℝ) : x * basinField q x ≤ 0 := by
  unfold basinField damp
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_neg, ← sq]
  have h := expNegInvGlue.nonneg (x^4)
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
      (sq_nonneg _)) h

theorem basinField_complete (hf : LocallyLipschitz (basinField q)) (x : ℝ) :
    ∃ γ, Trajectory (basinField q) x γ := by
  let r := |x| + 1
  have hr : 0 < r := by unfold r; positivity
  apply exists_trajectory_of_trap hf
    (nonneg_of_mul_nonpos_right (basinField_inward q (-r)) (neg_neg_of_pos hr))
    (nonpos_of_mul_nonpos_right (basinField_inward q r) hr)
  exact abs_le.mp (show |x| ≤ r by unfold r; linarith)

theorem basinField_eq_zero_iff {x : ℝ} (hx : x ≠ 0) :
    basinField q x = 0 ↔ q x⁻¹ = 0 ∨ x = 1 ∨ x = -1 := by
  have hw : 1 + x^2 ≠ 0 := by positivity
  rw [basinField, damp_eq _ hx]
  simp only [mul_eq_zero, neg_eq_zero, hx, pow_eq_zero_iff (by decide : 2 ≠ 0),
    inv_eq_zero, hw, Real.exp_ne_zero, or_false, false_or, sub_eq_zero]
  rw [eq_comm (a := (1:ℝ)), sq_eq_one_iff]

theorem basinField_finite (hq : {t | q t = 0}.Finite) :
    {x | basinField q x = 0}.Finite := by
  have hfin := (((hq.image (fun t => t⁻¹)).insert (-1)).insert 1).insert 0
  apply hfin.subset
  intro x hx
  simp only [mem_insert_iff]
  by_cases h : x = 0
  · exact .inl h
  rcases (basinField_eq_zero_iff h).mp hx with he|he|he
  · exact .inr (.inr (.inr ⟨x⁻¹, he, inv_inv x⟩))
  · exact .inr (.inl he)
  · exact .inr (.inr (.inl he))

/-- The minimum exists in every instance. No uniform choice algorithm
is used in this theorem. -/
private theorem least_positive_zero (hq : {t | q t = 0}.Finite) :
    ∃ r : ℝ, 0 < r ∧ basinField q r = 0 ∧
      ∀ t, 0 < t → basinField q t = 0 → r ≤ t := by
  let s := {x | 0 < x ∧ basinField q x = 0}
  have hf : s.Finite := (basinField_finite hq).subset (fun _ h => h.2)
  obtain ⟨r, ⟨hpos, hz⟩, hmin⟩ := hf.exists_minimal ⟨1, zero_lt_one, basinField_one q⟩
  refine ⟨r, hpos, hz, ?_⟩
  intro t ht he
  exact le_of_not_gt (fun h => h.not_ge (hmin ⟨ht, he⟩ h.le))

private theorem basin_of_least (hf : LocallyLipschitz (basinField q))
    (hq : ∀ t, q (-t) = q t) {r : ℝ} (hr : 0 < r) (hz : basinField q r = 0)
    (hm : ∀ t, 0 < t → basinField q t = 0 → r ≤ t) :
    LAS (basinField q) ∧ Basin (basinField q) = Ioo (-r) r := by
  have h0 := basinField_zero q
  have h : LAS (basinField q) := by
    apply (las_iff hf h0).mpr
    refine ⟨r, hr, fun x hx hxr => lt_of_le_of_ne (basinField_inward q x) ?_⟩
    intro he
    have hw := (mul_eq_zero.mp he).resolve_left hx
    have hxz : basinField q |x| = 0 := by
      rcases abs_choice x with heq | heq
      · rwa [heq]
      · rw [heq, basinField_odd hq, hw, neg_zero]
    exact hxr.not_ge (hm |x| (abs_pos.mpr hx) hxz)
  have he : rightRadius (basinField q) = r :=
    le_antisymm (rightRadius_le hr hz) (le_rightRadius hm)
  have href : reflectField (basinField q) = basinField q := by
    funext x
    simp only [reflectField, basinField_odd hq, neg_neg]
  exact ⟨h, basin_eq_Ioo_of_radii hf h0 h (by rw [leftRadius, href, he]) he⟩

/-- The dynamical construction of Theorem 8.3 uses only the root properties
of the curve and its membership in the sine ring. -/
theorem basin_gap {Q : ℕ → ℝ → ℝ}
    (hQ : SineRing (fun e (x : Unit → ℝ) => Q e (x ())))
    (heven : ∀ e t, Q e (-t) = Q e t)
    (hstrong : ∀ e, (∀ n, ¬Machine.First e n) → ∀ t, t^2 < Q e t)
    (hfinite : ∀ e, (Set.Finite {n | Machine.First e n}) → Set.Finite {t | Q e t = 0})
    (hlarge : ∀ e n, Machine.First e n → ∃ t, π * max 1 (n:ℝ) ≤ t ∧ Q e t = 0) :
    ∃ R, BasinGap (fun e => basinField (Q e)) R := by
  have hfin (e : ℕ) := hfinite e (Machine.first_finite e)
  have hQamp (e : ℕ) : Amplitude (fun x => Q e x⁻¹) :=
    Amplitude.of_ring hQ e (g := fun _ => fun x => x⁻¹) (fun _ => .recip)
  have hamp (e : ℕ) :
      Amplitude (fun x => -x * Q e x⁻¹ ^ 2 * ((1 - x ^ 2) * (1 + x ^ 2)⁻¹) ^ 2) :=
    (Amplitude.id.neg.mul ((hQamp e).pow 2)).mul
      ((((Amplitude.const 1).sub (.pow .id 2)).mul .weight).pow 2)
  have hf (e : ℕ) : LocallyLipschitz (basinField (Q e)) :=
    ((hamp e).smooth_damp.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz
  choose R hr hz hm using fun e => least_positive_zero (hfin e)
  have hbas (e : ℕ) := basin_of_least (hf e) (heven e) (hr e) (hz e) (hm e)
  refine ⟨R, {
    zero := fun e => basinField_zero (Q e)
    smooth := fun e => (hamp e).smooth_damp
    flat := fun e => (hamp e).flat_damp
    odd := fun e => basinField_odd (heven e)
    complete := fun e => basinField_complete (hf e)
    finite := fun e => basinField_finite (hfin e)
    las := fun e => (hbas e).1
    not_gas := ?_
    pos := hr
    le_one := fun e => hm e 1 one_pos (basinField_one _)
    basin := fun e => (hbas e).2
    nonhalt := ?_
    halt := ?_ }⟩
  · intro e h
    have hsign := (gas_iff (hf e) (basinField_zero _)).mp h 1 one_ne_zero
    simp at hsign
  · intro e h
    have hall : ∀ n, ¬Machine.First e n :=
      fun n hn => h ((Machine.halts_iff_first e).mpr ⟨n, hn⟩)
    rcases (basinField_eq_zero_iff (hr e).ne').mp (hz e) with heq|heq|heq
    · exact ((lt_of_le_of_lt (sq_nonneg _) (hstrong e hall _)).ne' heq).elim
    · exact heq
    · linarith [hr e]
  · intro e n hn
    obtain ⟨t, ht, hz⟩ := hlarge e n hn
    have hp : 0 < π * max 1 (n:ℝ) := by positivity
    have ht₀ : 0 < t := hp.trans_le ht
    apply le_trans _ (one_div_le_one_div_of_le hp ht)
    rw [one_div]
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht₀
    apply hm e _ hinv
    exact (basinField_eq_zero_iff hinv.ne').mpr (.inl (by rw [inv_inv, hz]))

namespace BasinGap
variable {F : ℕ → ℝ → ℝ} {R : ℕ → ℝ}

theorem small_of_halt (h : BasinGap F R) {e : ℕ} (he : Machine.Predicate e) :
    R e < 1/3 := by
  obtain ⟨n, hn⟩ := (Machine.halts_iff_first e).mp he
  have hp : 3 < π * max 1 (n:ℝ) :=
    pi_gt_three.trans_le (le_mul_of_one_le_right pi_pos.le (le_max_left _ _))
  exact (h.halt e n hn).trans_lt (one_div_lt_one_div_of_lt (by norm_num) hp)

theorem half_iff (h : BasinGap F R) (e : ℕ) :
    (1/2 : ℝ) ∈ Basin (F e) ↔ ¬Machine.Predicate e := by
  rw [h.basin e, mem_Ioo]
  constructor
  · exact fun hm he => by linarith [hm.2, h.small_of_halt he]
  · intro he
    rw [h.nonhalt e he]
    norm_num

theorem half_not_computable (h : BasinGap F R) :
    ¬ ComputablePred (fun e => (1/2 : ℝ) ∈ Basin (F e)) := by
  intro hc
  exact Machine.predicate_not_computable
    (hc.not.of_eq fun e => (not_congr (h.half_iff e)).trans not_not)

/-- Every positive rational inner radius gives a natural bound of this
form by rounding its reciprocal upwards. -/
theorem no_inner (h : BasinGap F R) (b : ℕ → ℕ) (hb : Computable b)
    (ht : ∀ e, 1 / ((b e:ℝ)+1) ≤ R e) : False := by
  apply Machine.no_first_bound (fun e => (b e).succ) (Computable.succ.comp hb)
  intro e n hn
  have hp : 0 < π * max 1 (n:ℝ) := by positivity
  have hle := (one_div_le_one_div (by positivity) hp).mp ((ht e).trans (h.halt e n hn))
  have hne : (n:ℝ) ≤ π * max 1 (n:ℝ) :=
    (le_max_right _ _).trans (le_mul_of_one_le_left (by positivity)
      (by linarith [pi_gt_three]))
  exact_mod_cast hne.trans hle

/-- The reduction works with any representation allowing a computable
strict threshold test for the approximants, in particular rational codes. -/
theorem no_approx (h : BasinGap F R) (a : ℕ → ℝ)
    (ha : ComputablePred (fun e => 2/3 < a e)) (hacc : ∀ e, |a e - R e| ≤ 1/4) :
    False := by
  apply Machine.predicate_not_computable
  apply ha.not.of_eq
  intro e
  obtain ⟨h₁, h₂⟩ := abs_le.mp (hacc e)
  constructor
  · intro ht
    by_contra he
    linarith [h.nonhalt e he]
  · intro he
    linarith [h.small_of_halt he]

theorem no_threshold (h : BasinGap F R) :
    ¬ ComputablePred (fun e => 2/3 < R e) := by
  intro hc
  exact h.no_approx R hc (by intro e; simp)

/-- Signed rational output written as a difference of naturals divided by
a positive natural. Reduction to lowest terms is unnecessary. -/
def rationalValue (c : ℕ × ℕ × ℕ) : ℝ :=
  ((c.1:ℝ) - c.2.1) / ((c.2.2:ℝ) + 1)

private theorem threshold_primrec : PrimrecPred fun c => 2/3 < rationalValue c := by
  have hp : PrimrecPred (fun c : ℕ × ℕ × ℕ =>
      2 * (c.2.2 + 1) + 3 * c.2.1 < 3 * c.1) :=
    Primrec.nat_lt.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
        (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.nat_mul.comp (.const 3) (Primrec.fst.comp Primrec.snd)))
      (Primrec.nat_mul.comp (.const 3) Primrec.fst)
  apply hp.of_eq
  intro c
  rw [rationalValue, div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hcast : ((2 * (c.2.2 + 1) + 3 * c.2.1 : ℕ) < 3 * c.1) ↔
      2 * ((c.2.2:ℝ) + 1) + 3 * c.2.1 < 3 * (c.1:ℝ) := by norm_cast
  rw [hcast]
  constructor <;> intro h <;> linarith

theorem no_rational_inner (h : BasinGap F R) (c : ℕ → ℕ × ℕ × ℕ)
    (hc : Computable c) (ht : ∀ e, 0 < rationalValue (c e) ∧ rationalValue (c e) ≤ R e) :
    False := by
  apply h.no_inner (fun e => (c e).2.2) (Computable.snd.comp (Computable.snd.comp hc))
  intro e
  apply le_trans _ (ht e).2
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs := (div_pos_iff_of_pos_right
    (show 0 < ((c e).2.2:ℝ) + 1 by positivity)).mp (ht e).1
  have hlt : (c e).2.1 < (c e).1 := by exact_mod_cast sub_pos.mp hs
  have hle : ((c e).2.1:ℝ) + 1 ≤ (c e).1 := by exact_mod_cast Nat.succ_le_of_lt hlt
  linarith

theorem no_rational_approx (h : BasinGap F R) (c : ℕ → ℕ × ℕ × ℕ)
    (hc : Computable c) (hacc : ∀ e, |rationalValue (c e) - R e| ≤ 1/4) :
    False := by
  refine h.no_approx _ ?_ hacc
  exact ComputablePred.computable_of_manyOneReducible
    ⟨c, hc, fun _ => Iff.rfl⟩ threshold_primrec.computablePred

end BasinGap
end
end Scalar
