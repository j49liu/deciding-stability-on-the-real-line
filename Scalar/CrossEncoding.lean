import Scalar.CrossHit
import Scalar.CrossMachine
import Scalar.CrossSeparation

/-! From the unique complete tuple to two simple roots or none. -/
namespace Scalar.Cross
open Real

variable {ι : Type} [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ} {D L e : ℕ}

theorem high_tails (s : Scale F D L)
    (hf : ∀ k, |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)
    (hu : Set.Subsingleton {k | F e (Penalty.lattice k) = 0}) :
    ∃ M : ℝ, ∀ t, M ≤ |t| → 2 ≤ height F D L e t := by
  by_cases h : ∃ k, F e (Penalty.lattice k) = 0
  · obtain ⟨k,hk⟩ := h
    refine ⟨|Target L e k none|+1,fun t ht => ?_⟩
    by_contra! hn
    obtain ⟨l,hl,hh,-⟩ := near_target s hf hn.le
    have heq : k = l := hu hk hl
    subst l
    have hb : |t-Target L e k none| ≤ 1/4 := hh none
    linarith [abs_sub_abs_le_abs_sub t (Target L e k none)]
  · refine ⟨0,fun t _ => ?_⟩
    by_contra! hn
    obtain ⟨k,hk,-⟩ := near_target s hf hn.le
    exact h ⟨k,hk⟩

theorem two_hits (s : Scale F D L) (hF : SineRing F)
    (hf : ∀ k, |F e (Penalty.lattice k)| < 1 → F e (Penalty.lattice k) = 0)
    (hu : Set.Subsingleton {k | F e (Penalty.lattice k) = 0})
    (hk : ∃ k, F e (Penalty.lattice k) = 0) :
    ∃ a b : ℝ, a < b ∧ height F D L e a = 1 ∧ height F D L e b = 1 := by
  obtain ⟨k,hk⟩ := hk
  obtain ⟨t,-,ht⟩ := low_hit s k hk
  obtain ⟨M,hM⟩ := high_tails s hf hu
  let b := |M| + |t| + 1
  have hp : M ≤ b := by unfold b; linarith [le_abs_self M,abs_nonneg t]
  have hl : -b ≤ t := by unfold b; linarith [neg_le_abs t,abs_nonneg M]
  have hr : t ≤ b := by unfold b; linarith [le_abs_self t,abs_nonneg M]
  have hc := (height_diff hF D L e).continuous
  have h₁ := hM (-b) (hp.trans (by rw [abs_neg]; exact le_abs_self _))
  have h₂ := hM b (hp.trans (le_abs_self _))
  obtain ⟨u,hu',heu⟩ := intermediate_value_Icc' hl hc.continuousOn
    (show 1 ∈ Set.Icc _ _ from ⟨ht.le,by linarith⟩)
  obtain ⟨v,hv',hev⟩ := intermediate_value_Icc hr hc.continuousOn
    (show 1 ∈ Set.Icc _ _ from ⟨ht.le,by linarith⟩)
  refine ⟨u,v,lt_of_lt_of_le (lt_of_le_of_ne hu'.2 ?_) hv'.1,heu,hev⟩
  exact fun heq => ht.ne (heq ▸ heu)

end Scalar.Cross

namespace Scalar
open Scalar.Cross

/-- A single formula with polynomially bounded derivatives before inversion.
For a halting input it has two distinct crossings and at most two in all. -/
theorem five_encoding :
    ∃ H : ℕ → ℝ → ℝ, FiveData H ∧
      (∀ e, Machine.Predicate e → ∃ a b, a < b ∧ H e a = 1 ∧ H e b = 1) ∧
      ∀ e n, Machine.First e n → ∀ t, H e t = 1 → (n:ℝ) < t := by
  obtain ⟨m,F,hF,hf,hfirst,hex,hu⟩ := unique_machine
  obtain ⟨D,L,s⟩ := exists_scale hF
  have hc (e : ℕ) := crossings s hF (hf e) (hu e)
  have htwo (e : ℕ) (h : Machine.Predicate e) := two_hits s hF (hf e) (hu e)
    (by obtain ⟨n,hn⟩ := (Machine.halts_iff_first e).mp h; exact hex e n hn)
  have hstrict (e n : ℕ) (hn : Machine.First e n) (t : ℝ)
      (ht : height F D L e t = 1) : (n:ℝ) < t := by
    obtain ⟨k,hk,hclose,-⟩ := near_target s (hf e) (ht.le.trans (by norm_num))
    have heq := Machine.first_unique hn (hfirst e k hk)
    have hsum : k none ^ 2 ≤ ∑ i, k i ^ 2 :=
      Finset.single_le_sum (f := fun j => k j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hi : n ≤ index L e k := by
      have : k none ≤ k none ^ 2 := by nlinarith
      unfold index
      omega
    have hT : (n:ℝ)+1 ≤ Real.pi * (index L e k:ℝ) := by
      have hi' : (n:ℝ) ≤ index L e k := by exact_mod_cast hi
      have hL : (L:ℝ) ≤ index L e k := by
        exact_mod_cast (show L ≤ index L e k by unfold index; omega)
      nlinarith [Real.pi_gt_three,s.large]
    have hh : |t - Real.pi * (index L e k:ℝ)| ≤ 1/4 := hclose none
    linarith [(abs_le.mp hh).1]
  refine ⟨height F D L, ⟨height_desc hF D L,height_amp hF D L,
    fun e => high_tails s (hf e) (hu e),fun e => (hc e).1,?_,fun e => (hc e).2,?_,?_⟩,htwo,hstrict⟩
  · intro e t ht
    have he := (low_box s (ht.le.trans (by norm_num))).1
    linarith [Nat.cast_nonneg (α := ℝ) e,s.large]
  · intro e he t ht
    obtain ⟨k,hk,-⟩ := near_target s (hf e) (ht.le.trans (by norm_num))
    exact he ((Machine.halts_iff_first e).mpr ⟨_,hfirst e k hk⟩)
  · intro e n hn
    obtain ⟨t,-,-,ht,-⟩ := htwo e ((Machine.halts_iff_first e).mpr ⟨n,hn⟩)
    exact ⟨t,(hstrict e n hn t ht).le,ht⟩

end Scalar
