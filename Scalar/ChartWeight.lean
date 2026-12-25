import Scalar.ChartAlgebra

/-!
# Ordering the monomials of a separated space

A weight consists of a rational number and an exponent. Its value is
the negative logarithm of a monomial. Every nonzero value eventually
dominates a positive multiple of log time in absolute value. The sign
determines a total order compatible with addition and rational scaling.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Real
open scoped Topology

variable {d : ℕ} {c : Ang d} {L : Submodule ℚ (Term d)}

def Separated (c : Ang d) (L : Submodule ℚ (Term d)) : Prop :=
  ∀ E ∈ L, E ≠ 0 → Grows c E ∨ Grows c (-E)

def Weight (_ : Separated c L) := ℚ × L

namespace Weight

variable {hs : Separated c L}

instance : AddCommGroup (Weight hs) := inferInstanceAs (AddCommGroup (ℚ × L))
instance : Module ℚ (Weight hs) := inferInstanceAs (Module ℚ (ℚ × L))
instance [Module.Finite ℚ L] : Module.Finite ℚ (Weight hs) :=
  inferInstanceAs (Module.Finite ℚ (ℚ × L))

def index (hs : Separated c L) (a : ℚ) (E : L) : Weight hs := (a,E)

def logVal (w : Weight hs) (p : Point d) : ℝ :=
  ((w : ℚ × L).1 : ℝ) * log p.1 + (w : ℚ × L).2.val p

@[simp] theorem logVal_zero (p : Point d) : logVal (0 : Weight hs) p = 0 := by
  change ((0 : ℚ) : ℝ) * log p.1 + 0 = 0
  simp

theorem logVal_add (v w : Weight hs) (p : Point d) :
    logVal (v+w) p = logVal v p + logVal w p := by
  change (((v : ℚ × L).1 + (w : ℚ × L).1 : ℚ) : ℝ) * log p.1 +
    ((v : ℚ × L).2.val p + (w : ℚ × L).2.val p) = _
  rw [Rat.cast_add]
  unfold logVal
  ring

theorem logVal_neg (w : Weight hs) (p : Point d) : logVal (-w) p = -logVal w p := by
  exact eq_neg_of_add_eq_zero_left (by rw [← logVal_add,neg_add_cancel,logVal_zero])

theorem logVal_sub (v w : Weight hs) (p : Point d) :
    logVal (v-w) p = logVal v p - logVal w p := by
  rw [sub_eq_add_neg,logVal_add,logVal_neg,sub_eq_add_neg]

theorem logVal_smul (a : ℚ) (w : Weight hs) (p : Point d) :
    logVal (a • w) p = a * logVal w p := by
  change ((a * (w : ℚ × L).1 : ℚ) : ℝ) * log p.1 + a • (w : ℚ × L).2.val p = _
  rw [Rat.cast_mul,Rat.smul_def]
  unfold logVal
  ring

def Dominates (w : Weight hs) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in tube c, r * log p.1 ≤ logVal w p

theorem Dominates.of_grows {a : ℚ} {E : L} (hE : Grows c E.val) :
    Dominates (index hs a E) := by
  obtain ⟨C,η,hC,hη,h⟩ := hE
  have hr : ∀ᶠ t : ℝ in atTop, (1-a) * log t ≤ C * t ^ η := by
    have hl := ((isLittleO_log_rpow_atTop hη).const_mul_left (1-(a : ℝ))).bound hC
    filter_upwards [hl,eventually_gt_atTop 0] with t ht ht'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos ht' η)] at ht
    exact (le_abs_self _).trans ht
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h,(show Tendsto Prod.fst (tube c) atTop from tendsto_fst).eventually hr]
    with p hp hp'
  change 1 * log p.1 ≤ a * log p.1 + E.val p
  linarith

theorem Dominates.of_rat {a : ℚ} (ha : 0 < a) : Dominates (index hs a 0) := by
  refine ⟨a,by exact_mod_cast ha,Eventually.of_forall fun p => ?_⟩
  exact le_of_eq (add_zero _).symm

theorem dichotomy (w : Weight hs) (hw : w ≠ 0) :
    Dominates w ∨ Dominates (-w) := by
  obtain ⟨a,E⟩ := w
  by_cases h : E.val = 0
  · obtain rfl : E = 0 := Subtype.ext h
    have ha : a ≠ 0 := by rintro rfl; exact hw rfl
    rcases ha.lt_or_gt with h|h
    · right
      change Dominates (index hs (-a) (-0))
      rw [neg_zero]
      exact Dominates.of_rat (neg_pos.mpr h)
    · exact Or.inl (Dominates.of_rat h)
  · rcases hs E.val E.property h with h'|h'
    · exact Or.inl (Dominates.of_grows h')
    · exact Or.inr (Dominates.of_grows (a := -a) (E := -E) h')

theorem Dominates.near {w : Weight hs} (h : Dominates w) :
    ∀ᶠ y in 𝓝 c, Tendsto (logVal w) (tube y) atTop := by
  obtain ⟨a,ha,hw⟩ := h
  filter_upwards [tube_near hw] with y hy
  exact tendsto_atTop_mono' _ hy ((tendsto_log_atTop.comp tendsto_fst).const_mul_atTop ha)

theorem Dominates.pos {w : Weight hs} (h : Dominates w) :
    ∀ᶠ p in tube c, 0 < logVal w p :=
  h.near.self_of_nhds.eventually (eventually_gt_atTop 0)

theorem compare_logVal (v w : Weight hs) (h : v ≠ w) :
    (∀ᶠ p in tube c, logVal v p < logVal w p) ∨
    (∀ᶠ p in tube c, logVal w p < logVal v p) := by
  rcases dichotomy (w-v) (sub_ne_zero.mpr h.symm) with h'|h'
  · exact Or.inl (by simpa [logVal_sub] using h'.pos)
  · exact Or.inr (by simpa [logVal_sub,logVal_neg] using h'.pos)

instance : LinearOrder (Weight hs) where
  le v w := ∀ᶠ p in tube c, logVal v p ≤ logVal w p
  le_refl _ := Eventually.of_forall fun _ => le_rfl
  le_trans _ _ _ h k := (h.and k).mono fun _ a => a.1.trans a.2
  le_antisymm v w h k := by
    by_contra hn
    rcases compare_logVal v w hn with h'|h'
    · obtain ⟨_,a,b⟩ := (h'.and k).exists
      exact a.not_ge b
    · obtain ⟨_,a,b⟩ := (h'.and h).exists
      exact a.not_ge b
  le_total v w := by
    by_cases he : v = w
    · subst w
      exact Or.inl (Eventually.of_forall fun _ => le_rfl)
    exact (compare_logVal v w he).imp
      (fun h => h.mono fun _ hp => hp.le) (fun h => h.mono fun _ hp => hp.le)
  toDecidableLE := Classical.decRel _

theorem le_iff (v w : Weight hs) :
    v ≤ w ↔ ∀ᶠ p in tube c, logVal v p ≤ logVal w p := Iff.rfl

instance : IsOrderedAddMonoid (Weight hs) where
  add_le_add_left v w h u := by
    rw [le_iff] at h ⊢
    filter_upwards [h] with p hp
    rw [logVal_add,logVal_add]
    exact add_le_add_left hp _

instance : PosSMulMono ℚ (Weight hs) where
  smul_le_smul_of_nonneg_left a ha v w h := by
    rw [le_iff] at h ⊢
    filter_upwards [h] with p hp
    rw [logVal_smul,logVal_smul]
    exact mul_le_mul_of_nonneg_left hp (by exact_mod_cast ha)

theorem dominates_iff {w : Weight hs} : Dominates w ↔ 0 < w := by
  constructor
  · intro h
    apply lt_of_not_ge
    rw [le_iff]
    intro hn
    obtain ⟨p,hp,hp'⟩ := (h.pos.and hn).exists
    rw [logVal_zero] at hp'
    exact hp.not_ge hp'
  · intro h
    rcases dichotomy w h.ne' with h'|h'
    · exact h'
    · exfalso
      apply h.not_ge
      rw [le_iff]
      simpa [logVal_neg] using (h'.pos.mono fun _ hp => hp.le)

end Weight
end Scalar.Tail.Asymptotic
