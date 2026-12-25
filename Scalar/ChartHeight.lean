import Scalar.ChartModel

/-!
# Induction on the exponential height

At each step take a complement to bounded terms among the available
arguments of smaller height. Extend the previous choice of complement
so all lower-height charts remain usable. In particular the bounded
remainder at an exponential gate can be handled at the previous height.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter
open scoped Topology

variable {d : ℕ} {c : Ang d} {L : Submodule ℚ (Term d)} {S : Set (Term d)}
  {A : Term d} {h : ℕ}

theorem extend_complement {U B V : Submodule ℚ (Term d)} (hUV : U ≤ V) (h : Disjoint U B) :
    ∃ W : Submodule ℚ (Term d), U ≤ W ∧ W ≤ V ∧ Disjoint W B ∧ V ≤ W ⊔ B := by
  let D := U ⊔ (V ⊓ B)
  have hUD : U ≤ D := le_sup_left
  have hDV : D ≤ V := sup_le hUV inf_le_left
  obtain ⟨X,hX⟩ := D.exists_isCompl
  let W := U ⊔ (X ⊓ V)
  have hWV : W ≤ V := sup_le hUV inf_le_right
  refine ⟨W,le_sup_left,hWV,?_,?_⟩
  · have hWD : W ⊓ B ≤ D := (inf_le_inf_right B hWV).trans le_sup_right
    have hWU : W ⊓ B ≤ U := calc
      _ ≤ (U ⊔ X) ⊓ D := le_inf (inf_le_left.trans (sup_le_sup_left inf_le_left _)) hWD
      _ = U := by rw [sup_inf_assoc_of_le X hUD,hX.symm.inf_eq_bot,sup_bot_eq]
    rw [disjoint_iff]
    exact bot_unique ((le_inf hWU inf_le_right).trans h.le_bot)
  · have he : W ⊔ (V ⊓ B) = V := by
      unfold W
      rw [sup_right_comm,← sup_inf_assoc_of_le X hDV,hX.sup_eq_top,top_inf_eq]
    exact (le_of_eq he.symm).trans (sup_le_sup_left inf_le_right _)

def available (c : Ang d) (S : Set (Term d)) (h : ℕ) : Submodule ℚ (Term d) :=
  Submodule.span ℚ {E | E ∈ S ∧ ∃ k < h, TameWithin c S k E}

theorem available_mono : available c S h ≤ available c S (h+1) := by
  apply Submodule.span_mono
  rintro E ⟨hE,k,hk,ht⟩
  exact ⟨hE,k,by omega,ht⟩

theorem available_tame : available c S (h+1) ≤ TameWithin.space c S h := by
  apply Submodule.span_le.mpr
  rintro E ⟨_,k,hk,ht⟩
  exact ht.mono Set.Subset.rfl (Nat.le_of_lt_succ hk)

theorem available_support : available c S h ≤ Submodule.span ℚ S :=
  Submodule.span_mono fun _ h => h.1

theorem available_finite (hs : S.Finite) (hl : L ≤ available c S h) : Module.Finite ℚ L := by
  let := Module.Finite.span_of_finite ℚ hs
  have hh := hl.trans available_support
  exact Module.Finite.of_injective (Submodule.inclusion hh) (Submodule.inclusion_injective hh)

theorem Separated.disjoint (h : Separated c L) : Disjoint L (boundedSpace c) := by
  apply Submodule.disjoint_def.mpr
  intro E hE hb
  by_contra hn
  rcases h E hE hn with hp|hp
  · exact hp.not_bounded hb
  · exact hp.not_bounded (Bounded.neg hb)

theorem separated_bot (c : Ang d) : Separated c ⊥ := by
  intro E he hn
  exact (hn (by simpa using he)).elim

theorem TameWithin.build (hc : Good c) (hs : Separated c L) [Module.Finite ℚ L]
    (N : ℕ) (hexp : ∀ E, E ∈ available c S N →
      Rep c (Weight.model hs) (fun p => Real.exp (E p)))
    (ha : TameWithin c S h A) (hh : h ≤ N) : Rep c (Weight.model hs) A := by
  have hm := Weight.scales hs
  induction ha with
  | rat q => exact (Charted.rat q).rep hm
  | power q => exact Weight.power hs q
  | sinAngle i => exact (Charted.sinAngle i).rep hm
  | cosAngle i => exact (Charted.cosAngle i).rep hm
  | add _ _ i j => exact (i hh).add (j hh) hm
  | sub _ _ i j => exact (i hh).sub (j hh) hm
  | mul _ _ i j => exact (i hh).mul (j hh) hm
  | div _ _ hn i j => exact (i hh).div (j hh) hc hm hn
  | sin _ hb i => exact ((i hh).of_bounded hc hm hb).sin.rep hm
  | cos _ hb i => exact ((i hh).of_bounded hc hm hb).cos.rep hm
  | exp ha he => exact hexp _ (Submodule.subset_span ⟨he,_,hh,ha⟩)
  | congr _ he i => exact (i hh).congr he

/-- A single ordered space supports all tame terms at this height
whose exponential arguments come from the given finite set. -/
theorem height (hc : Good c) (hS : S.Finite) (h : ℕ) :
    ∃ L : Submodule ℚ (Term d), L ≤ available c S h ∧ ∃ hs : Separated c L,
      ∀ E, TameWithin c S h E → Rep c (Weight.model hs) E := by
  induction h with
  | zero =>
    refine ⟨⊥,bot_le,separated_bot c,fun E he => he.build hc _ 0 ?_ le_rfl⟩
    intro A ha
    have hz : available c S 0 = ⊥ := by simp [available]
    rw [hz] at ha
    exact Weight.exponential _ A ha
  | succ h ih =>
    obtain ⟨L,hL,hs,hr⟩ := ih
    let := available_finite hS hL
    have hm := Weight.scales hs
    obtain ⟨W,hlw,hw,hd,hw'⟩ :=
      extend_complement (hL.trans available_mono) hs.disjoint
    have hsep : Separated c W := by
      intro E he hn
      have ht : TameWithin c S h E := available_tame (hw he)
      rcases (hr E ht).classify hc hm with hb|hg
      · exact (hn (Submodule.disjoint_def.mp hd E he (hb.bounded hm))).elim
      · exact hg
    let := available_finite hS hw
    have hm' := Weight.scales hsep
    refine ⟨W,hw,hsep,fun E he => he.build hc hsep (h+1) ?_ le_rfl⟩
    intro E hE
    obtain ⟨D,hD,R,hR,rfl⟩ := Submodule.mem_sup.mp (hw' hE)
    have ht : TameWithin c S h R := by
      have h1 : TameWithin c S h (D+R) := available_tame hE
      have h2 : TameWithin c S h D := available_tame (hw hD)
      simpa using h1.sub h2
    have hcR := (hr R ht).of_bounded hc hm hR
    have hx : Charted c (Weight.model hsep) R := hcR.extend (Weight.extend hlw)
    apply ((Weight.exponential hsep D hD).mul (hx.exp.rep hm') hm').congr
    exact Eventually.of_forall fun p => (Real.exp_add _ _).symm

end Scalar.Tail.Asymptotic
