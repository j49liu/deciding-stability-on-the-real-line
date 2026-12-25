import Scalar.GermSyntax

/-!
# Tame terms on a tube at a fixed angle center

Membership records a bound on exponential nesting and an optional set of
allowed exponents. Bounded trigonometric arguments, division by eventually
nonzero denominators and equality of germs are part of the closure rules.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Set
open scoped Topology

abbrev Ang (d : ℕ) := Fin d → ℝ
abbrev Point (d : ℕ) := ℝ × Ang d
abbrev Term (d : ℕ) := Point d → ℝ

variable {d : ℕ} {c : Ang d} {h k : ℕ} {A B : Term d} {S S' : Set (Term d)}

def tube (c : Ang d) : Filter (Point d) := atTop ×ˢ 𝓝 c

instance : (tube c).NeBot := by unfold tube; infer_instance

def env (p : Point d) : MExpr.Point
  | 0 => p.1
  | i+1 => if hi : i < d then p.2 ⟨i,hi⟩ else 0

def Bounded (c : Ang d) (A : Term d) : Prop :=
  ∃ B : ℝ, ∀ᶠ p in tube c, |A p| ≤ B

def Grows (c : Ang d) (A : Term d) : Prop :=
  ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ p in tube c, C * p.1 ^ η ≤ A p

inductive TameWithin (c : Ang d) (S : Set (Term d)) : ℕ → Term d → Prop
  | rat {h : ℕ} (q : ℚ) : TameWithin c S h (fun _ => q)
  | power {h : ℕ} (q : ℚ) : TameWithin c S h (fun p => p.1 ^ (q : ℝ))
  | sinAngle {h : ℕ} (i : Fin d) : TameWithin c S h (fun p => Real.sin (p.2 i))
  | cosAngle {h : ℕ} (i : Fin d) : TameWithin c S h (fun p => Real.cos (p.2 i))
  | add {h : ℕ} {A B : Term d} (ha : TameWithin c S h A) (hb : TameWithin c S h B) : TameWithin c S h (A+B)
  | sub {h : ℕ} {A B : Term d} (ha : TameWithin c S h A) (hb : TameWithin c S h B) : TameWithin c S h (A-B)
  | mul {h : ℕ} {A B : Term d} (ha : TameWithin c S h A) (hb : TameWithin c S h B) : TameWithin c S h (A*B)
  | div {h : ℕ} {A B : Term d} (ha : TameWithin c S h A) (hb : TameWithin c S h B)
      (hn : ∀ᶠ p in tube c, B p ≠ 0) : TameWithin c S h (A/B)
  | sin {h : ℕ} {A : Term d} (ha : TameWithin c S h A) (hb : Bounded c A) :
      TameWithin c S h (fun p => Real.sin (A p))
  | cos {h : ℕ} {A : Term d} (ha : TameWithin c S h A) (hb : Bounded c A) :
      TameWithin c S h (fun p => Real.cos (A p))
  | exp {h : ℕ} {A : Term d} (ha : TameWithin c S h A) (hs : A ∈ S) :
      TameWithin c S (h+1) (fun p => Real.exp (A p))
  | congr {h : ℕ} {A B : Term d} (ha : TameWithin c S h A) (he : A =ᶠ[tube c] B) : TameWithin c S h B

abbrev Tame (c : Ang d) := TameWithin c Set.univ

namespace TameWithin

theorem mono (ha : TameWithin c S h A) (hs : S ⊆ S') (hk : h ≤ k) :
    TameWithin c S' k A := by
  induction ha generalizing k with
  | rat q => exact .rat q
  | power q => exact .power q
  | sinAngle i => exact .sinAngle i
  | cosAngle i => exact .cosAngle i
  | add _ _ ia ib => exact (ia hk).add (ib hk)
  | sub _ _ ia ib => exact (ia hk).sub (ib hk)
  | mul _ _ ia ib => exact (ia hk).mul (ib hk)
  | div _ _ hn ia ib => exact (ia hk).div (ib hk) hn
  | sin _ hb ia => exact (ia hk).sin hb
  | cos _ hb ia => exact (ia hk).cos hb
  | exp _ hm ia =>
    cases k with
    | zero => omega
    | succ k => exact (ia (Nat.succ_le_succ_iff.mp hk)).exp (hs hm)
  | congr _ he ia => exact (ia hk).congr he

theorem finite (ha : TameWithin c S h A) :
    ∃ F : Set (Term d), F.Finite ∧ F ⊆ S ∧ TameWithin c F h A := by
  induction ha with
  | rat q => exact ⟨∅,finite_empty,empty_subset _,.rat q⟩
  | power q => exact ⟨∅,finite_empty,empty_subset _,.power q⟩
  | sinAngle i => exact ⟨∅,finite_empty,empty_subset _,.sinAngle i⟩
  | cosAngle i => exact ⟨∅,finite_empty,empty_subset _,.cosAngle i⟩
  | add _ _ ia ib | sub _ _ ia ib | mul _ _ ia ib | div _ _ _ ia ib =>
    obtain ⟨F,hF,hf,h₁⟩ := ia
    obtain ⟨G,hG,hg,h₂⟩ := ib
    have h₃ := h₁.mono (subset_union_left (t := G)) le_rfl
    have h₄ := h₂.mono (subset_union_right (s := F)) le_rfl
    refine ⟨F ∪ G,hF.union hG,union_subset hf hg,?_⟩
    first | exact h₃.add h₄ | exact h₃.sub h₄ | exact h₃.mul h₄ | exact h₃.div h₄ ‹_›
  | sin _ hb ia | cos _ hb ia =>
    obtain ⟨F,hF,hf,h₁⟩ := ia
    exact ⟨F,hF,hf,by first | exact h₁.sin hb | exact h₁.cos hb⟩
  | exp _ hm ia =>
    obtain ⟨F,hF,hf,h₁⟩ := ia
    exact ⟨_,hF.insert _,insert_subset hm hf,
      (h₁.mono (subset_insert _ _) le_rfl).exp (mem_insert _ _)⟩
  | congr _ he ia =>
    obtain ⟨F,hF,hf,h₁⟩ := ia
    exact ⟨F,hF,hf,h₁.congr he⟩

theorem zero : TameWithin c S h 0 := by simpa using! (rat (c := c) (S := S) (h := h) 0)

theorem neg (ha : TameWithin c S h A) : TameWithin c S h (-A) := by
  simpa using (zero.sub ha)

theorem smul (q : ℚ) (ha : TameWithin c S h A) : TameWithin c S h (q • A) := by
  convert (rat q).mul ha using 1

def space (c : Ang d) (S : Set (Term d)) (h : ℕ) : Submodule ℚ (Term d) where
  carrier := {A | TameWithin c S h A}
  zero_mem' := zero
  add_mem' := add
  smul_mem' := fun q _ h => smul q h

end TameWithin

theorem Bounded.of_tendsto {a : ℝ} (h : Tendsto A (tube c) (𝓝 a)) : Bounded c A :=
  ⟨|a| + 1,h.abs.eventually (ge_mem_nhds (by linarith))⟩

theorem Grows.tendsto (h : Grows c A) : Tendsto A (tube c) atTop := by
  obtain ⟨C,η,hC,hη,he⟩ := h
  exact tendsto_atTop_mono' _ he (((tendsto_rpow_atTop hη).comp
    tendsto_fst).const_mul_atTop hC)

theorem Grows.not_bounded (h : Grows c A) : ¬Bounded c A := by
  rintro ⟨B,hB⟩
  obtain ⟨p,hp,hp'⟩ := (hB.and (h.tendsto.eventually (eventually_gt_atTop B))).exists
  exact hp'.not_ge ((le_abs_self _).trans hp)

def boundedSpace (c : Ang d) : Submodule ℚ (Term d) where
  carrier := {A | Bounded c A}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,ha⟩ ⟨b,hb⟩
    refine ⟨a+b,?_⟩
    filter_upwards [ha,hb] with p hf hg
    exact (abs_add_le _ _).trans (add_le_add hf hg)
  smul_mem' := by
    rintro q f ⟨a,ha⟩
    refine ⟨|(q:ℝ)| * a,?_⟩
    filter_upwards [ha] with p hp
    simpa [Rat.smul_def,abs_mul] using mul_le_mul_of_nonneg_left hp (abs_nonneg (q:ℝ))

theorem Bounded.neg (h : Bounded c A) : Bounded c (-A) := (boundedSpace c).neg_mem h

end Scalar.Tail.Asymptotic
