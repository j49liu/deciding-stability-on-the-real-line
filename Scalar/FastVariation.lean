import Scalar.FastMixed
import Scalar.FastPrimitive

/-! Variation in a fastest block, by strong induction on exponential height. -/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Topology

variable {d n : ℕ} {c : Ang d} {h j k : ℕ} {F G H U : Term d} {i : Fin d}
  {D : Point d → Point d} {e : Ang n →L[ℝ] Ang d} {v : Ang n} {q : ℚ}

/-- Leading factors supplied by the height induction for tame expressions. -/
def Factors (c : Ang d) : Prop := ∀ h G, Tame c h G → Unbounded c G →
  ∃ (q : ℚ) (j k : ℕ) (H U : Term d) (b : ℝ), (H = 0 ∨ j < h) ∧ Tame c j H ∧ Tame c k U ∧
    Tendsto U (tube c) (𝓝 b) ∧ b ≠ 0 ∧ G =ᶠ[tube c] scale q H * U

def SpansBlock (e : Ang n →L[ℝ] Ang d) (J : Finset (Fin d)) :=
  (∀ i ∈ J, ∃ z, e z = axis i) ∧ ∀ z i, i ∉ J → e z i = 0

theorem Trichotomy.limit (hc : Trichotomy c) (hu : Tame c k U) {b : ℝ}
    (hl : Tendsto U (tube c) (𝓝 b)) :
    ∃ a, Coefficient c a ∧ AnalyticAt ℝ a c ∧ LocalLimits c U a ∧ a c = b := by
  obtain ⟨a,h1,h2,h3⟩ := hc.bounded hu (Bounded.of_tendsto hl)
  exact ⟨a,h1,h2,h3,tendsto_nhds_unique h3.center hl⟩

theorem refactor (hc : Trichotomy c) (hh : Tame c j H) (hu : Tame c k U) {b : ℝ}
    (hl : Tendsto U (tube c) (𝓝 b)) (hne : b ≠ 0) (he : G =ᶠ[tube c] scale q H * U)
    {A : Term d} (ha : Tame c j A) (hb : Bounded c (H-A)) :
    ∃ (m : ℕ) (V : Term d) (a : Ang d → ℝ), Tame c m V ∧ G =ᶠ[tube c] scale q A * V ∧
      Coefficient c a ∧ AnalyticAt ℝ a c ∧ LocalLimits c V a ∧ a c ≠ 0 := by
  obtain ⟨u,_,_,hl'⟩ := hc.bounded (hh.sub ha) hb
  let V := U * (fun p => Real.exp ((H-A) p))
  have hv : Tame c (max k (j+1)) V := (hu.mono (Set.Subset.refl _) (le_max_left _ _)).mul
    (((hh.sub ha).exp trivial).mono (Set.Subset.refl _) (le_max_right _ _))
  obtain ⟨a,h1,h2,h3,h4⟩ := hc.limit hv (hl.mul hl'.center.rexp)
  refine ⟨_,V,a,hv,?_,h1,h2,h3,h4.symm ▸ mul_ne_zero hne (Real.exp_ne_zero _)⟩
  filter_upwards [he] with p hp
  simp only [hp,V,Pi.mul_apply,scale,Pi.sub_apply,Real.exp_sub]
  field_simp

theorem Fast.variation (hd : Fast c D e v) (hc : Trichotomy c) (hfct : Factors c)
    {J : Finset (Fin d)} (hj : SpansBlock e J)
    (hf : Tame c h F) (hb : Bounded c (along D F)) :
    ∀ i ∈ J, Bounded c (along (turn (axis i)) F) := by
  induction h using Nat.strong_induction_on generalizing F with
  | h h ih =>
    intro i hi
    let G := along (turn (axis i)) F
    have hg := hf.angleD i
    rcases hc _ G hg with ⟨_,_,_,hl⟩|hn
    · exact Bounded.of_tendsto hl.center
    have hdg := hd.bounded_mixed hc hf hb i (hj.1 i hi)
    obtain ⟨q,j,k,H,U,b,hlt,hh,hu,hl,hne,he⟩ := hfct h G hg hn
    obtain ⟨u,_,ha,hu',hval⟩ := hc.limit hu hl
    have hlim := (hd.log_limits hc hg hh hu hdg hn he hu' ha (hval ▸ hne)).self_of_nhds
    simp only [map_zero,add_zero] at hlim
    have hh' : ∀ i ∈ J, Bounded c (along (turn (axis i)) H) := by
      rcases hlt with hz|hlt
      · subst H; intro i hi; exact ⟨0,by simp [along]⟩
      · exact ih j hlt hh (Bounded.of_tendsto hlim)
    obtain ⟨A,hat,hb',hi'⟩ := rational_freeze hh J hh'
    have hind : Fixed e A := fun p z => hi' p (e z) (hj.2 z)
    obtain ⟨m,V,a,hv,he',h1,h2,h3,h4⟩ := refactor hc hh hu hl hne he hat hb'
    have hr := hd.log_rigid hc hg hat hv hdg hn he' hind h3 h2 h4 h1
    apply False.elim
    apply h4
    refine derivative_scaled hc hf hat hind (hj.1 i hi) he' ?_
    filter_upwards [hr,(shift_small c e).eventually h3] with z hz ht
    rwa [hz] at ht

end Scalar.Tail.Asymptotic
