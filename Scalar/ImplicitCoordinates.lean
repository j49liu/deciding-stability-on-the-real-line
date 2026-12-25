import Scalar.ImplicitFractions

/-!
# One algebraically dependent coordinate

Take a lattice basis of the lifted arguments and evaluate it at the
given point. Its exponentials and the real variable generate the
coordinate ring. Schanuel leaves at most one algebraic dependence.
-/

noncomputable section
namespace Scalar.Implicit
open IntermediateField

variable {x : ℝ} {s : Set R} {D : Alg}

theorem lattice (hs : s.Finite) (hf : Free x s) :
    ∃ (n : ℕ) (b : Fin n → R), LinearIndependent ℚ (atPoint x ∘ b) ∧
      (∀ i, b i ∈ Submodule.span ℤ s) ∧
      s ⊆ Submodule.span ℤ (Set.range b) := by
  let V := Submodule.span ℤ s
  have : Module.Finite ℤ V := Module.Finite.span_of_finite ℤ hs
  have : Module.IsTorsionFree ℤ V := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro z v h
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    apply Subtype.ext
    apply ext
    intro t
    have hh : atPoint t (z • v.val) = 0 := by rw [show z • v.val = 0 from congrArg V.subtype h,map_zero]
    rw [map_zsmul,zsmul_eq_mul] at hh
    simpa [hz] using hh
  let B := Module.finBasis ℤ V
  let φ := ((atPoint x).toLinearMap.restrictScalars ℤ).comp V.subtype
  have hi : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (hf a.val (Submodule.span_le_restrictScalars ℤ ℚ s a.property) ha)
  refine ⟨_,V.subtype ∘ B,(LinearIndependent.iff_fractionRing ℤ ℚ).mp
    (B.linearIndependent.map' φ hi),fun i => (B i).property,?_⟩
  intro a ha
  let u : V := ⟨a,Submodule.subset_span ha⟩
  have hu := congrArg V.subtype (B.sum_repr u)
  rw [map_sum] at hu
  change u.val ∈ _
  rw [← show ∑ i, V.subtype (B.repr u i • B i) = u.val from hu]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem ex_zero : ex 0 = 1 := by apply ext; intro; simp

theorem Closed.ex_span (hc : Closed x D) (h : ∀ a ∈ s, ex a ∈ D) :
    ∀ a ∈ Submodule.span ℤ s, ex a ∈ D := by
  intro a ha
  refine Submodule.span_induction (p := fun a _ => ex a ∈ D)
    h (by rw [ex_zero]; exact D.one_mem) ?_ ?_ ha
  · intro u v _ _ hu hv
    rw [ex_add]
    exact D.mul_mem hu hv
  · intro z u _ hu
    have hn : ex (-u) ∈ D :=
      hc.2 1 (ex u) _ D.one_mem hu (by simp [Complex.exp_ne_zero])
        (by rw [mul_comm]; exact ex_neg u)
    induction z using Int.induction_on with
    | zero => rw [zero_zsmul,ex_zero]; exact D.one_mem
    | succ i ih => rw [add_smul,one_smul,ex_add]; exact D.mul_mem ih hu
    | pred i ih => rw [sub_smul,one_smul,sub_eq_add_neg,ex_add]; exact D.mul_mem ih hn

variable {n : ℕ}

def coords (b : Fin n → R) : Option (Fin n) → R
  | none => X
  | some i => ex (b i)

theorem dimension (sc : Schanuel) {b : Fin n → R}
    (hi : LinearIndependent ℚ (atPoint x ∘ b))
    (hb : ∀ i, atPoint x (b i) ∈ adjoin GaussQ (Set.range (atPoint x ∘ coords b))) :
    (Fintype.card (Option (Fin n)) : Cardinal) ≤
      Algebra.trdeg GaussQ (adjoin GaussQ (Set.range (atPoint x ∘ coords b))) + 1 := by
  let E := adjoin GaussQ (Set.range (atPoint x ∘ coords b))
  have hsub : adjoin ℚ (Set.range (atPoint x ∘ b) ∪
      Set.range (Complex.exp ∘ (atPoint x ∘ b))) ≤ E.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact hb i
    · exact subset_adjoin GaussQ _ (Set.mem_range_self (some i))
  have h := (sc _ _ hi).trans (trdeg_le_of_injective (inclusion hsub) (inclusion_injective _))
  have : Algebra.IsAlgebraic ℚ GaussQ := gaussQ_algebraic
  have : FaithfulSMul GaussQ E :=
    (faithfulSMul_iff_algebraMap_injective GaussQ E).mpr (algebraMap GaussQ E).injective
  have ht := trdeg_add_eq ℚ GaussQ (A := E)
  rw [trdeg_eq_zero, zero_add] at ht
  rw [Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (h.trans_eq ht.symm) _


theorem eval_fraction {I : Ideal R} (v : Vanish x I) {b : Fin n → R}
    {f : R} (h : f ∈ fractions x (Algebra.adjoin GaussQ (Set.range (coords b))) I) :
    atPoint x f ∈ adjoin GaussQ (Set.range (atPoint x ∘ coords b)) := by
  let E := adjoin GaussQ (Set.range (atPoint x ∘ coords b))
  have hsub : Algebra.adjoin GaussQ (Set.range (coords b)) ≤
      E.toSubalgebra.comap (atPoint x) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin GaussQ _ (Set.mem_range_self i)
  obtain ⟨d,hd,c,hc,h1,h2⟩ := h
  have he := v _ h2
  rw [map_sub,map_mul,sub_eq_zero] at he
  rw [← mul_div_cancel_left₀ (atPoint x f) h1,he]
  exact E.div_mem (hsub hc) (hsub hd)

def defects (l : Set R) := Ideal.span (errorTerm '' l)

theorem defects_vanish {l : Set R} (h : ∀ a ∈ l, atPoint x a = 0) :
    Vanish x (defects l) := by
  suffices defects l ≤ RingHom.ker (atPoint x).toRingHom from fun a ha => this ha
  apply Ideal.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  change atPoint x (errorTerm u) = 0
  simp [errorTerm,h u hu]

def Divides (x : ℝ) (l : Set R) (P f : R) : Prop :=
  ∃ d c : R, atPoint x d ≠ 0 ∧ d * f - c * P ∈ defects l

/-- A single relation controls both input expressions and every
argument difference. -/
theorem common_factor (sc : Schanuel) {F G : Expr} (hF : F.Everywhere) (hG : G.Everywhere)
    (hf : F.eval x = 0) (hg : G.eval x = 0) :
    ∃ (l : Set R) (P : R), l.Finite ∧ (∀ a ∈ l, atPoint x a = 0) ∧
      atPoint x P = 0 ∧ Divides x l P (term hF) ∧ Divides x l P (term hG) ∧
      ∀ a ∈ l, Divides x l P a := by
  obtain ⟨s,l,hs,hl,hfr,hlv,h⟩ := ((Plan.init x).expr hF).expr hG
  obtain ⟨n,b,hi,hb,hsb⟩ := lattice hs hfr
  let B := Algebra.adjoin GaussQ (Set.range (coords b))
  let D := fractions x B (defects l)
  have hv := defects_vanish hlv
  have hc : Closed x D :=
    fractions_closed hv (Algebra.subset_adjoin ⟨none,rfl⟩)
  have hs' : ∀ a ∈ s, ex a ∈ D := by
    apply fun a ha => hc.ex_span (s := Set.range b) ?_ a (hsb ha)
    rintro _ ⟨i,rfl⟩
    exact Fraction.of_mem (Algebra.subset_adjoin ⟨some i,rfl⟩)
  obtain ⟨h1,h2,⟨_,h3⟩,h4⟩ := h D hc hs' (fun a ha =>
    Fraction.of_ideal (Ideal.subset_span ⟨a,ha,rfl⟩))
  have ht := dimension sc hi fun i =>
    eval_fraction hv (b := b) (f := b i)
      (span_mem h1 _ (Submodule.span_le_restrictScalars ℤ ℚ s (hb i)))
  obtain ⟨P,hP,hp⟩ := fractions_principal hv (coords b) ht
  exact ⟨l,P,hl,hlv,hP,hp _ h3 (by simp [hf]),hp _ h4 (by simp [hg]),
    fun a ha => hp _ (h2 ha) (hlv a ha)⟩

end Scalar.Implicit
