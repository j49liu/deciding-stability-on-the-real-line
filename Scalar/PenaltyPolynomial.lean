import Scalar.PenaltyLattice
import Scalar.Ring

/-!
# Homogenizing a polynomial at a scaled lattice

We clear powers of π by introducing a distinguished real coordinate.
All coefficients of the resulting expression remain integers. Every integer
variable other than the fixed parameter represents a natural number, enforced
by the squaring transformation in `Penalty.lift`.
-/

noncomputable section

namespace Scalar

open Real

variable {m : ℕ}

/-- Evaluate a polynomial on the input pair and its auxiliary witnesses. -/
def penaltyEval (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (e n : ℕ) (w : Fin m → ℕ) : ℤ :=
  MvPolynomial.eval (Sum.elim (fun i => (![e,n] i : ℤ)) (fun j => (w j : ℤ))) P

namespace Penalty

variable {ι σ : Type}

private theorem homogenize {v : ℕ → (ι → ℕ) → σ → ℤ}
    (hv : ∀ i, ∃ F : ℕ → (Option ι → ℝ) → ℝ, SineRing F ∧
      ∀ e k, F e (lattice k) = π * (v e k i : ℝ))
    (P : MvPolynomial σ ℤ) :
    ∃ (a : ℕ) (F : ℕ → (Option ι → ℝ) → ℝ), SineRing F ∧
      ∀ e k, F e (lattice k) = π ^ a * (MvPolynomial.eval (v e k) P : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,_,SineRing.const c,?_⟩
    intro e k
    simp
  | add P Q hP hQ =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨b,G,hG,hg⟩ := hQ
    refine ⟨a+b,_,(hF.mul ((SineRing.coord none).pow b)).add
      (hG.mul ((SineRing.coord none).pow a)),?_⟩
    intro e k
    rw [hf,hg,map_add,Int.cast_add,pow_add,lattice]
    ring
  | mul_X P i hP =>
    obtain ⟨a,F,hF,hf⟩ := hP
    obtain ⟨G,hG,hg⟩ := hv i
    refine ⟨a+1,_,hF.mul hG,?_⟩
    intro e k
    rw [hf,hg,map_mul,MvPolynomial.eval_X,Int.cast_mul,pow_succ]
    ring

/-- Join the variable n to the polynomial's original witness coordinates. -/
def code (n : ℕ) (w : Fin m → ℕ) : Option (Fin m) → ℕ
  | none => n
  | some i => w i

def residual (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ)
    (e : ℕ) (k : Option (Fin m) → ℕ) : ℤ :=
  penaltyEval P e (k none) (fun i => k (some i))

theorem homogenized_residual (P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ) :
    ∃ (a : ℕ) (F : ℕ → (Option (Option (Fin m)) → ℝ) → ℝ), SineRing F ∧
      ∀ e k, F e (lattice k) = π ^ a * (residual P e k : ℝ) := by
  let v (e : ℕ) (k : Option (Fin m) → ℕ) : Fin 2 ⊕ Fin m → ℤ :=
    Sum.elim (fun i => (![e,k none] i : ℤ)) (fun j => (k (some j) : ℤ))
  apply homogenize (v := v) _ P
  intro i
  cases i with
  | inl i =>
    fin_cases i
    · refine ⟨_, (SineRing.coord none).mul SineRing.param, ?_⟩
      intro e k
      simp [v,lattice]
    · refine ⟨_, SineRing.coord (some none), ?_⟩
      intro e k
      simp [v,lattice]
  | inr j =>
    refine ⟨_, SineRing.coord (some (some j)), ?_⟩
    intro e k
    simp [v,lattice]

/-- A finite relation section and finite witness fibers give finitely many
complete tuples after including n in the witness. -/
theorem finite_residual {U : ℕ → ℕ → Prop} {P : MvPolynomial (Fin 2 ⊕ Fin m) ℤ}
    (hrep : ∀ e n, U e n ↔ ∃ w, penaltyEval P e n w = 0)
    (hfin : ∀ e n, Set.Finite {w | penaltyEval P e n w = 0})
    (e : ℕ) (h : Set.Finite {n | U e n}) :
    Set.Finite {k | residual P e k = 0} := by
  have hU : Set.Finite (⋃ n ∈ {n | U e n}, code n '' {w | penaltyEval P e n w = 0}) :=
    h.biUnion fun n _ => (hfin e n).image (code n)
  refine hU.subset ?_
  intro k hk
  refine Set.mem_iUnion₂.mpr ⟨k none,(hrep _ _).mpr ⟨_,hk⟩,fun i => k (some i),hk,?_⟩
  funext i
  cases i <;> rfl

end Penalty
end Scalar
