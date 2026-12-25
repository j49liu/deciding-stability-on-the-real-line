import Scalar.Compiler
import Scalar.Computation

/-!
# Real-variable data for the five-equilibrium construction

The amplitude class augments the punctured sine expressions by the
bounded logistic factor used to select the signs of the integer witnesses.
-/

namespace Scalar
noncomputable section

inductive FiveAmp : (ℝ → ℝ) → Prop where
  | base {f} (h : Amplitude f) : FiveAmp f
  | add {f g} (hf : FiveAmp f) (hg : FiveAmp g) : FiveAmp (fun x => f x + g x)
  | mul {f g} (hf : FiveAmp f) (hg : FiveAmp g) : FiveAmp (fun x => f x * g x)
  | sin {f} (hf : FiveAmp f) : FiveAmp (fun x => Real.sin (f x))
  | cos {f} (hf : FiveAmp f) : FiveAmp (fun x => Real.cos (f x))
  | logistic {f} (hf : FiveAmp f) : FiveAmp (fun x => (1 + Real.exp (f x))⁻¹)

namespace FiveAmp
variable {f g : ℝ → ℝ}

theorem const (a : ℝ) : FiveAmp (fun _ => a) := .base (.const _)
theorem id : FiveAmp (fun x => x) := .base .id
theorem recip : FiveAmp (fun x => x⁻¹) := .base .recip
theorem neg (hf : FiveAmp f) : FiveAmp (fun x => - f x) := by
  simpa using (const (-1)).mul hf

theorem sub (hf : FiveAmp f) (hg : FiveAmp g) : FiveAmp (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : FiveAmp f) (n : ℕ) : FiveAmp (fun x => f x ^ n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem of_ring {ι : Type} {Q : ℕ → (ι → ℝ) → ℝ} (h : SineRing Q) (e : ℕ)
    {g : ι → ℝ → ℝ} (hg : ∀ i, FiveAmp (g i)) :
    FiveAmp (fun x => Q e (fun i => g i x)) := by
  induction h with
  | const k => exact const _
  | param => exact const _
  | coord i => exact hg i
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | sin _ ih => exact ih.sin

end FiveAmp

/-- Crossings of level one, with a uniform bound on their number and
a lower bound on the location in terms of the first halting time. -/
structure FiveData (H : ℕ → ℝ → ℝ) : Prop where
  desc : Described (fun e x => H e x⁻¹)
  amp : ∀ e, FiveAmp (fun x : ℝ => H e x⁻¹)
  tail : ∀ e, ∃ M : ℝ, ∀ t, M ≤ |t| → 2 ≤ H e t
  simple : ∀ e t, H e t = 1 → deriv (H e) t ≠ 0
  big : ∀ e t, H e t = 1 → 3 < t
  pair : ∀ e, ∃ s : Finset ℝ, s.card ≤ 2 ∧ ∀ t, H e t = 1 → t ∈ s
  nonhalt : ∀ e, ¬Machine.Predicate e → ∀ t, H e t ≠ 1
  halt : ∀ e n, Machine.First e n → ∃ t, (n:ℝ) ≤ t ∧ H e t = 1

end
end Scalar
