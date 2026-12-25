import Scalar.CrossPath
import Scalar.FiveBasic

/-!
# The nested sine construction is a finite formula

We verify the syntax of the height after inversion, the amplitude
bounds for the smooth extension, and differentiability before inversion.
-/

noncomputable section
namespace Scalar.Cross

variable {ι : Type}

def height [Fintype ι] (F : ℕ → (Option ι → ℝ) → ℝ) (D L e : ℕ) (t : ℝ) :=
  score F e (pack L (path ι D t)) + (Nest.step D (len ι) t)^2

private theorem step_desc (D i : ℕ) :
    Described (fun _ x => Nest.step D i x⁻¹) := by
  have hi : Described (fun _ x => x⁻¹) := Described.var.inv fun _ _ hx => hx
  induction i with
  | zero => exact hi
  | succ i ih => exact (hi.pow D).mul ih.sin

private theorem step_amp (D i : ℕ) :
    FiveAmp (fun x : ℝ => Nest.step D i x⁻¹) := by
  induction i with
  | zero => exact .recip
  | succ i ih => exact (FiveAmp.recip.pow D).mul ih.sin

private theorem step_diff (D i : ℕ) : Differentiable ℝ (Nest.step D i) := by
  induction i with
  | zero => exact differentiable_id
  | succ i ih => rw [Nest.step]; fun_prop

private theorem gate_desc {f : ℕ → ℝ → ℝ} (hf : Described f) (K : ℕ) :
    Described (fun e x => gate K (f e x)) := by
  have h₈ : Described (fun _ _ => 8) := by simpa using Described.nat 8
  exact h₈.mul ((Described.one.add ((Described.nat K).mul (hf.add .one)).exp).inv
    (by intro _ _ _; dsimp; positivity))

private theorem gate_amp {f : ℝ → ℝ} (hf : FiveAmp f) (K : ℕ) :
    FiveAmp (fun x => gate K (f x)) :=
  (FiveAmp.const 8).mul (((FiveAmp.const K).mul (hf.add (.const 1))).logistic)

private theorem sum_desc {f : ι → ℕ → ℝ → ℝ} (hf : ∀ i, Described (f i)) (s : Finset ι) :
    Described (fun e x => ∑ i ∈ s, f i e x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Described.zero
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

private theorem sum_amp {f : ι → ℝ → ℝ} (hf : ∀ i, FiveAmp (f i)) (s : Finset ι) :
    FiveAmp (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using FiveAmp.const 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih

variable [Fintype ι] {F : ℕ → (Option ι → ℝ) → ℝ}

theorem height_desc (hF : SineRing F) (D L : ℕ) :
    Described (fun e x => height F D L e x⁻¹) := by
  let u (i : Space ι) (_ : ℕ) (x : ℝ) := pack L (path ι D x⁻¹) i
  have hu (i : Space ι) : Described (u i) := by
    cases i with
    | none => exact .nat L
    | some i => exact step_desc D (rank i)
  have hb := Described.subst (base_ring hF) hu
  have hg := sum_desc (fun i : ι => gate_desc (hu (some (some (some i)))) (steep ι))
    Finset.univ
  exact (hb.add hg).add ((step_desc D (len ι)).pow 2)

theorem height_amp (hF : SineRing F) (D L e : ℕ) :
    FiveAmp (fun x : ℝ => height F D L e x⁻¹) := by
  let u (i : Space ι) (x : ℝ) := pack L (path ι D x⁻¹) i
  have hu (i : Space ι) : FiveAmp (u i) := by
    cases i with
    | none => exact .const L
    | some i => exact step_amp D (rank i)
  have hb := FiveAmp.of_ring (base_ring hF) e hu
  have hg := sum_amp (fun i : ι => gate_amp (hu (some (some (some i)))) (steep ι))
    Finset.univ
  exact (hb.add hg).add ((step_amp D (len ι)).pow 2)

theorem height_diff (hF : SineRing F) (D L e : ℕ) : Differentiable ℝ (height F D L e) := by
  let u (x : ℝ) := pack L (path ι D x)
  have hu : Differentiable ℝ u := by
    apply differentiable_pi.mpr
    rintro (_|i)
    · exact differentiable_const _
    · exact step_diff D (rank i)
  have hb : Differentiable ℝ (base F e) :=
    fun x => ((base_ring hF).analytic e x (Set.mem_univ _)).differentiableAt
  have hg : Differentiable ℝ (fun x => ∑ i : ι, gate (steep ι) (u x (some (some (some i))))) :=
    Differentiable.fun_sum fun i _ =>
      (gate_diff (steep ι)).comp (differentiable_pi.mp hu (some (some (some i))))
  exact ((hb.comp hu).add hg).add ((step_diff D (len ι)).pow 2)

end Scalar.Cross
