import Scalar.Nest
import Scalar.CrossPenalty

/-! The first coordinate of the nested sine path is the parameter itself.
The other coordinates are enumerated bijectively, leaving one final
sine value for the scalar crossing. -/

noncomputable section
namespace Scalar.Cross

variable {ι : Type} [Fintype ι]

def rank : Slots ι → ℕ
  | none => 0
  | some i => (Fintype.equivFin (Option ι) i).val + 1

def len (ι : Type) [Fintype ι] := Fintype.card (Option ι) + 1

def path (ι : Type) [Fintype ι] (D : ℕ) (t : ℝ) (i : Slots ι) :=
  Nest.step D (rank i) t

theorem rank_lt (i : Slots ι) : rank i < len ι := by
  cases i with
  | none => exact Nat.zero_lt_succ _
  | some i => exact Nat.succ_lt_succ (Fintype.equivFin (Option ι) i).isLt

theorem rank_exists (n : ℕ) (hn : n < len ι) : ∃ i : Slots ι, rank i = n := by
  cases n with
  | zero => exact ⟨none,rfl⟩
  | succ n =>
    let j : Fin (Fintype.card (Option ι)) := ⟨n,Nat.lt_of_succ_lt_succ hn⟩
    refine ⟨some ((Fintype.equivFin (Option ι)).symm j),?_⟩
    rw [rank,Equiv.apply_symm_apply]

theorem rank_inj : Function.Injective (rank (ι := ι)) := by
  rintro (_|i) (_|j) h
  · rfl
  · simp [rank] at h
  · simp [rank] at h
  · exact congrArg some ((Fintype.equivFin (Option ι)).injective
      (Fin.ext (Nat.succ.inj h)))

end Scalar.Cross
