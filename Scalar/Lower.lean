import Scalar.Classification
import Scalar.BasinReduction

/-! Many-one reductions into the promise domains. -/
namespace Scalar
open scoped ContDiff

def Reduction (p : ℕ → Prop) (D P : Expr → Prop) : Prop :=
  ∃ a : ℕ → Expr, Computable (fun e => (a e).code) ∧
    ∀ e, D (a e) ∧ (p e ↔ P (a e))

def HardFor (C : (ℕ → Prop) → Prop) (D P : Expr → Prop) : Prop :=
  ∀ p, C p → Reduction p D P

def PiOne (p : ℕ → Prop) := REPred fun e => ¬ p e

def FlatOdd (a : Expr) : Prop :=
  a.Valid ∧ Function.Odd a.field ∧ ∀ k, iteratedDeriv k a.field 0 = 0

def FastEntire (a : Expr) : Prop :=
  a.Valid ∧ EntireExtension a.field ∧ Function.Odd a.field ∧
  HasDerivAt a.field (-1) 0 ∧ LAS a.field ∧
  (∀ x, ∃ γ, Trajectory a.field x γ) ∧
  ∀ x γ, |x| ≤ 1/2 → Trajectory a.field x γ →
    ∀ t, 0 ≤ t → |γ t| ≤ Real.exp (-(9/16)*t) * |x|

theorem Reduction.weaken {p D E P} (h : Reduction p D P) (hd : ∀ a, D a → E a) :
    Reduction p E P := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun e => ⟨hd _ (h e).1, (h e).2⟩⟩

theorem Reduction.pullback {p D P} (h : Reduction p D P) (hs : Solves D P) :
    ComputablePred p := by
  obtain ⟨a, ha, h⟩ := h
  exact (hs.pullback ha fun e => (h e).1).of_eq fun e => (h e).2.symm

theorem Encodes.reduce_flat {U Q} (h : Encodes U Q) (s : ℤ) {p : ℕ → Prop}
    {P : (ℝ → ℝ) → Prop} (hp : ∀ e, p e ↔ P (signedField s (Q e))) :
    Reduction p FlatOdd (fun a => P a.field) := by
  obtain ⟨a, ha, hm⟩ := h.codes s
  refine ⟨a, ha, fun e => ⟨⟨(hm e).1, ?_, ?_⟩, ?_⟩⟩
  · rw [(hm e).2]; exact h.odd _ _
  · rw [(hm e).2]; exact (h.amplitude _ _).flat_damp
  · dsimp only; rw [(hm e).2]; exact hp e

theorem isolation_hard : HardFor SigmaTwo FlatOdd (fun a => Isolated a.field) := by
  intro p hp
  obtain ⟨U, hu, h⟩ := finite_sections hp
  obtain ⟨Q, hq⟩ := encode_relation hu
  apply hq.reduce_flat (-1) (P := Isolated)
  intro e
  exact (h e).trans (hq.isolated_iff e (by norm_num : ((-1:ℤ):ℝ) ≠ 0)).symm

theorem las_hard : HardFor SigmaTwo FlatOdd (fun a => LAS a.field) := by
  intro p hp
  obtain ⟨U, hu, h⟩ := finite_sections hp
  obtain ⟨Q, hq⟩ := encode_relation hu
  apply hq.reduce_flat (-1) (P := LAS)
  intro e
  simpa using (h e).trans (hq.las_iff_finite e).symm

theorem ls_hard : HardFor PiTwo FlatOdd (fun a => LS a.field) := by
  intro p hp
  obtain ⟨U, hu, h⟩ := finite_sections (p := fun n => ¬p n) hp
  obtain ⟨Q, hq⟩ := encode_relation hu
  apply hq.reduce_flat 1 (P := LS)
  intro e
  simpa using (not_congr (h e)).trans (hq.ls_iff_infinite e).symm

theorem empty_sections {p : ℕ → Prop} (hp : PiOne p) :
    ∃ U, Enumerable U ∧ ∀ e, p e ↔ ∀ n, ¬U e n := by
  obtain ⟨b,hb,hr⟩ := bounded_matrix (p := fun e => ¬p e) hp
  refine ⟨fun e n => Machine.First (b e) n, ?_, ?_⟩
  · exact (Machine.first_primrec.comp (hb.comp Primrec.fst) Primrec.snd).computablePred.to_re
  · intro e
    simpa [Machine.halts_iff_first] using not_congr (hr e)

theorem gas_flat_hard : HardFor PiOne FlatOdd (fun a => GAS a.field) := by
  intro p hp
  obtain ⟨U, hu, h⟩ := empty_sections hp
  obtain ⟨Q, hq⟩ := encode_relation hu
  apply hq.reduce_flat (-1) (P := GAS)
  intro e
  simpa using (h e).trans (hq.gas_iff_empty e).symm

theorem gas_entire_hard : HardFor PiOne FastEntire (fun a => GAS a.field) := by
  intro p hp
  obtain ⟨U, hu, h⟩ := empty_sections hp
  obtain ⟨Q, hq⟩ := encode_relation hu
  obtain ⟨F, hf⟩ := entireFamily_of_curve hq.ring hq.even hq.empty hq.large
  have hd : Described F := Described.subst hf.ring (u := fun _ _ x => x) (fun _ => .var)
  obtain ⟨a, ha, he⟩ := hd.to_inputs hf.zero (fun e => (hf.analytic e).contDiff)
  refine ⟨a, ha, fun e => ?_⟩
  simp only [FastEntire, (he e).2]
  exact ⟨⟨(he e).1, hf.entire e, hf.odd e, hf.deriv e, hf.las e, hf.forward e, hf.decay e⟩,
    (h e).trans (hf.gas_iff e).symm⟩

theorem basin_half_hard : HardFor PiOne BoundedSink (fun a => (1 / 2 : ℝ) ∈ Basin a.field) := by
  intro p hp
  obtain ⟨b,hb,hr⟩ := bounded_matrix (p := fun e => ¬p e) hp
  obtain ⟨a, R, ha, hd, h⟩ := basin_reduction
  refine ⟨a ∘ b, ha.comp hb.to_comp, fun e => ⟨hd _, ?_⟩⟩
  simpa using (not_congr (hr e)).trans (h.half_iff (b e)).symm

theorem no_gas_entire : ¬ Solves FastEntire (fun a => GAS a.field) := by
  have hp : PiOne (fun e => ¬Machine.Predicate e) :=
    Machine.predicate_re.of_eq fun e => (not_not).symm
  intro h
  apply Machine.predicate_not_computable
  simpa using ((gas_entire_hard _ hp).pullback h).not

end Scalar
