import Scalar.ChartSupport

/-!
# A finite certificate for the full set of minimal terms

A list of indices is complete when removing the corresponding orthants
leaves the zero chart. To check an index β, remove every other orthant
and test the coefficient at β. It is nonzero precisely when β belongs to
the support and is not dominated by the other candidates. Both checks
are finite chart identity tests. No bound on the unknown indices is needed.
-/

namespace Scalar.Tail.Chart

open Filter

variable {ι C R : Type} [Fintype ι] [AddCommGroup R]

namespace Ops

def remove (o : Ops ι C) (l : List (Index ι)) (c : C) : C := l.foldr o.rest c

def isolate (o : Ops ι C) (l : List (Index ι)) (c : C) (β : Index ι) : C :=
  o.shift β (o.remove (l.filter (· != β)) c)

def ValidList (coeff : C → Index ι → R) (c : C) (l : List (Index ι)) : Prop :=
  ∀ β, β ∈ l ↔ IsMin (coeff c) β

namespace Correct

variable {o : Ops ι C} {coeff : C → Index ι → R} (h : o.Correct coeff)
include h

theorem remove_coeff (l : List (Index ι)) (c : C) (n : Index ι) :
    coeff (o.remove l c) n ≠ 0 ↔ coeff c n ≠ 0 ∧ ∀ β ∈ l, ¬ β ≤ n := by
  induction l with
  | nil => simp [Ops.remove]
  | cons i l ih =>
    change coeff (o.rest i (o.remove l c)) n ≠ 0 ↔ _
    rw [h.rest_coeff]
    by_cases hi : i ≤ n
    · simp [hi]
    · simp [hi,ih]

theorem isolate_coeff (l : List (Index ι)) (c : C) (β : Index ι) :
    coeff (o.isolate l c β) 0 ≠ 0 ↔
      coeff c β ≠ 0 ∧ ∀ γ ∈ l, γ ≠ β → ¬ γ ≤ β := by
  rw [Ops.isolate,h.shift,add_zero,h.remove_coeff]
  simp [and_imp]

theorem valid_iff (l : List (Index ι)) (c : C) :
    ValidList coeff c l ↔ coeff (o.remove l c) = 0 ∧
      ∀ β ∈ l, coeff (o.isolate l c β) 0 ≠ 0 := by
  constructor
  · intro hv
    constructor
    · ext n
      by_contra hn
      obtain ⟨hc,hh⟩ := (h.remove_coeff l c n).mp hn
      obtain ⟨β,hβ,hb⟩ := covered (coeff c) n hc
      exact hh β ((hv β).mpr (mem_minima.mp hβ)) hb
    · intro β hb
      apply (h.isolate_coeff _ _ _).mpr
      have hm := (hv β).mp hb
      exact ⟨hm.1,fun γ hγ => isMin_antichain _ ((hv γ).mp hγ) hm⟩
  · rintro ⟨hz,hi⟩
    have hcover (n : Index ι) (hn : coeff c n ≠ 0) : ∃ β ∈ l, β ≤ n := by
      by_contra! hne
      exact (h.remove_coeff l c n).mpr ⟨hn,hne⟩ (congrFun hz n)
    intro β
    constructor
    · intro hb
      obtain ⟨hh,ha⟩ := (h.isolate_coeff _ _ _).mp (hi _ hb)
      refine ⟨hh,?_⟩
      intro n hn hle
      obtain ⟨γ,hγ,hg⟩ := hcover n hn
      have he : γ = β := by_contra fun hne => ha γ hγ hne (hg.trans hle)
      exact he ▸ hg
    · intro hm
      obtain ⟨γ,hγ,hg⟩ := hcover β hm.1
      have he : γ = β := le_antisymm hg (hm.2 ((h.isolate_coeff _ _ _).mp (hi _ hγ)).1 hg)
      exact he ▸ hγ

end Correct
end Ops

/-- At a given time budget, run a test for a zero chart and another
for a nonzero constant coefficient. Both are one-sided finite checks. -/
structure Tests (C : Type) where
  empty : ℕ → C → Bool
  nonzero : ℕ → C → Bool

namespace Tests

structure Correct (z : Tests C) (coeff : C → Index ι → R) : Prop where
  empty_sound : ∀ t c, z.empty t c = true → coeff c = 0
  empty_complete : ∀ c, coeff c = 0 → ∀ᶠ t in atTop, z.empty t c = true
  nonzero_sound : ∀ t c, z.nonzero t c = true → coeff c 0 ≠ 0
  nonzero_complete : ∀ c, coeff c 0 ≠ 0 → ∀ᶠ t in atTop, z.nonzero t c = true

def verify (z : Tests C) (o : Ops ι C) (c : C) (l : List (Index ι)) (t : ℕ) : Bool :=
  z.empty t (o.remove l c) && l.all (fun β => z.nonzero t (o.isolate l c β))

namespace Correct
variable {z : Tests C} {o : Ops ι C} {coeff : C → Index ι → R}
  (hz : z.Correct coeff) (ho : o.Correct coeff)
include hz ho

theorem sound {c : C} {l : List (Index ι)} {t : ℕ} (h : z.verify o c l t = true) :
    Ops.ValidList coeff c l := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true] at h
  exact (ho.valid_iff _ _).mpr
    ⟨hz.empty_sound _ _ h.1,fun β hβ => hz.nonzero_sound _ _ (h.2 β hβ)⟩

theorem complete (c : C) :
    ∀ᶠ t in atTop, z.verify o c (minima (coeff c)).toList t = true := by
  let l := (minima (coeff c)).toList
  have hl : Ops.ValidList coeff c l := fun _ => Finset.mem_toList.trans mem_minima
  obtain ⟨he,hn⟩ := (ho.valid_iff _ _).mp hl
  simp only [verify,Bool.and_eq_true,List.all_eq_true]
  exact (hz.empty_complete _ he).and ((eventually_all_finite l.finite_toSet).mpr
    (fun β hβ => hz.nonzero_complete _ (hn β hβ)))

end Correct
end Tests
end Scalar.Tail.Chart
