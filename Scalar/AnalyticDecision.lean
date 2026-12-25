import Scalar.Constants
import Scalar.Local

/-!
# Isolation and the zero germ

An identity test at a single regular point decides isolation on the analytic
promise, even when evaluating the input at the origin would divide by zero.
The separate branch for the zero germ never calls the isolated-equilibrium
algorithm.
-/

namespace Scalar

open Filter Set
open scoped Topology

theorem Expr.AnalyticInput.zero_iff {a : Expr} (h : a.AnalyticInput) :
    (∀ x, x ≠ 0 → a.eval x = 0) ↔ analyticOrderAt a.field 0 = ⊤ := by
  rw [analyticOrderAt_eq_top]
  constructor
  · intro hz
    filter_upwards with x
    by_cases hx : x = 0
    · exact hx.symm ▸ a.field_zero
    · simp [Expr.field,hx,hz x hx]
  · intro hz x hx
    have he : a.field = (fun _ ↦ 0) :=
      h.analytic.eq_of_eventuallyEq analyticOnNhd_const hz
    simpa [Expr.field,hx] using congrFun he x

theorem Schanuel.analytic_isolation (sc : Schanuel) :
    Solves Expr.AnalyticInput (fun a ↦ Isolated a.field) := by
  obtain ⟨c,hc⟩ := sc.germRegular.negate
  refine ⟨c,fun a ha ↦ ?_⟩
  obtain ⟨b,hb,he⟩ := hc a ha.1
  exact ⟨b,hb,he.trans ((not_congr ha.zero_iff).trans
    (analytic_isolated_iff ha.2 a.field_zero ha.lipschitz).symm)⟩

/-- Restrict a partial subroutine to the branch where its promise holds. -/
theorem Solves.branch {D P E Q : Expr → Prop} (h : Solves D P)
    (g : Solves E Q) (n : ℕ) (hp : ∀ a, D a → P a → E a)
    (hn : ∀ a, D a → ¬ P a → (n = 1 ↔ Q a)) : Solves D Q := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨d,hd⟩ := g
  let choose (m : ℕ) := if m = 1 then d else Nat.Partrec.Code.const n
  have hchoose : Primrec choose := Primrec.ite (Primrec.eq.comp .id (.const _)) (.const _) (.const _)
  have hm := (Nat.Partrec.Code.eval_part.comp (.const c) (Computable.id (α := ℕ))).bind
    ((Nat.Partrec.Code.eval_part.comp (hchoose.comp Primrec.snd).to_comp
      (Computable.fst (α := ℕ) (β := ℕ))).to₂)
  obtain ⟨z,hz⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨z,fun a ha ↦ ?_⟩
  obtain ⟨b,hb,he⟩ := hc a ha
  rw [hz]
  by_cases ht : b = 1
  · obtain ⟨k,hk,hev⟩ := hd a (hp a ha (he.mp ht))
    refine ⟨k,Part.mem_bind_iff.mpr ⟨b,hb,?_⟩,hev⟩
    change k ∈ (choose b).eval _
    simpa [choose,ht]
  · refine ⟨n,Part.mem_bind_iff.mpr ⟨b,hb,?_⟩,hn a ha (mt he.mpr ht)⟩
    change n ∈ (choose b).eval _
    simp [choose,ht,Nat.Partrec.Code.eval_const]

theorem Schanuel.analytic_stability (sc : Schanuel) (h : Solves Tail.Promise Tail.Positive) :
    Solves Expr.AnalyticInput (fun a ↦ LS a.field) ∧
    Solves Expr.AnalyticInput (fun a ↦ LAS a.field) := by
  obtain ⟨hl,ha⟩ := Tail.isolated_decisions h
  refine ⟨sc.analytic_isolation.branch hl 1 (fun _ hv hi ↦ ⟨hv.valid,hi⟩) ?_,
    sc.analytic_isolation.branch ha 0 (fun _ hv hi ↦ ⟨hv.valid,hi⟩) ?_⟩
  · intro a hv hi
    have hz := not_not.mp (mt (analytic_isolated_iff hv.2 a.field_zero hv.lipschitz).mpr hi)
    exact iff_of_true rfl (zero_germ_tests hv.lipschitz a.field_zero hz).2.1
  · intro a hv hi
    exact iff_of_false zero_ne_one (fun h ↦ hi (h.isolated hv.lipschitz a.field_zero))

end Scalar
