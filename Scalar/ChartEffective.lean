import Scalar.ChartProgram
import Scalar.ChartLeading
import Scalar.Germ

/-!
# Computing finite chart splittings from elementary germ tests

An input presentation supplies elementary identity questions for the
whole chart and its constant coefficient. It may choose different
regular points for the two questions. Neither point needs to be
computed. We run the uniform germ program with finite time budgets.
-/

namespace Scalar.Tail.Chart
open Filter Primrec Nat.Partrec.Code
open scoped Topology

variable {ι C R : Type} [Fintype ι] [Primcodable C] [AddCommGroup R]

/-- An effective reduction of a predicate to a multivariate germ identity.
No arity bound or encoded basepoint is required. -/
structure Presented (P : C → Prop) where
  expr : C → MExpr
  code : Primrec (fun c => (expr c).code)
  valid : ∀ c, ∃ r, (expr c).Defined r ∧ (P c ↔ ∀ᶠ x in 𝓝 r, (expr c).eval x = 0)

namespace Presented

omit [Fintype ι] in
theorem program {P : C → Prop} (p : Presented P) (sc : Schanuel) :
    ∃ check : ℕ → C → Bool → Bool, Primrec (fun a : (ℕ × C) × Bool =>
      check a.1.1 a.1.2 a.2) ∧
      (∀ t c b, check t c b = true → (b = true ↔ P c)) ∧
      ∀ c b, (b = true ↔ P c) → ∀ᶠ t in atTop, check t c b = true := by
  obtain ⟨d,hd⟩ := sc.multiGerm
  let run (t : ℕ) (c : C) := evaln t d (p.expr c).code
  let check (t : ℕ) (c : C) (b : Bool) :=
    (run t c).isSome && (b == decide (run t c = some 1))
  have hr : Primrec₂ run :=
    primrec_evaln.comp ((fst.pair (const d)).pair (p.code.comp snd))
  refine ⟨check,?_,?_,?_⟩
  · have hv := hr.comp (fst.comp (fst (β := Bool))) (snd.comp fst)
    exact Primrec.and.comp (option_isSome.comp hv)
      (Primrec.beq.comp snd (Primrec.eq.comp hv (const (some 1))).decide)
  · intro t c b ht
    obtain ⟨r,hreg,hiff⟩ := p.valid c
    obtain ⟨v,hv,hval⟩ := hd _ r hreg
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ht
    obtain ⟨n,hn⟩ := Option.isSome_iff_exists.mp ht.1
    have he : n = v := Part.mem_unique
      (evaln_sound (Option.mem_def.mpr (show evaln t d (p.expr c).code = some n from hn))) hv
    rw [ht.2,hn,he,decide_eq_true_eq,Option.some.injEq,hval,hiff]
  · intro c b hb
    obtain ⟨r,hreg,hiff⟩ := p.valid c
    obtain ⟨v,hv,hval⟩ := hd _ r hreg
    obtain ⟨t,ht⟩ := evaln_complete.mp hv
    filter_upwards [eventually_ge_atTop t] with k hk
    have he : run k c = some v := Option.mem_def.mp (evaln_mono hk ht)
    cases b <;> simp [check,he,hval,← hiff] at hb ⊢ <;> assumption

omit [Fintype ι] in
theorem tests {coeff : C → Index ι → R}
    (whole : Presented (fun c => coeff c = 0))
    (corner : Presented (fun c => coeff c 0 = 0)) (sc : Schanuel) :
    ∃ z : Tests C, Primrec₂ z.empty ∧ Primrec₂ z.nonzero ∧ z.Correct coeff := by
  obtain ⟨f,hf,hfs,hfc⟩ := whole.program sc
  obtain ⟨g,hg,hgs,hgc⟩ := corner.program sc
  refine ⟨⟨fun t c => f t c true, fun t c => g t c false⟩,
    hf.comp (Primrec.id.pair (const true)), hg.comp (Primrec.id.pair (const false)),
    fun t c h => (hfs t c true h).mp rfl,
    fun c h => hfc c true (iff_of_true rfl h), ?_, ?_⟩
  · intro t c h he
    exact Bool.false_ne_true ((hgs t c false h).mpr he)
  · exact fun c h => hgc c false (iff_of_false Bool.false_ne_true h)

end Presented

namespace Effective

variable [Primcodable (Index ι)] {o : Ops ι C} {z : Tests C}

/-- Compute both the list of minimal monomials and their assigned charts. -/
theorem split {coeff : C → Index ι → R} (he : Effective o z) (ho : o.Correct coeff)
    (hz : z.Correct coeff) :
    ∃ f : C → List (Index ι), ∃ d : C → Index ι → C, Computable f ∧ Computable₂ d ∧
    ∀ c, (f c).Nodup ∧ (f c).toFinset = minima (coeff c) ∧
      (∀ n, coeff c n = ∑ β ∈ (f c).toFinset, coeff (o.place β (d c β)) n) ∧
      ∀ β ∈ f c, coeff (d c β) 0 = coeff c β := by
  obtain ⟨f,hf,h⟩ := he.support ho hz
  refine ⟨f,fun c => o.part (f c) c,hf,?_,?_⟩
  · exact he.part.to_comp.comp (((hf.comp Computable.fst).pair Computable.fst).pair Computable.snd)
  intro c
  obtain ⟨hn,hv⟩ := h c
  refine ⟨hn,?_,ho.split (f c) hn c ?_,?_⟩
  · ext β
    simp [hv β]
  · intro n hn
    obtain ⟨β,hβ,hle⟩ := covered _ n hn
    exact ⟨β,(hv β).mpr (mem_minima.mp hβ),hle⟩
  · intro β hb
    apply ho.part_constant _ _ _ hb
    intro γ hγ
    exact isMin_antichain _ ((hv γ).mp hγ) ((hv β).mp hb)


end Effective
end Scalar.Tail.Chart
