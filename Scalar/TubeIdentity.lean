import Scalar.TubeSyntax
import Scalar.ChartExact
import Scalar.ChartTestData

/-!
# Germ identities on a tube

Clipping the environment to finitely many angles before the germ test
is essential. The identity need only hold with the missing coordinates
set to zero. On a regular tube it holds exactly when the clipped germ
vanishes at one interior point.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : MExpr}

def value (a : MExpr) : Term d := fun p => a.eval (env p)
def Domain (c : Ang d) (a : MExpr) := ∀ᶠ p in tube c, a.Defined (env p)

@[simp] theorem value_neg (a : MExpr) : value (d := d) (neg a) = -value a := by
  ext p
  simp [value,neg,MExpr.eval]

@[simp] theorem domain_neg : Domain c (neg a) ↔ Domain c a := by
  simp [Domain,neg,MExpr.Defined]

theorem domain_sub (ha : Domain c a) (hb : Domain c b) : Domain c (.sub a b) := ha.and hb

theorem denoms_iff (x : MExpr.Point) :
    a.Defined x ↔ ∀ b ∈ denoms a, b.Defined x ∧ b.eval x ≠ 0 := by
  induction a <;> simp [MExpr.Defined,denoms, *] <;> grind

theorem domain_iff : Domain c a ↔
    ∀ b ∈ denoms a, Domain c b ∧ ∀ᶠ p in tube c, value b p ≠ 0 := by
  have hf : {b | b ∈ denoms a}.Finite := List.finite_toSet _
  unfold Domain
  simp only [denoms_iff (a := a)]
  exact (eventually_all_finite (p := fun b (p : Point d) => b.Defined (env p) ∧ b.eval (env p) ≠ 0) hf).trans
    (forall_congr' fun b => forall_congr' fun _ => eventually_and)

def readPoint (d : ℕ) (x : MExpr.Point) : Point d :=
  (x 0,fun i => x (i.val+1))

theorem read_continuous (d : ℕ) : Continuous (readPoint d) :=
  (continuous_apply 0).prodMk (continuous_pi fun _ => continuous_apply _)

@[simp] theorem read_env (p : Point d) : readPoint d (env p) = p := by
  simp [readPoint,env]

theorem interior {P : Point d → Prop} (h : ∀ᶠ p in tube c, P p) :
    ∃ x : MExpr.Point, P (readPoint d x) ∧ ∀ᶠ y in 𝓝 x, P (readPoint d y) := by
  obtain ⟨T,hT,B,hB,h⟩ := eventually_prod_iff.mp h
  obtain ⟨t,ht⟩ := eventually_atTop.1 hT
  let p : Point d := (t+1,c)
  have hh : ∀ᶠ y in 𝓝 p, P y := by
    rw [nhds_prod_eq]
    have he : ∀ᶠ y in 𝓝 (t+1), T y :=
      (eventually_gt_nhds (lt_add_one t)).mono fun _ h' => ht _ h'.le
    exact eventually_prod_iff.mpr ⟨T,he,B,hB,h⟩
  have he := ((read_continuous d).tendsto (env p))
  rw [read_env] at he
  exact ⟨env p,(he.eventually hh).self_of_nhds,he.eventually hh⟩

theorem trunc_formula (d : ℕ) (a : MExpr) (x : MExpr.Point) :
    ((truncate d a).Defined x ↔ a.Defined (env (readPoint d x))) ∧
    (truncate d a).eval x = a.eval (env (readPoint d x)) := by
  induction a with
  | var i =>
    cases i with
    | zero => simp [truncate,MExpr.eval,MExpr.Defined,readPoint,env]
    | succ i =>
      by_cases hi : i < d
      · simp [truncate,MExpr.eval,MExpr.Defined,readPoint,env,hi]
      · simp [truncate,MExpr.eval,MExpr.Defined,env,hi]
  | _ => simp [truncate,MExpr.eval,MExpr.Defined, *]

structure Identities where
  test : ℕ × MExpr → Prop
  re : REPred test
  spec : ∀ {d} {c : Ang d} {a : MExpr}, Domain c a →
    (test (d,a) ↔ ∀ᶠ p in tube c, value a p = 0)

open Nat.Partrec.Code

theorem identities (sc : Schanuel) : Nonempty Identities := by
  obtain ⟨z,hz⟩ := sc.multiGerm
  let test (p : ℕ × MExpr) := ∃ n, evaln n z (Search.truncCode p.1 p.2.code) = some 1
  refine ⟨test,?_,?_⟩
  · exact exists_re (P := fun (p : ℕ × MExpr) n => evaln n z (Search.truncCode p.1 p.2.code) = some 1)
      (Primrec.eq.comp (primrec_evaln.comp
        ((Primrec.snd.pair (.const z)).pair (Search.truncCode_pr.comp
          (Primrec.fst.comp .fst) (code_pr.comp (Primrec.snd.comp .fst))))) (.const _)).computablePred
  · intro d c a ha
    rw [show test (d,a) ↔ 1 ∈ z.eval (truncate d a).code from by
      simp only [test,Search.truncCode_spec,evaln_complete,Option.mem_def]]
    constructor
    · intro h
      filter_upwards [ha] with p hp
      have ht := trunc_formula d a (env p)
      rw [read_env] at ht
      obtain ⟨n,hn,hn'⟩ := hz _ _ (ht.1.mpr hp)
      exact ht.2.symm.trans (hn'.mp (Part.mem_unique hn h)).self_of_nhds
    · intro h
      obtain ⟨x,hx,hx'⟩ := interior (ha.and h)
      obtain ⟨n,hn,hn'⟩ := hz _ x ((trunc_formula d a x).1.mpr hx.1)
      have he := hn'.mpr (hx'.mono fun y hy => (trunc_formula d a y).2.trans hy.2)
      exact he ▸ hn

theorem Identities.eq (I : Identities) (ha : Domain c a) (hb : Domain c b) :
    I.test (d,.sub a b) ↔ value a =ᶠ[tube c] value b := by
  simp [I.spec (domain_sub ha hb),value,MExpr.eval,sub_eq_zero,Filter.EventuallyEq]

end Scalar.Tail.Tubes
