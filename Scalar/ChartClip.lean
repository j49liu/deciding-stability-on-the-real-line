import Scalar.ChartSlots
import Scalar.ChartDerivation

/-!
# Elementary identities on the positive part of a face

Clip unused variables, including time. Then a formula vanishing near
a face on its relative interior gives an ordinary zero germ, and the
germ test transfers the identity to any regular evaluation.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter Primrec
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b : MExpr} {f g : Fn d n}

def shut (s : Mask) (u : Ang n) : Ang n := fun i => if i.val ∈ s then 0 else u i

@[simp] theorem shut_none (u : Ang n) : shut [] u = u := by ext i; simp [shut]
@[simp] theorem shut_zero : shut s (0 : Ang n) = 0 := by ext i; simp [shut]

theorem shut_self {u : Ang n} (hu : On s u) : shut s u = u := by
  ext i
  have h := hu i
  by_cases hi : i.val ∈ s <;> simp [shut,hi] at *; exact h.symm

theorem on_shut {u : Ang n} (hu : On [] u) : On s (shut s u) := by
  intro i
  by_cases hi : i.val ∈ s <;> simp [shut,hi,(on_empty.mp hu) i]

theorem shut_analytic {p : Dom d n} :
    AnalyticAt ℝ (fun y : Dom d n => (y.1,shut s y.2)) p := by
  apply analyticAt_fst.prod
  apply AnalyticAt.pi
  intro i
  by_cases hi : i.val ∈ s
  · simp only [shut,hi,ite_true]; exact analyticAt_const
  · simp only [shut,hi,ite_false]
    exact ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))).analyticAt _

theorem shut_tendsto (c : Ang d) (s : Mask) :
    Tendsto (fun y : Dom d n => (y.1,shut s y.2)) (𝓝 (c,0)) (𝓝 (c,0)) := by
  simpa only [shut_zero] using
    (shut_analytic (s := s) (p := (c, (0 : Ang n)))).continuousAt.tendsto

def axes (d n : ℕ) (s : Mask) : List MExpr :=
  (List.range n).map fun i => if i ∈ s then .nat 0 else slot d i

def clip (d n : ℕ) (s : Mask) (a : MExpr) : MExpr := paste (slots d (axes d n s)) a

theorem axes_pr : Primrec (fun x : ℕ × ℕ × Mask => axes x.1 x.2.1 x.2.2) :=
  list_map (list_range.comp (fst.comp snd))
    (Primrec.ite (member_pr.comp snd (snd.comp (snd.comp fst))) (const (.nat 0))
      (slot_pr.comp (fst.comp fst) snd)).to₂

theorem clip_pr : Primrec (fun x : ℕ × ℕ × Mask × MExpr => clip x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  paste_pr.comp (slots_pr.comp fst (axes_pr.comp (fst.pair ((fst.comp snd).pair
    (fst.comp (snd.comp snd)))))) (snd.comp (snd.comp snd))

theorem clip_spec (a : MExpr) (d n : ℕ) (s : Mask) (x : MExpr.Point) :
    let y := chartEnv (readAng d x) (shut s (readSmall d n x))
    ((clip d n s a).Defined x ↔ a.Defined y) ∧ (clip d n s a).eval x = a.eval y := by
  apply paste_equiv
  · apply slots_defined
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    split <;> trivial
  · apply slots_value (by simp [axes])
    intro i
    by_cases hi : i.val ∈ s <;>
      simp [axes,List.getD_eq_getElem?_getD,hi,shut,MExpr.eval,readSmall,slot]

def readPair (d n : ℕ) (x : MExpr.Point) : Dom d n := (readAng d x,readSmall d n x)

theorem read_continuous (d n : ℕ) : Continuous (readPair d n) :=
  (continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _)

@[simp] theorem read_pair (y : Dom d n) : readPair d n (chartEnv y.1 y.2) = y := by
  simp [readPair]

structure Identities where
  test : MExpr → Prop
  re : REPred test
  spec : ∀ a r, a.Defined r → (test a ↔ ∀ᶠ y in 𝓝 r, a.eval y = 0)

theorem identities (sc : Schanuel) : Nonempty Identities := by
  open Nat.Partrec.Code in
    obtain ⟨z,hz⟩ := sc.multiGerm
    let test (a : MExpr) := ∃ k, evaln k z a.code = some 1
    refine ⟨test,?_,?_⟩
    · exact exists_re (P := fun (a : MExpr) k => evaln k z a.code = some 1)
        (Primrec.eq.comp (primrec_evaln.comp
          ((snd.pair (.const z)).pair (Tubes.code_pr.comp fst))) (.const _)).computablePred
    · intro a r h
      obtain ⟨b,hb,hb'⟩ := hz a r h
      have he : test a ↔ 1 ∈ z.eval a.code := by
        simp [test,evaln_complete,Option.mem_def]
      rw [he,← hb']
      exact ⟨fun h => Part.mem_unique hb h,fun h => h ▸ hb⟩

theorem Identities.zero (T : Identities) (ht : T.test a) {r : MExpr.Point} (hr : a.Defined r) :
    a.eval r = 0 := ((T.spec _ _ hr).mp ht).self_of_nhds

theorem Identities.of_face (T : Identities) (ha : Evaluates c s a (0 : Fn d n)) :
    T.test (clip d n s a) := by
  obtain ⟨p,hp⟩ := positive_patch (P := fun p : Dom d n =>
      (clip d n s a).Defined (chartEnv p.1 p.2) ∧
      (clip d n s a).eval (chartEnv p.1 p.2) = 0) (c := c) (by
    filter_upwards [(shut_tendsto c s).eventually ha] with y hy hy'
    have h := hy (on_shut hy')
    have he := clip_spec a d n s (chartEnv y.1 y.2)
    rw [readAng_env,readSmall_env] at he
    exact ⟨he.1.mpr h.1,he.2.trans h.2⟩)
  refine (T.spec _ _ hp.self_of_nhds.1).mpr ?_
  have ht := (read_continuous d n).tendsto (chartEnv p.1 p.2)
  rw [read_pair] at ht
  filter_upwards [ht.eventually hp] with y hy
  have h := (clip_spec a d n s (chartEnv (readAng d y) (readSmall d n y))).2
  rw [readAng_env,readSmall_env] at h
  exact (clip_spec a d n s y).2.trans (h.symm.trans hy.2)

theorem Identities.face_zero (T : Identities) (ht : T.test (clip d n s a))
    {p : Dom d n} (hp : On s p.2) (ha : a.Defined (chartEnv p.1 p.2)) :
    a.eval (chartEnv p.1 p.2) = 0 := by
  have h := clip_spec a d n s (chartEnv p.1 p.2)
  rw [readAng_env,readSmall_env,shut_self hp] at h
  exact h.2.symm.trans (T.zero ht (h.1.mpr ha))

end Scalar.Tail.Asymptotic.Face
