import Scalar.RightPowers
import Scalar.Rosenlicht
import Scalar.LogAlgebraic

/-!
# Exponential towers with rational powers

The large field starts with all meromorphic germs. The small field
starts with admissible expressions. At a transcendental step we adjoin
every positive integral root at once. Each pair of elements belongs to
one simple extension, so one application of Rosenlicht suffices.
-/
noncomputable section
namespace Scalar.Right
open Differential Descent IntermediateField
local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K

abbrev Fld := IntermediateField ℚ K

def Drops (S : Fld) (v : K) : Prop :=
  ∃ z : A, j z ∈ S ∧ (∀ q : ℚ, j (Exp (scale q z)) ∈ S) ∧ Reg (v - j z)

structure Tower (B S E : Fld) : Prop where
  small : B ≤ S
  big : M ≤ E
  sub : S ≤ E
  diff : ∀ z ∈ E, z′ ∈ E
  inter : ∀ z ∈ S, z ∈ M → z ∈ B
  drop : ∀ v ∈ E, ∀ h ∈ E, h ≠ 0 → v′ = Differential.logDeriv h → Drops S v

variable {B S E : Fld} {a : A}

theorem Tower.init (hb : B ≤ M) : Tower B B M where
  small := le_rfl
  big := le_rfl
  sub := hb
  diff := M_diff
  inter := fun _ h _ => h
  drop := by
    intro v hv h hh hn he
    exact ⟨0,by simp,fun q => by simp [scale],by simpa using base_descent hv hh hn he⟩

theorem root_mem (ha : j a ∈ S) (i : ℕ+) : j (rootArg a i) ∈ S := scale_mem ha _

theorem rad_diff (t : Tower B S E) (ha : j a ∈ S) :
    ∀ z ∈ rad E (roots a), z′ ∈ rad E (roots a) := by
  let T := rad E (roots a)
  have hbase : E ≤ T := base_le _ _
  intro z hz
  refine IntermediateField.adjoin_induction E (p := fun z _ => z′ ∈ T)
    ?_ ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i,rfl⟩
    rw [roots,exp_deriv]
    exact T.mul_mem (gen_mem E (roots a) i) (hbase (t.diff _ (t.sub (root_mem ha i))))
  · intro c
    exact hbase (t.diff _ c.property)
  · intro x y _ _ h k; rw [map_add]; exact T.add_mem h k
  · intro x hx h
    rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul]
    exact T.neg_mem (T.mul_mem (pow_mem (T.inv_mem hx) _) h)
  · intro x y hx hy h k
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact T.add_mem (T.mul_mem hx k) (T.mul_mem hy h)

theorem log_power {k : K} (m : ℤ) (hk : k ≠ 0) :
    Differential.logDeriv (k ^ m) = m * Differential.logDeriv k := by
  cases m with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc,← one_div,Differential.logDeriv_div _ _ one_ne_zero (pow_ne_zero _ hk),
      Differential.logDeriv_pow,Differential.logDeriv_one]
    push_cast
    ring

theorem drop_step (t : Tower B S E) (ha : j a ∈ S)
    (ht : Transcendental E (j (Exp a))) (v : K) (hv : v ∈ rad E (roots a))
    (h : K) (hh : h ∈ rad E (roots a)) (hn : h ≠ 0)
    (he : v′ = Differential.logDeriv h) : Drops (rad S (roots a)) v := by
  have hco := compatible a
  obtain ⟨i,hi⟩ := hco.finite hv
  obtain ⟨k,hk⟩ := hco.finite hh
  let n := i*k
  have h1 := hco.include E i k hi
  have h2 : h ∈ adjoin E ({roots a n} : Set K) := by
    unfold n; rw [mul_comm]; exact hco.include E k i hk
  have hy : Transcendental E (roots a n) := hco.trans (by simpa using ht) _
  have hc (z : K) (hz : z′ = 0) := t.big (M_const z hz)
  let g := rootArg a n
  have hg : j g ∈ S := root_mem ha _
  obtain ⟨hve,b,m,hb,hbn,hm⟩ := rosenlicht E t.diff hc (t.sub hg) hy (exp_deriv g) h1 h2 hn he
  have hv' : v - j (scale m g) ∈ E := E.sub_mem hve (t.sub (scale_mem hg _))
  have hd : (v - j (scale m g))′ = Differential.logDeriv b := by
    rw [hm, Differential.logDeriv_mul _ _ hbn (zpow_ne_zero _ hy.ne_zero),
      log_power _ hy.ne_zero] at he
    have hlog : Differential.logDeriv (roots a n) = (j g)′ := by
      change Differential.logDeriv (j (Exp g)) = _
      rw [Differential.logDeriv,exp_deriv,mul_div_cancel_left₀ _ (j_exp_ne _)]
    rw [hlog] at he
    rw [map_sub,he,scale_eval,Rat.cast_intCast,Derivation.leibniz,Derivation.map_intCast,
      smul_eq_mul,smul_eq_mul,mul_zero,add_zero,add_sub_cancel_right]
  obtain ⟨z,hz,hz',hr⟩ := t.drop _ hv' _ hb hbn hd
  refine ⟨z + scale m g,?_,?_,?_⟩
  · rw [map_add]
    exact base_le S _ (S.add_mem hz (scale_mem hg _))
  · intro q
    rw [scale_add,exp_add,map_mul,scale_mul]
    apply (rad S _).mul_mem (base_le S _ (hz' q))
    unfold g rootArg
    rw [scale_mul]
    exact rad_exp _ _ _
  · rw [map_add,← sub_sub,sub_right_comm]
    exact hr

theorem Tower.extend (t : Tower B S E) (ha : j a ∈ S) (ht : Transcendental E (j (Exp a))) :
    Tower B (rad S (roots a)) (rad E (roots a)) where
  small := t.small.trans (base_le _ _)
  big := t.big.trans (base_le _ _)
  sub := rad_le (t.sub.trans (base_le _ _)) (gen_mem _ _)
  diff := rad_diff t ha
  inter := by
    intro z hz hm
    obtain ⟨i,hi⟩ := (compatible a).finite hz
    have ht' : Transcendental E (roots a i) := (compatible a).trans (by simpa using ht) _
    exact t.inter _ (intersection t.sub ht' hi (t.big hm)) hm
  drop := drop_step t ha ht

end Scalar.Right
