import Scalar.AnalyticElimination

/-!
# Projection onto regular exponents

At a transcendental step, Rosenlicht's lemma writes each exponential
as a Laurent monomial over the preceding field. Extract its constant
part and repeat. This avoids having to compute a basis of the rational
linear relations among the exponential arguments.
-/

noncomputable section
namespace Scalar.Right.Projection

open Filter Set Differential IntermediateField Descent
open scoped Topology
open scoped Classical

local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K
variable {E S : Fld} {y : K} {ι : Type}

private theorem zpow_mem_iff (ht : Transcendental E y) (m : ℤ) :
    y ^ m ∈ E ↔ m = 0 := by
  refine ⟨?_,by rintro rfl; simp⟩
  have hh (n : ℕ) (hn : 0 < n) (h : y ^ n ∈ E) : False :=
    ht.pow hn (isAlgebraic_algebraMap (A := K) (⟨_,h⟩ : E))
  intro h
  rcases m with n|n
  · change y ^ (n:ℤ) ∈ E at h
    change (n:ℤ) = 0
    rw [zpow_natCast] at h
    exact_mod_cast Nat.eq_zero_of_not_pos fun hn ↦ hh n hn h
  · rw [zpow_negSucc] at h
    exact (hh (n+1) n.succ_pos (by simpa using E.inv_mem h)).elim

open Polynomial in
private theorem constant_coeff (ht : Transcendental E y) (l : List ι)
    (f : ι → K) (P : ι → Prop) [DecidablePred P]
    (h : ∀ i ∈ l, ∃ b ∈ E, ∃ m : ℤ, f i = b*y^m ∧ (P i ↔ m = 0))
    (he : (l.map f).sum = 0) : ((l.filter P).map f).sum = 0 := by
  have hp : ∀ᶠ n : ℕ in atTop, ∃ p : E[X], aeval y p = (l.map f).sum*y^n ∧
      (p.coeff n : K) = ((l.filter P).map f).sum := by
    clear he
    induction l with
    | nil => exact .of_forall fun n ↦ ⟨0,by simp,by simp⟩
    | cons i l ih =>
      obtain ⟨b,hb,m,hm,hr⟩ := h i (by simp)
      filter_upwards [ih (fun j hj ↦ h _ (List.mem_cons_of_mem _ hj)),
        eventually_ge_atTop (-m).toNat] with n hn ht'
      obtain ⟨p,hp,hc⟩ := hn
      let k := (m+n).toNat
      have hk : (k:ℤ) = m + n := Int.toNat_of_nonneg (by omega)
      refine ⟨Polynomial.monomial k (⟨b,hb⟩ : E) + p,?_,?_⟩
      · rw [map_add,aeval_monomial,hp,IntermediateField.algebraMap_apply]
        change b * y^k + _ = _
        rw [← zpow_natCast,hk,zpow_add₀ ht.ne_zero,zpow_natCast]
        simp only [List.map_cons,List.sum_cons,hm]
        ring
      · rw [coeff_add,coeff_monomial]
        by_cases h0 : m = 0
        · have hi := hr.mpr h0
          have heq : k = n := by omega
          simp [heq,hi,hc,hm,h0]
        · have hi := mt hr.mp h0
          have hne : k ≠ n := by omega
          simp [hne,hi,hc]
  obtain ⟨n,p,hp,hc⟩ := hp.exists
  have hz : p = 0 := (transcendental_iff_injective.mp ht) (by rw [hp,he,zero_mul,map_zero])
  simpa [hz] using hc.symm

theorem reg_exp {a : A} (h : Reg (j a)) : j (Exp a) ∈ M := by
  obtain ⟨_,f,hf,_,he⟩ := h
  change j (germ f (smooth hf)) = j a at he
  rw [← j_injective he,exp_germ]
  exact Reg.mem ⟨_,_,(analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hf,rfl,rfl⟩

def Projects (E : Fld) : Prop :=
  ∀ {ι : Type} (l : List ι) (a : ι → A) (b : ι → K),
    (∀ i ∈ l, j (a i) ∈ E ∧ j (Exp (a i)) ∈ E ∧ b i ∈ M) →
    (l.map fun i ↦ b i * j (Exp (a i))).sum = 0 →
    ((l.filter (fun i ↦ Reg (j (a i)))).map fun i ↦ b i * j (Exp (a i))).sum = 0

theorem initial : Projects M := by
  intro ι l a b h he
  have hs : l.filter (fun i ↦ Reg (j (a i))) = l := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨h₁,h₂,_⟩ := h i hi
    have hx : (j (a i))′ = Differential.logDeriv (j (Exp (a i))) := by
      rw [Differential.logDeriv,exp_deriv,mul_div_cancel_left₀ _ (j_exp_ne _)]
    exact decide_eq_true (base_descent h₁ h₂ (j_exp_ne _) hx)
  rwa [hs]

private theorem common_root (z : A) (l : List ι) (f : ι → K)
    (h : ∀ i ∈ l, f i ∈ rad E (roots z)) :
    ∃ n : ℕ+, ∀ i ∈ l, f i ∈ adjoin E ({roots z n} : Set K) := by
  induction l with
  | nil => exact ⟨1,by simp⟩
  | cons i l ih =>
    obtain ⟨m,hm⟩ := (compatible z).finite (h i (by simp))
    obtain ⟨n,hn⟩ := ih (fun j hj ↦ h _ (List.mem_cons_of_mem _ hj))
    refine ⟨m*n,fun j hj ↦ ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact (compatible z).include E m n hm
    · rw [mul_comm]
      exact (compatible z).include E n m (hn j hj)

theorem extend {B : Fld} {z : A} (t : Tower B S E) (hz : j z ∈ S)
    (ht : Transcendental E (j (Exp z))) (hprev : Projects E) :
    Projects (rad E (roots z)) := by
  intro ι l a b h he
  obtain ⟨m,hm⟩ := common_root (E := E) z l (fun i ↦ j (a i)) fun i hi ↦ (h i hi).1
  obtain ⟨n,hn⟩ := common_root (E := E) z l (fun i ↦ j (Exp (a i))) fun i hi ↦ (h i hi).2.1
  let y := roots z (m*n)
  have hy : Transcendental E y := (compatible z).trans (by simpa using ht) _
  have aux (i : ι) (hi : i ∈ l) :
      j (a i) ∈ E ∧ ∃ u k, u ∈ E ∧ u ≠ 0 ∧ j (Exp (a i)) = u * y ^ (k : ℤ) := by
    have h₁ := (compatible z).include E m n (hm i hi)
    have h₂ := (compatible z).include E n m (hn i hi)
    rw [mul_comm] at h₂
    have hc (x : K) (hx : x′ = 0) := t.big (M_const x hx)
    apply rosenlicht E t.diff hc (t.sub (root_mem hz (m*n))) hy
      (exp_deriv _) h₁ h₂ (j_exp_ne _)
    rw [Differential.logDeriv,exp_deriv,mul_div_cancel_left₀ _ (j_exp_ne _)]
  let p (i : ι) := j (Exp (a i)) ∈ E
  have hh : ((l.filter p).map fun i ↦ b i * j (Exp (a i))).sum = 0 := by
    refine constant_coeff hy _ _ p ?_ he
    intro i hi
    obtain ⟨_,u,k,hu,hne,he'⟩ := aux i hi
    refine ⟨b i * u,E.mul_mem (t.big (h i hi).2.2) hu,k,by rw [he',mul_assoc],?_⟩
    unfold p
    rw [he',← zpow_mem_iff hy k]
    exact ⟨fun hm ↦ by simpa [hne] using E.div_mem hm hu,fun hm ↦ E.mul_mem hu hm⟩
  have hoc : ∀ i ∈ l.filter p, j (a i) ∈ E ∧ j (Exp (a i)) ∈ E ∧ b i ∈ M := by
    intro i hi
    obtain ⟨hil,hpi⟩ := List.mem_filter.mp hi
    exact ⟨(aux i hil).1,of_decide_eq_true hpi,(h i hil).2.2⟩
  have hip := hprev _ _ _ hoc hh
  have hfilter : (l.filter p).filter (fun i ↦ Reg (j (a i))) =
      l.filter (fun i ↦ Reg (j (a i))) := by
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases hr : Reg (j (a i))
    · have hp : p i := t.big (reg_exp hr)
      simp [hr,hp]
    · simp [hr]
  rwa [hfilter] at hip

end Scalar.Right.Projection
