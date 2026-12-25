import Mathlib

/-!
# Refining a positive rational basis

The group here is the ordered vector space of exponents, in additive notation.
Positivity corresponds to a monomial that tends to zero. A single shear replaces
one positive generator and enlarges the cone spanned by the generators.
-/
namespace Scalar.Tail.Monomial
open Module Set
noncomputable section
variable {V ι : Type} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  [Module ℚ V] [PosSMulMono ℚ V] [Fintype ι]

def Pos (b : Basis ι ℚ V) : Prop := ∀ i, 0 < b i

def InCone (b : Basis ι ℚ V) (x : V) : Prop := ∀ i, 0 ≤ b.repr x i

omit [PosSMulMono ℚ V] in
theorem shear (b : Basis ι ℚ V) (hb : Pos b) (i j : ι) (hij : i ≠ j)
    (q : ℚ) (hq : 0 < q) (hlt : q • b j < b i) :
    ∃ c : Basis ι ℚ V, Pos c ∧ (∀ x, InCone b x → InCone c x) ∧
      (∀ x, c.repr x j = b.repr x j + q * b.repr x i) ∧
      (∀ x k, k ≠ j → c.repr x k = b.repr x k) := by
  classical
  let v := Function.update (⇑b) i (b i - q • b j)
  have hv : ⊤ ≤ Submodule.span ℚ (range v) := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    have hm (u : ι) : v u ∈ Submodule.span ℚ (range v) := Submodule.subset_span (mem_range_self _)
    by_cases hk : k = i
    · subst k
      have h := (Submodule.span ℚ (range v)).add_mem (hm i)
        ((Submodule.span ℚ (range v)).smul_mem q (hm j))
      simpa [v, hij.symm] using h
    · simpa [v,hk] using hm k
  let c := Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank hv (finrank_eq_card_basis b).symm) hv
  have he (x : V) :
      x = (∑ k, (b.repr x k) • c k) + (q * b.repr x i) • c j := by
    have hh : ∀ k, c k = b k - (if i = k then q • b j else 0) := by
      intro k
      by_cases h : i = k
      · subst k; simp [c,v]
      · simp [c,v,h,Ne.symm h]
    simp_rw [hh, smul_sub, Finset.sum_sub_distrib]
    simp [hij, b.sum_repr, smul_ite, smul_smul, mul_comm]
  have coord (x : V) (k : ι) :
      c.repr x k = b.repr x k + if j = k then q * b.repr x i else 0 := by
    have h := congrArg (fun y => c.repr y k) (he x)
    by_cases hk : j = k <;> simpa [hk, map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self_apply,
      mul_ite, smul_eq_mul, Finsupp.single_apply] using h
  refine ⟨c, ?_, ?_, fun x => by simp [coord], fun x k hk => by simp [coord,hk.symm]⟩
  · intro k
    by_cases h : k = i
    · subst k; simpa [c,v] using sub_pos.mpr hlt
    · simpa [c,v,h] using hb k
  · intro x hx k
    rw [coord]
    exact add_nonneg (hx k) (by split; exact mul_nonneg hq.le (hx i); exact le_rfl)

/-- Each shear removes one nonzero coordinate of the target. -/
theorem insert_one (b : Basis ι ℚ V) (hb : Pos b) (x : V) (hx : 0 < x) :
    ∃ c : Basis ι ℚ V, Pos c ∧ InCone c x ∧ ∀ y, InCone b y → InCone c y := by
  classical
  suffices H : ∀ m : ℕ, ∀ b : Basis ι ℚ V, Pos b → (b.repr x).support.card ≤ m →
      ∃ c : Basis ι ℚ V, Pos c ∧ InCone c x ∧ ∀ y, InCone b y → InCone c y from
    H _ b hb le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro b hb hm
    by_cases hall : InCone b x
    · exact ⟨b,hb,hall,fun _ h => h⟩
    unfold InCone at hall
    push Not at hall
    obtain ⟨j,hj⟩ := hall
    obtain ⟨i,hi⟩ : ∃ i, 0 < b.repr x i := by
      by_contra! hn
      apply hx.not_ge
      rw [← b.sum_repr x]
      exact Finset.sum_nonpos fun k _ => smul_nonpos_of_nonpos_of_nonneg (hn k) (hb k).le
    have hij : i ≠ j := fun h => by subst j; linarith
    let q := -(b.repr x j) / b.repr x i
    have hq : 0 < q := div_pos (neg_pos.mpr hj) hi
    have hne : q • b j ≠ b i := by
      intro he
      have := congrArg (fun v => b.repr v i) he
      simp [hij.symm] at this
    have step (a d : ι) (had : a ≠ d) (hnd : b.repr x d ≠ 0)
        (p : ℚ) (hp : 0 < p) (hlt : p • b d < b a)
        (hz : b.repr x d + p * b.repr x a = 0) :
        ∃ c : Basis ι ℚ V, Pos c ∧ InCone c x ∧ ∀ y, InCone b y → InCone c y := by
      obtain ⟨c,hc,hcone,hd,hk⟩ := shear b hb a d had p hp hlt
      have hs : (c.repr x).support ⊂ (b.repr x).support := by
        refine ⟨fun k h => ?_,fun h => ?_⟩
        · rw [Finsupp.mem_support_iff] at h ⊢
          by_cases he : k = d
          · subst k; exact (h ((hd x).trans hz)).elim
          · rwa [hk x k he] at h
        · exact (Finsupp.mem_support_iff.mp (h (Finsupp.mem_support_iff.mpr hnd))) ((hd x).trans hz)
      obtain ⟨w,hw,hw',hh⟩ := ih _ ((Finset.card_lt_card hs).trans_le hm) c hc le_rfl
      exact ⟨w, hw, hw', fun y hy => hh y (hcone y hy)⟩
    rcases hne.lt_or_gt with h|h
    · exact step i j hij hj.ne q hq h (by unfold q; field_simp; ring)
    · refine step j i hij.symm hi.ne' q⁻¹ (by positivity) ?_ ?_
      · by_contra! hge
        have t := smul_le_smul_of_nonneg_left hge hq.le
        rw [smul_inv_smul₀ hq.ne'] at t
        exact h.not_ge t
      · unfold q; field_simp [hj.ne]; ring

theorem refine_basis (b : Basis ι ℚ V) (hb : Pos b) (S : Finset V)
    (hp : ∀ x ∈ S, 0 < x) :
    ∃ c : Basis ι ℚ V, Pos c ∧ ∀ x ∈ S, InCone c x := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨b,hb,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨c,hc,hs⟩ := ih fun y hy => hp y (Finset.mem_insert_of_mem hy)
    obtain ⟨u,hu,hx,hh⟩ := insert_one c hc x (hp _ (Finset.mem_insert_self ..))
    exact ⟨u,hu,fun y hy => (Finset.mem_insert.mp hy).elim (fun h => h.symm ▸ hx)
      fun h => hh y (hs y h)⟩

/-- A common positive denominator clears every coordinate and leaves
a nonconstant monomial for each target. -/
theorem clear_denominators (b : Basis ι ℚ V) (hb : Pos b) (S : Finset V)
    (hp : ∀ x ∈ S, 0 < x) :
    ∃ u : ι → V, LinearIndependent ℚ u ∧ (∀ i, 0 < u i) ∧
      ∀ x ∈ S, ∃ n : ι → ℕ, n ≠ 0 ∧ ∑ i, (n i : ℚ) • u i = x := by
  classical
  obtain ⟨c,hc,hs⟩ := refine_basis b hb S hp
  let d := ∏ x ∈ S, ∏ i, (c.repr x i).den
  have hd : 0 < d :=
    Finset.prod_pos fun x _ => Finset.prod_pos fun i _ => Rat.den_pos _
  have hd' : 0 < (d:ℚ) := by exact_mod_cast hd
  let u := fun i => (d:ℚ)⁻¹ • c i
  have hc' : ∀ i, (d:ℚ) • u i = c i := fun i => smul_inv_smul₀ hd'.ne' _
  refine ⟨u, ?_, ?_, fun x hx => ?_⟩
  · apply linearIndependent_of_top_le_span_of_card_eq_finrank _ (finrank_eq_card_basis c).symm
    rw [← c.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [← hc']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  · intro i
    by_contra! hh
    have hw := smul_nonpos_of_nonneg_of_nonpos hd'.le hh
    rw [hc'] at hw
    exact (hc i).not_ge hw
  · have hq : ∀ i, ∃ n : ℕ, (n:ℚ) = c.repr x i * d := by
      intro i
      have hh : (c.repr x i).den ∣ d :=
        (Finset.dvd_prod_of_mem (fun i => (c.repr x i).den) (Finset.mem_univ i)).trans
          (Finset.dvd_prod_of_mem (fun x => ∏ j, (c.repr x j).den) hx)
      obtain ⟨k,hk⟩ := hh
      refine ⟨(c.repr x i).num.toNat * k, ?_⟩
      rw [hk,Nat.cast_mul,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
      have hh := Rat.num_nonneg.mpr (hs x hx i)
      exact_mod_cast congrArg (fun a : ℤ => a * k) (Int.toNat_of_nonneg hh)
    choose n hn using hq
    have he : ∑ i, (n i:ℚ) • u i = x := by
      simp_rw [hn,mul_smul,hc']
      exact c.sum_repr x
    refine ⟨n,fun hn => (hp _ hx).ne ?_,he⟩
    simpa [hn] using he

end
end Scalar.Tail.Monomial
