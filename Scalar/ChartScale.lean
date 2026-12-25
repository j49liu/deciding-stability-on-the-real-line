import Scalar.ChartLeading
import Scalar.Monomials

/-!
# Independent variables for the leading-term test

Positive weights represent small monomials. The reduction to a positive
basis produces an independent family of variables and a monomial
substitution for every original variable. The scalar coordinates of the
basis and the order of the weights may be arbitrary.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Filter Module
open scoped Topology

variable {α V ι κ : Type} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  [Module ℚ V] [Fintype ι]

/-- Multiplicativity and comparisons are needed only eventually. -/
structure Realizes (l : Filter α) (M : V → α → ℝ) : Prop where
  pos : ∀ v, ∀ᶠ x in l, 0 < M v x
  zero : ∀ᶠ x in l, M 0 x = 1
  add : ∀ v w, ∀ᶠ x in l, M (v+w) x = M v x * M w x
  small : ∀ v, 0 < v → Tendsto (M v) l (𝓝 0)

def weight (v : ι → V) (β : Index ι) : V := ∑ i, (β i : ℚ) • v i

def inputs (M : V → α → ℝ) (v : ι → V) (x : α) : Variables ι := fun i => M (v i) x

namespace Realizes

variable {l : Filter α} {M : V → α → ℝ} (h : Realizes l M)
include h

omit [IsOrderedAddMonoid V] in
theorem power (v : V) (n : ℕ) : ∀ᶠ x in l, M ((n : ℚ) • v) x = M v x ^ n := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih =>
    filter_upwards [ih,h.add ((n : ℚ) • v) v] with x hx he
    rw [Nat.cast_succ,add_smul,one_smul,he,hx,pow_succ]

omit [IsOrderedAddMonoid V] [Module ℚ V] [Fintype ι] in
theorem sum (s : Finset ι) (v : ι → V) :
    ∀ᶠ x in l, M (∑ i ∈ s, v i) x = ∏ i ∈ s, M (v i) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using h.zero
  | @insert i s hi ih =>
    filter_upwards [ih,h.add (v i) (∑ j ∈ s, v j)] with x hx he
    rw [Finset.sum_insert hi,Finset.prod_insert hi,he,hx]

omit [IsOrderedAddMonoid V] in
theorem monomial (v : ι → V) (n : Index ι) :
    ∀ᶠ x in l, M (weight v n) x = mon (inputs M v x) n := by
  have hp : ∀ᶠ x in l, ∀ i, M ((n i : ℚ) • v i) x = M (v i) x ^ n i :=
    eventually_all.mpr fun i => h.power (v i) (n i)
  filter_upwards [hp,h.sum Finset.univ (fun i => (n i : ℚ) • v i)] with x hx he
  simp only [weight,he,hx,mon,inputs]

omit [IsOrderedAddMonoid V] [Module ℚ V] in
theorem ratio (v w : V) : ∀ᶠ x in l, M (v - w) x = M v x / M w x := by
  filter_upwards [h.pos w,h.add (v-w) w] with x hp he
  rw [sub_add_cancel] at he
  exact (eq_div_iff hp.ne').mpr he.symm

omit [IsOrderedAddMonoid V] in
theorem ratio_monomial (v : ι → V) (β γ : Index ι) :
    ∀ᶠ x in l, M (weight v γ - weight v β) x =
      mon (inputs M v x) γ / mon (inputs M v x) β := by
  filter_upwards [h.ratio (weight v γ) (weight v β),h.monomial v β,h.monomial v γ]
    with x hx hb hg
  rw [hx,hb,hg]

theorem scale {v : ι → V} (hi : LinearIndependent ℚ v) (hp : ∀ i, 0 < v i) :
    Scale l (inputs M v) (weight v) where
  small := tendsto_pi_nhds.mpr (fun i => h.small _ (hp i))
  pos := eventually_all.mpr (fun i => h.pos (v i))
  independent := weights_injective hi
  ratio β γ hlt := (h.small _ (sub_pos.mpr hlt)).congr' (h.ratio_monomial v β γ)

/-- A monomial substitution of independent small variables suffices for
any finite collection of small monomials. -/
theorem refine [PosSMulMono ℚ V] [Fintype κ] (b : Basis ι ℚ V) (hb : Monomial.Pos b)
    (d : κ → V) (hd : ∀ i, 0 < d i) :
    ∃ v : ι → V, ∃ n : κ → Index ι,
      LinearIndependent ℚ v ∧ (∀ i, 0 < v i) ∧ Scale l (inputs M v) (weight v) ∧
      (∀ i, n i ≠ 0 ∧ weight v (n i) = d i) ∧
      ∀ᶠ x in l, ∀ i, M (d i) x = mon (inputs M v x) (n i) := by
  classical
  have hp : ∀ x ∈ Finset.univ.image d, 0 < x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hd i
  obtain ⟨v,hi,hv,hn⟩ := Monomial.clear_denominators b hb _ hp
  choose n hne he using fun i => hn (d i) (Finset.mem_image_of_mem d (Finset.mem_univ i))
  refine ⟨v,n,hi,hv,h.scale hi hv,fun i => ⟨hne i,he i⟩,eventually_all.mpr ?_⟩
  intro i
  have hh : weight v (n i) = d i := he i
  rw [← hh]
  exact h.monomial v _

end Realizes
end Scalar.Tail.Chart
