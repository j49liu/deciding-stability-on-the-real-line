import Scalar.GermCoefficients

/-!
# Testing multivariate identities on rational grids

Inside any nonempty open subset of the regular domain, one can find a
smaller nonempty open set where all the argument comparisons agree with
pointwise equality. Such a set contains a rational grid with infinitely
many choices for every coordinate. A polynomial vanishing on the grid
is identically zero. This lets us certify both outcomes of the test
without computing any sample points.
-/

namespace Scalar.Germ
open Filter MExpr
open scoped Topology

private theorem many_rationals {S : Set ℝ} {r : ℝ} (h : S ∈ 𝓝 r) :
    Set.Infinite {q : ℚ | (q : ℝ) ∈ S} := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha,hb⟩ := exists_rat_btwn (show r < r + ε by linarith)
  obtain ⟨b,hc,hd⟩ := exists_rat_btwn hb
  refine (Set.Ioo_infinite (Rat.cast_lt.mp hc)).mono ?_
  intro q hq
  have h₁ : (a : ℝ) < q := Rat.cast_lt.mpr hq.1
  have h₂ : (q : ℝ) < b := Rat.cast_lt.mpr hq.2
  apply hball
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith

private theorem rational_grid {U : Set Point} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ S : ℕ → Set ℚ, (∀ i, (S i).Infinite) ∧
      ∀ q : QPoint, (∀ i, q i ∈ S i) → pt q ∈ U := by
  obtain ⟨r,hr⟩ := hn
  have h := ho.mem_nhds hr
  rw [nhds_pi] at h
  obtain ⟨I,_,t,ht,hs⟩ := Filter.mem_pi.mp h
  refine ⟨fun i => {q : ℚ | (q : ℝ) ∈ t i},fun i => many_rationals (ht i),?_⟩
  exact fun _ hq => hs (fun i _ => hq i)

def Matches (eq : Atom → Atom → Bool) (s : Terms) (x : Point) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, eq u v = true ↔ arg x u = arg x v

/-- Every nonempty open subset of the domain contains a nonempty open
subset on which the given predicate holds throughout. -/
def Refines (D : Set Point) (P : Point → Prop) : Prop :=
  ∀ U ⊆ D, IsOpen U → U.Nonempty →
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, P x

theorem Refines.forall_list {D : Set Point} {α : Type} {P : α → Point → Prop}
    (s : List α) (h : ∀ u ∈ s, Refines D (P u)) :
    Refines D (fun x => ∀ u ∈ s, P u x) := by
  induction s with
  | nil =>
    intro U _ ho hn
    exact ⟨U,Set.Subset.rfl,ho,hn,by simp⟩
  | cons u s ih =>
    intro U hd ho hn
    obtain ⟨V,hv,hvo,hvn,hp⟩ := h u (List.mem_cons_self ..) U hd ho hn
    obtain ⟨W,hw,hwo,hwn,hq⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
      V (hv.trans hd) hvo hvn
    refine ⟨W,hw.trans hv,hwo,hwn,?_⟩
    intro x hx v hv'
    rcases List.mem_cons.mp hv' with rfl|ht
    · exact hp x (hw hx)
    · exact hq x hx v ht

/-- Equality of two continuous functions agrees with its germ test on a
nonempty open subset, provided the test works at every regular point. -/
theorem Refines.equality {D : Set Point} {f g : Point → ℂ} {P : Prop}
    (hf : ∀ x ∈ D, ContinuousAt f x) (hg : ∀ x ∈ D, ContinuousAt g x)
    (h : ∀ x ∈ D, P ↔ ∀ᶠ y in 𝓝 x, f y = g y) :
    Refines D (fun x => P ↔ f x = g x) := by
  intro U hd ho hn
  obtain ⟨r,hr⟩ := hn
  by_cases hp : P
  · exact ⟨U,Set.Subset.rfl,ho,⟨r,hr⟩,fun x hx =>
      iff_of_true hp ((h x (hd hx)).mp hp).self_of_nhds⟩
  · have he : ∃ x ∈ U, f x ≠ g x := by
      by_contra! hn
      exact hp ((h r (hd hr)).mpr ((show ∀ᶠ z in 𝓝 r, z ∈ U from ho.mem_nhds hr).mono hn))
    obtain ⟨x,hx,hne⟩ := he
    have he' := ((hf x (hd hx)).sub (hg x (hd hx))).eventually_ne (sub_ne_zero.mpr hne)
    obtain ⟨V,hsub,hopen,hxv⟩ := mem_nhds_iff.mp (he'.and (ho.mem_nhds hx))
    exact ⟨V,fun _ hy => (hsub hy).2,hopen,⟨x,hxv⟩,fun _ hy =>
      iff_of_false hp (sub_ne_zero.mp (hsub hy).1)⟩

private theorem complete (sc : Schanuel) {a : MExpr} {eq : Atom → Atom → Bool}
    {U : Set Point} (ho : IsOpen U) (hn : U.Nonempty)
    (hd : ∀ x ∈ U, a.Defined x) (hm : ∀ x ∈ U, Matches eq (expand a).1 x)
    (hz : ∀ x ∈ U, a.eval x = 0) : cancel eq (expand a).1 = true := by
  obtain ⟨S,hs,hq⟩ := rational_grid ho hn
  rw [cancel_iff]
  intro u hu
  apply MvPolynomial.funext_set (fun i => (Rat.cast : ℚ → GaussQ) '' S i)
    (fun i => (hs i).image Rat.cast_injective.injOn)
  intro y hy
  choose q hq₁ hq₂ using fun i => hy i (Set.mem_univ i)
  have hp := hq q hq₁
  rw [show y = gauss q from (funext hq₂).symm,map_zero]
  exact (total_iff_block sc eq q _ (hm _ hp)).mp ((total_zero_iff a (hd _ hp)).mpr
    (hz _ hp)) u hu

private theorem sound (sc : Schanuel) {a : MExpr} {eq : Atom → Atom → Bool}
    {U : Set Point} (ho : IsOpen U) (hn : U.Nonempty)
    (hd : ∀ x ∈ U, a.Defined x) (hm : ∀ x ∈ U, Matches eq (expand a).1 x)
    (hc : cancel eq (expand a).1 = true) : ∃ x ∈ U, a.eval x = 0 := by
  obtain ⟨S,hs,hq⟩ := rational_grid ho hn
  choose q hq₁ using fun i => (hs i).nonempty
  have hp := hq q hq₁
  refine ⟨_,hp,(total_zero_iff a (hd _ hp)).mp ?_⟩
  apply (total_iff_block sc eq q _ (hm _ hp)).mpr
  intro u hu
  rw [(cancel_iff eq _).mp hc u hu,map_zero]

/-- A correct generic comparison table decides the zero germ. -/
theorem sample_test (sc : Schanuel) {a : MExpr} {r : Point} (ha : a.Defined r)
    {eq : Atom → Atom → Bool}
    (hm : Refines {x | a.Defined x} (Matches eq (expand a).1)) :
    cancel eq (expand a).1 = true ↔ ∀ᶠ x in 𝓝 r, a.eval x = 0 := by
  constructor
  · intro hc
    filter_upwards [regular_near ha] with x hx
    by_contra hn
    have he := (regular_near hx).and ((MExpr.continuousAt hx).eventually_ne hn)
    obtain ⟨U,hu,ho,hxu⟩ := mem_nhds_iff.mp he
    obtain ⟨V,hv,hvo,hvn,hp⟩ := hm U (fun _ hy => (hu hy).1) ho ⟨x,hxu⟩
    obtain ⟨y,hy,hyz⟩ := sound sc hvo hvn (fun _ hy => (hu (hv hy)).1) hp hc
    exact (hu (hv hy)).2 hyz
  · intro hz
    obtain ⟨U,hu,ho,hru⟩ := mem_nhds_iff.mp ((regular_near ha).and hz)
    obtain ⟨V,hv,hvo,hvn,hp⟩ := hm U (fun _ hy => (hu hy).1) ho ⟨r,hru⟩
    exact complete sc hvo hvn (fun _ hy => (hu (hv hy)).1) hp (fun _ hy => (hu (hv hy)).2)

end Scalar.Germ
