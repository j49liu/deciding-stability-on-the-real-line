import Mathlib

/-!
# Right-hand analytic germs

Every original subexpression is real analytic on a punctured interval.
Working on its positive half suffices. We take the fraction field so
that zeros of a denominator may accumulate at zero.
-/

noncomputable section
namespace Scalar.Right
open Filter Set
open scoped Topology

abbrev U := 𝓝[>] (0 : ℝ)
abbrev G := Germ U ℂ
def Smooth (f : ℝ → ℂ) := ∀ᶠ t in U, AnalyticAt ℝ f t

variable {f g : ℝ → ℂ}

theorem Smooth.const (c : ℂ) : Smooth (fun _ => c) :=
  Eventually.of_forall fun _ => analyticAt_const

theorem Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth (f+g) :=
  (hf.and hg).mono fun _ h => h.1.add h.2

theorem Smooth.neg (hf : Smooth f) : Smooth (-f) :=
  hf.mono fun _ h => h.neg

theorem Smooth.mul (hf : Smooth f) (hg : Smooth g) : Smooth (f*g) :=
  (hf.and hg).mono fun _ h => h.1.mul h.2

theorem Smooth.derivative (hf : Smooth f) : Smooth (deriv f) :=
  hf.mono fun _ h => h.deriv

theorem Smooth.exp (hf : Smooth f) : Smooth (fun t => Complex.exp (f t)) :=
  hf.mono fun _ h => (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h

theorem near {p : ℝ → Prop} (h : ∀ᶠ t in U, p t) :
    ∀ᶠ t in U, ∀ᶠ y in 𝓝 t, p y := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact mem_of_superset (Ioo_mem_nhdsGT (show 0 < u from hu)) fun _ ht =>
    mem_of_superset (isOpen_Ioo.mem_nhds ht) hs

def ring : Subring G where
  carrier := {a | ∃ f, Smooth f ∧ (f : G) = a}
  zero_mem' := ⟨_,Smooth.const 0,rfl⟩
  one_mem' := ⟨_,Smooth.const 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩

abbrev A := ↥ring

def germ (f : ℝ → ℂ) (hf : Smooth f) : A := ⟨_,f,hf,rfl⟩

theorem cases (a : A) : ∃ f, ∃ hf : Smooth f, a = germ f hf := by
  obtain ⟨f,hf,h⟩ := a.property
  exact ⟨f,hf,Subtype.ext h.symm⟩

theorem germ_eq {hf : Smooth f} {hg : Smooth g} :
    germ f hf = germ g hg ↔ f =ᶠ[U] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem germ_zero {hf : Smooth f} : germ f hf = 0 ↔ ∀ᶠ t in U, f t = 0 :=
  germ_eq (hg := Smooth.const 0)

theorem eq_zero_of_product (hf : Smooth f) (hg : Smooth g)
    (h : ∀ᶠ t in U, f t * g t = 0) (hn : ¬∀ᶠ t in U, f t = 0) :
    ∀ᶠ t in U, g t = 0 := by
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf.and hg).and h)
  have hi : Ioo 0 u ∈ U := Ioo_mem_nhdsGT hu
  have hn' : ∃ z ∈ Ioo 0 u, f z ≠ 0 := by
    by_contra! hh
    exact hn (mem_of_superset hi hh)
  obtain ⟨z,hz,hf'⟩ := hn'
  have he : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hz, (hs hz).1.1.continuousAt.eventually_ne hf']
      with t ht hnt
    exact (mul_eq_zero.mp (hs ht).2).resolve_left hnt
  have hga : AnalyticOnNhd ℝ g (Ioo 0 u) := fun _ ht => (hs ht).1.2
  exact mem_of_superset hi
    (hga.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Ioo hz he)

instance : NoZeroDivisors A where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := cases a
    obtain ⟨g,hg,rfl⟩ := cases b
    intro h
    apply or_iff_not_imp_left.mpr
    rw [germ_zero,germ_zero]
    exact eq_zero_of_product hf hg ((germ_zero (hf := hf.mul hg)).mp h)

instance : IsDomain A := NoZeroDivisors.to_isDomain _

abbrev K := FractionRing A
abbrev j := algebraMap A K
theorem j_injective : Function.Injective j := IsFractionRing.injective A K

def cst (c : ℂ) : A := germ _ (Smooth.const c)

theorem cst_injective : Function.Injective cst := by
  intro a b h
  exact (germ_eq.mp h).exists.choose_spec

instance : CharZero A where
  cast_injective m n h := by
    have hcast (k : ℕ) : (k : A) = cst k := by
      induction k with
      | zero => simp only [Nat.cast_zero]; rfl
      | succ k ih => simp only [Nat.cast_succ,ih]; rfl
    rw [hcast,hcast] at h
    exact_mod_cast cst_injective h

end Scalar.Right
