import Scalar.ChartTame

/-!
# Coefficients at a common generic angle

A coefficient agrees locally with a multivariate elementary expression.
Its defining expression and its regular domain are both periodic in
each angle. Generic centers simultaneously rule out accidental zeros
for all regular elementary expressions, whether periodic or not.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Set
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : Ang d → ℝ}

def aenv (θ : Ang d) := env (0,θ)

theorem continuous_aenv : Continuous (aenv (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | zero => exact continuous_const
  | succ i =>
    by_cases hi : i < d
    · simpa only [aenv,env,dite_eq_left hi] using (continuous_apply (⟨i,hi⟩ : Fin d) :
        Continuous (fun θ : Ang d => θ ⟨i,hi⟩))
    · simp [aenv,env,hi]; exact continuous_const

def Periodic (d : ℕ) (f : MExpr) : Prop :=
  ∀ x y : Ang d, (∀ i, Real.sin (x i) = Real.sin (y i) ∧ Real.cos (x i) = Real.cos (y i)) →
    (f.Defined (aenv x) ↔ f.Defined (aenv y)) ∧ f.eval (aenv x) = f.eval (aenv y)

def Coefficient (c : Ang d) (a : Ang d → ℝ) : Prop :=
  ∃ f : MExpr, Periodic d f ∧ f.Defined (aenv c) ∧
    ∀ᶠ θ in 𝓝 c, a θ = f.eval (aenv θ)

def Good (c : Ang d) : Prop :=
  ∀ f : MExpr, f.Defined (aenv c) → f.eval (aenv c) = 0 →
    ∀ᶠ θ in 𝓝 c, f.eval (aenv θ) = 0

theorem good_residual (d : ℕ) : ∀ᶠ c : Ang d in residual (Ang d), Good c := by
  let : Countable MExpr := MExpr.code_injective.countable
  apply eventually_countable_forall.mpr
  intro f
  let S := {c : Ang d | f.Defined (aenv c) → f.eval (aenv c) = 0 →
    ∀ᶠ θ in 𝓝 c, f.eval (aenv θ) = 0}
  suffices hs : Dense (interior S) from
    mem_of_superset (residual_of_dense_open isOpen_interior hs) interior_subset
  rw [dense_iff_inter_open]
  intro U ho hn
  by_cases h : ∃ θ ∈ U, f.Defined (aenv θ) ∧ f.eval (aenv θ) ≠ 0
  · obtain ⟨θ,hθ,hd,he⟩ := h
    refine ⟨θ,hθ,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact ((continuous_aenv.tendsto θ).eventually
      ((MExpr.continuousAt hd).eventually_ne he)).mono fun _ hne _ hz => (hne hz).elim
  · push Not at h
    obtain ⟨θ,hθ⟩ := hn
    refine ⟨θ,hθ,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ho.mem_nhds hθ) ?_)⟩
    intro y hy hd _
    filter_upwards [ho.mem_nhds hy,(continuous_aenv.tendsto y).eventually
      (MExpr.regular_near hd)] with z hz hg
    exact h z hz hg

theorem good_dense (d : ℕ) : Dense {c : Ang d | Good c} :=
  dense_of_mem_residual (good_residual d)

namespace Coefficient

theorem vanishes (ha : Coefficient c a) (hc : Good c) (hz : a c = 0) :
    ∀ᶠ θ in 𝓝 c, a θ = 0 := by
  obtain ⟨f,_,hd,he⟩ := ha
  exact (he.and (hc f hd (he.self_of_nhds.symm.trans hz))).mono fun _ h => h.1.trans h.2

theorem congr (ha : Coefficient c a) (he : a =ᶠ[𝓝 c] b) : Coefficient c b := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  exact ⟨f,hp,hd,(he.and hf).mono fun _ h => h.1.symm.trans h.2⟩

theorem nat (n : ℕ) : Coefficient c (fun _ => (n : ℝ)) :=
  ⟨.nat n,fun _ _ _ => ⟨Iff.rfl,rfl⟩,trivial,Eventually.of_forall fun _ => rfl⟩

theorem zero : Coefficient c 0 := by simpa using! (nat (c := c) 0)
theorem one : Coefficient c 1 := by simpa using! (nat (c := c) 1)

theorem add (ha : Coefficient c a) (hb : Coefficient c b) : Coefficient c (a+b) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  obtain ⟨g,hq,he,hg⟩ := hb
  exact ⟨.add f g,fun x y h => ⟨and_congr (hp x y h).1 (hq x y h).1,
    congrArg₂ (·+·) (hp x y h).2 (hq x y h).2⟩,⟨hd,he⟩,
    (hf.and hg).mono fun _ h => congrArg₂ (·+·) h.1 h.2⟩

theorem sub (ha : Coefficient c a) (hb : Coefficient c b) : Coefficient c (a-b) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  obtain ⟨g,hq,he,hg⟩ := hb
  exact ⟨.sub f g,fun x y h => ⟨and_congr (hp x y h).1 (hq x y h).1,
    congrArg₂ (·-·) (hp x y h).2 (hq x y h).2⟩,⟨hd,he⟩,
    (hf.and hg).mono fun _ h => congrArg₂ (·-·) h.1 h.2⟩

theorem neg (ha : Coefficient c a) : Coefficient c (-a) := by simpa using zero.sub ha

theorem mul (ha : Coefficient c a) (hb : Coefficient c b) : Coefficient c (a*b) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  obtain ⟨g,hq,he,hg⟩ := hb
  exact ⟨.mul f g,fun x y h => ⟨and_congr (hp x y h).1 (hq x y h).1,
    congrArg₂ (·*·) (hp x y h).2 (hq x y h).2⟩,⟨hd,he⟩,
    (hf.and hg).mono fun _ h => congrArg₂ (·*·) h.1 h.2⟩

theorem div (ha : Coefficient c a) (hb : Coefficient c b) (hn : b c ≠ 0) :
    Coefficient c (a/b) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  obtain ⟨g,hq,he,hg⟩ := hb
  exact ⟨.div f g,fun x y h => ⟨and_congr (hp x y h).1
    (and_congr (hq x y h).1 (by rw [(hq x y h).2])),
    congrArg₂ (·/·) (hp x y h).2 (hq x y h).2⟩,
    ⟨hd,he,fun h => hn (hg.self_of_nhds.trans h)⟩,
    (hf.and hg).mono fun _ h => congrArg₂ (·/·) h.1 h.2⟩

theorem rat (q : ℚ) : Coefficient c (fun _ => (q : ℝ)) := by
  have h : Coefficient c (fun _ => (q.num : ℝ)) := by
    apply ((nat q.num.toNat).sub (nat (c := c) (-q.num).toNat)).congr
    exact Eventually.of_forall fun _ => by
      simp only [Pi.sub_apply]
      exact_mod_cast (show (q.num.toNat:ℤ) - (-q.num).toNat = q.num by omega)
  have he := h.div (nat q.den) (by exact_mod_cast (Nat.ne_of_gt q.den_pos))
  exact he.congr (Eventually.of_forall fun _ => (Rat.cast_def q).symm)

theorem sin (ha : Coefficient c a) : Coefficient c (fun θ => Real.sin (a θ)) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  exact ⟨.sin f,fun x y h => ⟨(hp x y h).1,congrArg Real.sin (hp x y h).2⟩,hd,
    hf.mono fun _ h => congrArg Real.sin h⟩

theorem exp (ha : Coefficient c a) : Coefficient c (fun θ => Real.exp (a θ)) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  exact ⟨.exp f,fun x y h => ⟨(hp x y h).1,congrArg Real.exp (hp x y h).2⟩,hd,
    hf.mono fun _ h => congrArg Real.exp h⟩

private def cosine (f : MExpr) : MExpr :=
  let s := MExpr.sin (.div f (.nat 2))
  .sub (.nat 1) (.mul (.nat 2) (.mul s s))

private theorem cosine_eval (f : MExpr) (x : MExpr.Point) :
    (cosine f).eval x = Real.cos (f.eval x) := by
  simp only [cosine,MExpr.eval]
  norm_num
  rw [show Real.cos (f.eval x) = Real.cos (2 * (f.eval x / 2)) by congr 1; ring,
    Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (f.eval x / 2)]

private theorem cosine_defined (f : MExpr) (x : MExpr.Point) :
    (cosine f).Defined x ↔ f.Defined x := by norm_num [cosine,MExpr.Defined,MExpr.eval]

theorem cos (ha : Coefficient c a) : Coefficient c (fun θ => Real.cos (a θ)) := by
  obtain ⟨f,hp,hd,hf⟩ := ha
  refine ⟨cosine f,?_,(cosine_defined _ _).mpr hd,?_⟩
  · intro x y h
    simp only [cosine_eval,cosine_defined,(hp x y h).1,(hp x y h).2]
    simp
  · exact hf.mono fun _ h => (congrArg Real.cos h).trans (cosine_eval _ _).symm

theorem sinAngle (i : Fin d) : Coefficient c (fun θ => Real.sin (θ i)) := by
  refine ⟨.sin (.var (i.val+1)),?_,trivial,?_⟩
  · intro x y h
    simpa [MExpr.Defined,MExpr.eval,aenv,env] using (h i).1
  · simp [MExpr.eval,aenv,env]

theorem cosAngle (i : Fin d) : Coefficient c (fun θ => Real.cos (θ i)) := by
  refine ⟨cosine (.var (i.val+1)),?_,(cosine_defined _ _).mpr trivial,?_⟩
  · intro x y h
    simpa [cosine_defined,cosine_eval,MExpr.Defined,MExpr.eval,aenv,env] using (h i).2
  · simp [cosine_eval,MExpr.eval,aenv,env]

end Coefficient
end Scalar.Tail.Asymptotic
