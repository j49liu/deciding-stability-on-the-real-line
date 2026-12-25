import Scalar.ChartTame

/-!
# Differentiation with a tame vector field

All estimates are germs for the joint filter with time tending to infinity
and the angles tending to a fixed center. Differentiation in a constant
coordinate direction preserves exponential height.
-/
noncomputable section
namespace Scalar.Tail.Asymptotic

open Filter Set Topology
open scoped ContDiff

variable {d : ℕ} {c : Ang d} {S : Set (Term d)} {h : ℕ} {A : Term d}

theorem within_tube {P : Point d → Prop} (hp : ∀ᶠ p in tube c, P p) :
    ∀ᶠ p in tube c, ∀ᶠ q in 𝓝 p, P q := by
  obtain ⟨u,hu,v,hv,h⟩ := eventually_prod_iff.mp hp
  obtain ⟨t,ht⟩ := eventually_atTop.mp hu
  obtain ⟨s,hs,ho,hc⟩ := mem_nhds_iff.mp hv
  refine eventually_prod_iff.mpr ⟨_,eventually_gt_atTop t,_,ho.mem_nhds hc,?_⟩
  intro r hr z hz
  rw [nhds_prod_eq]
  exact eventually_prod_iff.mpr ⟨_,lt_mem_nhds hr,_,ho.mem_nhds hz,fun {_} h1 {_} h2 =>
    h (ht _ h1.le) (hs h2)⟩

theorem positive_time (c : Ang d) : ∀ᶠ p in tube c, 0 < p.1 :=
  tendsto_fst.eventually (eventually_gt_atTop _)

theorem TameWithin.smooth (ha : TameWithin c S h A) :
    ∀ᶠ p in tube c, ContDiffAt ℝ ∞ A p := by
  induction ha with
  | rat q => exact Eventually.of_forall fun _ => contDiffAt_const
  | power q =>
    filter_upwards [positive_time c] with p hp
    exact contDiffAt_fst.rpow_const_of_ne hp.ne'
  | sinAngle i | cosAngle i => exact Eventually.of_forall fun _ => by fun_prop
  | add _ _ i j => exact (i.and j).mono fun _ hh => hh.1.add hh.2
  | sub _ _ i j => exact (i.and j).mono fun _ hh => hh.1.sub hh.2
  | mul _ _ i j => exact (i.and j).mono fun _ hh => hh.1.mul hh.2
  | div _ _ hn i j =>
    filter_upwards [i,j,hn] with p h k l; exact h.div k l
  | exp _ _ i => exact i.mono fun _ hh => hh.exp
  | sin _ _ i => exact i.mono fun _ hh => hh.sin
  | cos _ _ i => exact i.mono fun _ hh => hh.cos
  | congr _ he i =>
    filter_upwards [within_tube he,i] with p hp hi
    exact hi.congr_of_eventuallyEq (EventuallyEq.symm hp)

def along (v : Point d → Point d) (f : Term d) : Term d := fun p => fderiv ℝ f p (v p)

def PathD (v : Point d → Point d) (F G : Term d) (p : Point d) : Prop :=
    HasDerivAt (fun s : ℝ => F (p + s • v p)) (G p) 0

theorem TameWithin.along_of_path {v : Point d → Point d} {B : Term d}
    (ha : TameWithin c S h A) (hb : TameWithin c S h B)
    (hpath : ∀ᶠ p in tube c, PathD v A B p) : TameWithin c S h (along v A) := by
  apply hb.congr
  filter_upwards [ha.smooth,hpath] with p hp he
  exact HasDerivAt.unique he ((hp.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (v p))

theorem TameWithin.path (ha : TameWithin c S h A) (v : Point d → Point d) :
    ∀ᶠ p in tube c, PathD v A (along v A) p :=
  ha.smooth.mono fun p hp => (hp.differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (v p)


variable {v : Point d → Point d}

private theorem fst_path (v : Point d → Point d) (p : Point d) :
    HasDerivAt (fun s : ℝ => (p + s • v p).1) (v p).1 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v p).1).const_add p.1

private theorem snd_path (v : Point d → Point d) (p : Point d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => (p + s • v p).2 i) ((v p).2 i) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const ((v p).2 i)).const_add (p.2 i)

/-- Total differentiation preserves a specified bound on height if the
velocity already has that height or less. -/
theorem TameWithin.total (ha : TameWithin c S h A) {k : ℕ} (hk : h ≤ k)
    (vt : TameWithin c S k (fun p => (v p).1))
    (vz : ∀ i, TameWithin c S k (fun p => (v p).2 i)) :
    TameWithin c S k (along v A) := by
  induction ha with
  | rat q =>
    apply (TameWithin.rat q).along_of_path .zero
    exact Eventually.of_forall fun _ => hasDerivAt_const _ _
  | power q =>
    apply (TameWithin.power q).along_of_path ((vt.mul (.rat q)).mul (.power (q-1)))
    filter_upwards [positive_time c] with p hp
    have hh := (fst_path v p).rpow_const (p := (q:ℝ)) (Or.inl (by simpa using hp.ne'))
    simpa [PathD] using hh
  | sinAngle i =>
    apply (TameWithin.sinAngle i).along_of_path ((TameWithin.cosAngle i).mul (vz i))
    exact Eventually.of_forall fun p => by simpa [PathD] using (snd_path v p i).sin
  | cosAngle i =>
    apply (TameWithin.cosAngle i).along_of_path ((TameWithin.sinAngle i).neg.mul (vz i))
    exact Eventually.of_forall fun p => by simpa [PathD] using (snd_path v p i).cos
  | add ha hb ia ib =>
    apply ((ha.add hb).mono (Set.Subset.refl _) hk).along_of_path ((ia hk).add (ib hk))
    filter_upwards [ha.path v,hb.path v] with p hx hy
    exact HasDerivAt.add hx hy
  | sub ha hb ia ib =>
    apply ((ha.sub hb).mono (Set.Subset.refl _) hk).along_of_path ((ia hk).sub (ib hk))
    filter_upwards [ha.path v,hb.path v] with p hx hy
    exact HasDerivAt.sub hx hy
  | mul ha hb ia ib =>
    apply ((ha.mul hb).mono (Set.Subset.refl _) hk).along_of_path
      (((ia hk).mul (hb.mono (Set.Subset.refl _) hk)).add
        ((ha.mono (Set.Subset.refl _) hk).mul (ib hk)))
    filter_upwards [ha.path v,hb.path v] with p hx hy
    unfold PathD at *
    simpa using! hx.mul hy
  | div ha hb hn ia ib =>
    have h1 := ha.mono (Set.Subset.refl _) hk
    have h2 := hb.mono (Set.Subset.refl _) hk
    apply (h1.div h2 hn).along_of_path ((((ia hk).mul h2).sub (h1.mul (ib hk))).div
      (h2.mul h2) (hn.mono fun _ h => mul_ne_zero h h))
    filter_upwards [ha.path v,hb.path v,hn] with p hx hy hz
    unfold PathD at *
    simpa [sq] using! hx.div hy (by simpa using hz)
  | sin ha hb ia =>
    apply ((ha.sin hb).mono (Set.Subset.refl _) hk).along_of_path
      (((ha.cos hb).mono (Set.Subset.refl _) hk).mul (ia hk))
    filter_upwards [ha.path v] with p hx
    unfold PathD at *
    simpa using! hx.sin
  | cos ha hb ia =>
    apply ((ha.cos hb).mono (Set.Subset.refl _) hk).along_of_path
      (((ha.sin hb).mono (Set.Subset.refl _) hk).neg.mul (ia hk))
    filter_upwards [ha.path v] with p hx
    unfold PathD at *
    simpa using! hx.cos
  | exp ha hm ia =>
    have h1 := (ha.exp hm).mono (Set.Subset.refl _) hk
    apply h1.along_of_path (h1.mul (ia (Nat.le_of_succ_le hk)))
    filter_upwards [ha.path v] with p hx
    unfold PathD at *
    simpa using! hx.exp
  | congr ha he ia =>
    apply (ia hk).congr
    filter_upwards [within_tube he] with p hp
    exact congrArg (fun L : Point d →L[ℝ] ℝ => L (v p)) (EventuallyEq.fderiv_eq hp)

end Scalar.Tail.Asymptotic
