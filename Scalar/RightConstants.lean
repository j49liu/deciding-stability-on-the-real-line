import Scalar.RightDiff

/-! The constant field consists of the complex numbers. -/
noncomputable section
namespace Scalar.Right
open Filter Set Metric
open scoped Topology Differential

theorem j_ne {a : A} (ha : a ≠ 0) : j a ≠ 0 :=
  fun h => ha (j_injective (h.trans (map_zero j).symm))

@[simp] theorem j_exp_ne (a : A) : j (Exp a) ≠ 0 := j_ne (exp_ne _)

theorem proportional {a b : A} (hb : b ≠ 0) (h : b * d a = a * d b) :
    ∃ c : ℂ, a = cst c * b := by
  obtain ⟨f,hf,rfl⟩ := cases a
  obtain ⟨g,hg,rfl⟩ := cases b
  rw [ne_eq,germ_zero] at hb
  rw [d_germ,d_germ] at h
  have hd := (germ_eq (hf := hg.mul hf.derivative) (hg := hf.mul hg.derivative)).mp h
  obtain ⟨u,hu,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf.and hg).and hd)
  have hi : Ioo 0 u ∈ U := Ioo_mem_nhdsGT hu
  have hn : ∃ z ∈ Ioo 0 u, g z ≠ 0 := by
    by_contra! hh
    exact hb (mem_of_superset hi hh)
  obtain ⟨z,hz,hgz⟩ := hn
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hz) ((hs hz).1.2.continuousAt.eventually_ne hgz))
  have hdiff : DifferentiableOn ℝ (f/g) (ball z r) := by
    intro t ht
    obtain ⟨hi,hne⟩ := hr' ht
    exact ((hs hi).1.1.differentiableAt.div (hs hi).1.2.differentiableAt hne).differentiableWithinAt
  have hzero : EqOn (deriv (f/g)) 0 (ball z r) := by
    intro t ht
    obtain ⟨hi,hne⟩ := hr' ht
    obtain ⟨⟨hf',hg'⟩,he⟩ := hs hi
    rw [deriv_div hf'.differentiableAt hg'.differentiableAt hne,mul_comm (deriv f t)]
    change g t * deriv f t = f t * deriv g t at he
    rw [he,sub_self,zero_div]; rfl
  obtain ⟨c,hc⟩ := isOpen_ball.exists_is_const_of_deriv_eq_zero
    (convex_ball z r).isPreconnected hdiff hzero
  have he : f =ᶠ[𝓝 z] (fun _ => c) * g := by
    filter_upwards [ball_mem_nhds z hr] with t ht
    exact (div_eq_iff (hr' ht).2).mp (hc t ht)
  have hfa : AnalyticOnNhd ℝ f (Ioo 0 u) := fun _ ht => (hs ht).1.1
  have hga : AnalyticOnNhd ℝ g (Ioo 0 u) := fun _ ht => (hs ht).1.2
  refine ⟨c,(germ_eq (hg := (Smooth.const c).mul hg)).mpr (mem_of_superset hi ?_)⟩
  exact hfa.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hga)
    isPreconnected_Ioo hz he

local instance (priority := high) : Algebra ℤ K := Ring.toIntAlgebra K

theorem constants (z : K) (h : z′ = 0) : ∃ c, z = j (cst c) := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective A z
  have hb' := nonZeroDivisors.ne_zero hb
  change (j a / j b)′ = 0 at h
  rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,j_deriv,j_deriv] at h
  have hp := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (pow_ne_zero _ (inv_ne_zero (j_ne hb'))))
  rw [← map_mul, ← map_mul] at hp
  obtain ⟨c,hc⟩ := proportional hb' (j_injective hp)
  refine ⟨c,?_⟩
  rw [hc,map_mul,mul_div_cancel_right₀ _ (j_ne hb')]

end Scalar.Right
