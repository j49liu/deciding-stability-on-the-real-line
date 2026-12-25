import Scalar.ChartShift

/-!
# Expanding an analytic function in the small variables

In each slot of a multilinear Taylor coefficient, choose either a parameter
increment or one of the coordinate vectors. Summing by the number of
occurrences of each coordinate gives coefficient functions of the
parameter. The number of choices grows exponentially, so shrinking the
radius by a fixed factor gives a summable majorant for the rearranged
series. This works for arbitrary normed parameter spaces.
-/

noncomputable section
namespace Scalar.Tail.Chart

open Filter
open scoped Topology NNReal

variable {ι Θ : Type} [Fintype ι] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

namespace Expansion
variable [DecidableEq ι]

abbrev Word (ι : Type) := Σ n : ℕ, Fin n → Option ι
abbrev F (ι Θ : Type) [Fintype ι] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] :=
  FormalMultilinearSeries ℝ (Θ × Variables ι) ℝ

def degree (w : Word ι) : Index ι := fun i => (Finset.univ.filter (fun j => w.2 j = some i)).card

def direction (x : Θ) : Option ι → Θ × Variables ι
  | none => (x,0)
  | some i => (0, Pi.single i 1)

def coord (u : Variables ι) : Option ι → ℝ
  | none => 1
  | some i => u i

theorem decompose (x : Θ) (u : Variables ι) :
    (∑ j : Option ι, coord u j • direction x j) = (x,u) := by
  rw [Fintype.sum_option]
  have he (i : ι) : coord u (some i) • direction x (some i) = (0,Pi.single i (u i)) := by
    simp [coord,direction,← Pi.single_smul]
  simp_rw [he]
  ext i
  · simp [coord,direction,Prod.fst_sum]
  · simp [coord,direction,Prod.snd_sum,Finset.univ_sum_single]

theorem coord_prod (u : Variables ι) (w : Word ι) :
    (∏ j, coord u (w.2 j)) = mon u (degree w) := by
  rw [← Finset.prod_fiberwise Finset.univ w.2]
  have he (i : Option ι) :
      (∏ j ∈ Finset.univ.filter (fun j => w.2 j = i), coord u (w.2 j)) =
        coord u i ^ (Finset.univ.filter (fun j => w.2 j = i)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj => congrArg (coord u) (Finset.mem_filter.mp hj).2
  simp_rw [he]
  simp [Fintype.prod_option,coord,mon,degree]

def term (p : F ι Θ) (x : Θ) (w : Word ι) : ℝ :=
  p w.1 (fun j => direction x (w.2 j))

theorem expand_order (p : F ι Θ) (x : Θ) (u : Variables ι) (n : ℕ) :
    p n (fun _ => (x,u)) =
      ∑ a : Fin n → Option ι, term p x ⟨n,a⟩ * mon u (degree ⟨n,a⟩) := by
  have hs := (p n).toMultilinearMap.map_sum
    (α := fun _ => Option ι) (fun _ j => coord u j • direction x j)
  simp only [decompose] at hs
  refine hs.trans (Finset.sum_congr rfl ?_)
  intro a _
  rw [← coord_prod,mul_comm]
  exact (p n).toMultilinearMap.map_smul_univ _ _

def majorant (p : F ι Θ) (r : ℝ) (w : Word ι) := ‖p w.1‖ * r ^ w.1

omit [DecidableEq ι] in
theorem exists_majorant (p : F ι Θ) (hp : 0 < p.radius) :
    ∃ r : ℝ, 0 < r ∧ Summable (majorant p r) := by
  obtain ⟨s,hs,hsp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let m : ℝ := Fintype.card (Option ι)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨(s:ℝ)/m,div_pos hs' hm,?_⟩
  rw [summable_sigma_of_nonneg (fun w => by unfold majorant; positivity)]
  refine ⟨fun _ => Summable.of_finite,(p.summable_norm_mul_pow hsp).congr ?_⟩
  intro n
  rw [tsum_fintype]
  change _ = ∑ _a : Fin n → Option ι, ‖p n‖ * ((s:ℝ)/m)^n
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow]
  change ‖p n‖ * _ = m^n * _
  rw [div_pow]
  field_simp

theorem term_bound (p : F ι Θ) (r : ℝ) (hr : 0 < r) (x : Θ)
    (hx : ‖x‖ ≤ r) (w : Word ι) :
    |term p x w| * mon (fun _ => r) (degree w) ≤ majorant p r w := by
  have h (i : Option ι) : ‖direction x i‖ * coord (fun _ => r) i ≤ r := by
    cases i
    · simpa [direction,coord] using hx
    · simp [direction,coord,Pi.norm_single]
  rw [← coord_prod,← Real.norm_eq_abs]
  have hc : ∀ i : Option ι, 0 ≤ coord (fun _ => r) i := by
    intro i
    cases i <;> simp [coord,hr.le]
  apply (mul_le_mul_of_nonneg_right ((p w.1).le_opNorm _)
    (Finset.prod_nonneg fun _ _ => hc _)).trans
  rw [mul_assoc,← Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using Finset.prod_le_prod₀
    (fun j (_ : j ∈ Finset.univ) => mul_nonneg (norm_nonneg (direction x (w.2 j))) (hc (w.2 j)))
    (fun j _ => h (w.2 j))

theorem term_continuous (p : F ι Θ) (θ₀ : Θ) (w : Word ι) :
    Continuous (fun θ => term p (θ-θ₀) w) := by
  apply (p w.1).cont.comp
  apply continuous_pi
  intro i
  cases h : w.2 i <;> simp only [direction] <;> fun_prop

def expansion (p : F ι Θ) (θ₀ : Θ) : Series ι Θ :=
  fun n θ => ∑' w : ↥(degree (ι := ι) ⁻¹' {n}), term p (θ-θ₀) w

theorem normal (p : F ι Θ) (θ₀ : Θ) (r : ℝ) (hr : 0 < r)
    (hs : Summable (majorant p r)) {θ₁ : Θ} (h₁ : ‖θ₁-θ₀‖ < r) :
    NormalAt (expansion p θ₀) θ₁ := by
  have hnear : ∀ᶠ θ in 𝓝 θ₁, ‖θ-θ₀‖ ≤ r :=
    ((continuous_id.sub continuous_const).norm.tendsto _).eventually
      (ge_mem_nhds h₁)
  have hs' (n : Index ι) : Summable (fun w : ↥(degree (ι := ι) ⁻¹' {n}) => majorant p r w) :=
    hs.subtype _
  have hb (n : Index ι) (θ : Θ) (hθ : ‖θ-θ₀‖ ≤ r) (w : ↥(degree (ι := ι) ⁻¹' {n})) :
      ‖term p (θ-θ₀) w‖ * mon (fun _ => r) n ≤ majorant p r w := by
    have hw : degree (w : Word ι) = n := w.property
    simpa only [Real.norm_eq_abs,hw] using term_bound p r hr _ hθ w
  constructor
  · intro n
    apply tendsto_tsum_of_dominated_convergence
      ((hs' n).div_const (mon (fun _ => r) n))
      (fun w => (term_continuous p θ₀ w).tendsto θ₁)
    filter_upwards [hnear] with θ hθ
    exact fun w => (le_div_iff₀ (mon_pos (fun _ => hr) n)).mpr (hb n θ hθ w)
  · refine ⟨r,hr,_,(hs.hasSum.tsum_fiberwise degree).summable,?_⟩
    filter_upwards [hnear] with θ hθ
    intro n
    have he (x : ℝ) : |x| * mon (fun _ => r) n = ‖x * mon (fun _ => r) n‖ := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (mon_pos (fun _ => hr) n)]
    rw [he]
    unfold expansion
    rw [← tsum_mul_right]
    have bound (w : ↥(degree (ι := ι) ⁻¹' {n})) :
        ‖term p (θ-θ₀) w * mon (fun _ => r) n‖ ≤ majorant p r w := by
      rw [norm_mul,Real.norm_eq_abs (mon _ _),abs_of_pos (mon_pos (fun _ => hr) n)]
      exact hb n θ hθ w
    have ht := (hs' n).of_nonneg_of_le (fun _ => norm_nonneg _) bound
    exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum bound (hs' n))

theorem eq_value (p : F ι Θ) (θ₀ : Θ) (r : ℝ) (hr : 0 < r)
    (hs : Summable (majorant p r)) {θ : Θ} (hθ : ‖θ-θ₀‖ ≤ r)
    {u : Variables ι} (hu : ∀ i, |u i| ≤ r) :
    value (expansion p θ₀) (θ,u) = p.sum (θ-θ₀,u) := by
  let f (w : Word ι) := term p (θ-θ₀) w * mon u (degree w)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro w
    rw [Real.norm_eq_abs]
    unfold f
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mon_bound hu _) (abs_nonneg _)).trans
      (term_bound _ _ hr _ hθ w)
  calc
    _ = ∑' n, ∑' w : ↥(degree (ι := ι) ⁻¹' {n}), f w := by
      apply tsum_congr
      intro n
      unfold expansion
      rw [← tsum_mul_right]
      apply tsum_congr
      intro w
      have hw : degree (w : Word ι) = n := w.property
      simp only [f,hw]
    _ = ∑' w, f w := (hf.hasSum.tsum_fiberwise degree).tsum_eq
    _ = p.sum (θ-θ₀,u) := by
      rw [hf.tsum_sigma]
      apply tsum_congr
      intro n
      rw [tsum_fintype]
      exact (expand_order p (θ-θ₀) u n).symm

end Expansion

open Expansion in
/-- Every analytic germ has a normally convergent chart expansion in
the selected small variables, on some common neighborhood. -/
theorem regular_expansion_near {f : Θ × Variables ι → ℝ} {θ₀ : Θ}
    (h : AnalyticAt ℝ f (θ₀,0)) :
    ∃ a : Series ι Θ, ∀ᶠ θ in 𝓝 θ₀, Regular a θ ∧ f =ᶠ[𝓝 (θ,0)] value a := by
  classical
  obtain ⟨p,hp⟩ := h
  obtain ⟨r,hr,hs⟩ := exists_majorant p hp.radius_pos
  have he : f =ᶠ[𝓝 (θ₀,0)] value (expansion p θ₀) := by
    have ht : Tendsto (fun x : Θ × Variables ι => x - (θ₀,0)) (𝓝 (θ₀,0)) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 ((θ₀,0) : Θ × Variables ι))).sub_const (θ₀,0)
    have hu : ∀ᶠ x : Θ × Variables ι in 𝓝 (θ₀,0), ∀ i, |x.2 i| ≤ r := by
      rw [eventually_all]
      intro i
      have hc : Continuous (fun x : Θ × Variables ι => |x.2 i|) := by fun_prop
      exact hc.continuousAt.eventually (ge_mem_nhds (by simpa using hr))
    have hθ : ∀ᶠ x : Θ × Variables ι in 𝓝 (θ₀,0), ‖x.1 - θ₀‖ ≤ r := by
      have hc : Continuous (fun x : Θ × Variables ι => ‖x.1-θ₀‖) := by fun_prop
      exact hc.continuousAt.eventually (ge_mem_nhds (by simpa using hr))
    filter_upwards [ht.eventually hp.eventually_hasSum,hu,hθ] with x hx hv hy
    have heq : f x = p.sum (x.1-θ₀,x.2) := by
      have hx' : p.sum (x-(θ₀,0)) = f ((θ₀,0) + (x - (θ₀,0))) := hx.tsum_eq
      rw [add_sub_cancel, show x-(θ₀,0) = (x.1-θ₀,x.2) by ext <;> simp] at hx'
      exact hx'.symm
    exact heq.trans (eq_value p θ₀ r hr hs hy hv).symm
  have ht : Tendsto (fun θ => (θ,(0 : Variables ι))) (𝓝 θ₀) (𝓝 (θ₀,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hθ : ∀ᶠ θ in 𝓝 θ₀, ‖θ-θ₀‖ < r :=
    ((continuous_id.sub continuous_const).norm.tendsto _).eventually
      (gt_mem_nhds (by simpa using hr))
  refine ⟨expansion p θ₀,?_⟩
  filter_upwards [hθ,ht.eventually hp.analyticAt.eventually_analyticAt,
    ht.eventually (eventually_eventually_nhds.mpr he)] with θ hθ' h' he'
  exact ⟨⟨normal p θ₀ r hr hs hθ', h'.congr he'⟩,he'⟩

theorem regular_expansion {f : Θ × Variables ι → ℝ} {θ₀ : Θ}
    (h : AnalyticAt ℝ f (θ₀,0)) :
    ∃ a : Series ι Θ, Regular a θ₀ ∧ f =ᶠ[𝓝 (θ₀,0)] value a := by
  obtain ⟨a,ha⟩ := regular_expansion_near h
  exact ⟨a,ha.self_of_nhds⟩

end Scalar.Tail.Chart
