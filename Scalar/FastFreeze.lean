import Scalar.FastLog

/-!
# Freezing selected angles at rational values

Once the partial derivatives are bounded, a single application of the
mean value theorem bounds the change along the segment to a rational slice.
-/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Filter Set Topology
variable {d m : ℕ} {c : Ang d} {w : Ang m} {h : ℕ} {F : Term d}

/-- Pullback along a continuous change of the angle variables. -/
theorem pull_tame (hf : Tame c h F) {f : Ang m → Ang d}
    (ht : Tendsto f (𝓝 w) (𝓝 c))
    (hs : ∀ i, Tame w 0 (fun p => Real.sin (f p.2 i)))
    (hk : ∀ i, Tame w 0 (fun p => Real.cos (f p.2 i))) :
    Tame w h (fun p => F (p.1,f p.2)) := by
  have he : Tendsto (fun p : Point m => (p.1,f p.2)) (tube w) (tube c) :=
    tendsto_fst.prodMk (ht.comp tendsto_snd)
  have hb {G : Term d} (hg : Bounded c G) : Bounded w (fun p => G (p.1,f p.2)) := by
    obtain ⟨b,hb⟩ := hg; exact ⟨b,he.eventually hb⟩
  induction hf with
  | rat q => exact .rat q
  | power q => exact .power q
  | sinAngle i => exact (hs i).mono (Set.Subset.refl _) (Nat.zero_le _)
  | cosAngle i => exact (hk i).mono (Set.Subset.refl _) (Nat.zero_le _)
  | add _ _ i j => exact i.add j
  | sub _ _ i j => exact i.sub j
  | mul _ _ i j => exact i.mul j
  | div _ _ hn i j => exact i.div j (he.eventually hn)
  | sin _ h i => exact i.sin (hb h)
  | cos _ h i => exact i.cos (hb h)
  | exp _ _ i => exact i.exp trivial
  | congr _ heq i => exact i.congr (he.eventually heq)

def replace (J : Finset (Fin d)) (b x : Ang d) : Ang d :=
  fun i => if i ∈ J then b i else x i

theorem continuous_replace (J : Finset (Fin d)) :
    Continuous (fun p : Ang d × Ang d => replace J p.1 p.2) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ J <;> simp [replace,h] <;> fun_prop

theorem replace_tame (J : Finset (Fin d)) (b : Fin d → ℚ)
    (hf : Tame (replace J (fun i => b i) c) h F) :
    Tame c h (fun p => F (p.1,replace J (fun i => b i) p.2)) := by
  refine pull_tame hf (f := replace J (fun i => b i))
    ((continuous_replace J).comp (continuous_const.prodMk continuous_id) |>.tendsto c) ?_ ?_
  · intro i
    by_cases hi : i ∈ J
    · simp only [replace,hi]
      exact (TameWithin.rat (b i)).sin ⟨_,Eventually.of_forall fun _ => le_rfl⟩
    · simpa [replace,hi] using TameWithin.sinAngle (c := c) (S := Set.univ) (h := 0) i
  · intro i
    by_cases hi : i ∈ J
    · simp only [replace,hi]
      exact (TameWithin.rat (b i)).cos ⟨_,Eventually.of_forall fun _ => le_rfl⟩
    · simpa [replace,hi] using TameWithin.cosAngle (c := c) (S := Set.univ) (h := 0) i

theorem turn_expansion (F : Term d) (p : Point d) (u : Ang d) :
    fderiv ℝ F p (0,u) = ∑ i, u i * along (turn (axis i)) F p := by
  have he : ((0,u) : Point d) = ∑ i, u i • turn (axis i) p := by
    apply Prod.ext
    · simp [turn,Prod.fst_sum]
    · simpa [turn,Prod.snd_sum] using (axes u).symm
  rw [he]
  simp [along,map_sum,map_smul]

theorem segment_bound {J : Finset (Fin d)} {B : Fin d → ℝ}
    {t r : ℝ} {x y : Ang d}
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r)
    (he : ∀ i ∉ J, y i = x i) (hb : ∀ i, 0 ≤ B i)
    (hs : ∀ z ∈ Metric.ball c r, DifferentiableAt ℝ F (t,z) ∧
      ∀ i ∈ J, |along (turn (axis i)) F (t,z)| ≤ B i) :
    |F (t,y) - F (t,x)| ≤ ∑ i, 2*r*B i := by
  let u := y-x
  let l := fun s : ℝ => (t,x+s • u)
  have hl (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : x+s • u ∈ Metric.ball c r := by
    rw [show x+s • u = (1-s) • x + s • y by unfold u; module]
    exact convex_ball c r hx hy (sub_nonneg.mpr h.2) h.1 (by ring)
  have hd (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (F ∘ l) (fderiv ℝ F (l s) (0,u)) s :=
    (hs _ (hl s h)).1.hasFDerivAt.comp_hasDerivAt _ ((hasDerivAt_const s t).prodMk
      (by simpa using ((hasDerivAt_id' s).smul_const u).const_add x))
  have hc : ContinuousOn (F ∘ l) (Icc (0:ℝ) 1) :=
    fun s h => (hd s h).continuousAt.continuousWithinAt
  obtain ⟨s,hs',hv⟩ := exists_hasDerivAt_eq_slope (F ∘ l)
    (fun s => fderiv ℝ F (l s) (0,u)) zero_lt_one hc (fun s h => hd s (Ioo_subset_Icc_self h))
  have hl' : l 1 = (t,y) := by simp [l,u]
  have hl0 : l 0 = (t,x) := by simp [l]
  simp only [Function.comp_apply,hl',hl0,sub_zero,div_one] at hv
  rw [← hv,turn_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu : |u i| ≤ 2*r := by
    have hi : ‖u‖ = dist y x := (dist_eq_norm y x).symm
    rw [← Real.norm_eq_abs]
    apply (norm_le_pi_norm u i).trans
    rw [hi]
    have h1 := Metric.mem_ball.mp hx
    have h2 := Metric.mem_ball.mp hy
    linarith [dist_triangle_right y x c]
  rw [abs_mul]
  by_cases hi : i ∈ J
  · exact mul_le_mul hu ((hs _ (hl s (Ioo_subset_Icc_self hs'))).2 i hi) (abs_nonneg _)
      ((abs_nonneg _).trans hu)
  · simp only [u,Pi.sub_apply,he i hi,sub_self,abs_zero,zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans hu) (hb i)

theorem replace_variation (hf : Tame c h F) (J : Finset (Fin d))
    (hb : ∀ i ∈ J, Bounded c (along (turn (axis i)) F)) :
    ∀ᶠ b in 𝓝 c, Bounded c (F - fun p => F (p.1,replace J b p.2)) := by
  have hB (i : Fin d) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ p in tube c, i ∈ J → |along (turn (axis i)) F p| ≤ B := by
    by_cases hi : i ∈ J
    · obtain ⟨B,hB⟩ := hb i hi
      exact ⟨max B 0,le_max_right _ _,hB.mono fun _ h _ => le_max_of_le_left h⟩
    · exact ⟨0,le_rfl,Eventually.of_forall fun _ h => (hi h).elim⟩
  choose B hB he using hB
  obtain ⟨T,hT,A,hA,h'⟩ := eventually_prod_iff.mp (hf.smooth.and (eventually_all.mpr he))
  obtain ⟨r,hr,hS⟩ := Metric.mem_nhds_iff.mp hA
  have h0 : replace J c c = c := by ext i; simp [replace]
  have ht : Tendsto (fun b => replace J b c) (𝓝 c) (𝓝 c) := by
    simpa only [Function.comp_def,h0,id] using!
      ((continuous_replace J).comp (continuous_id.prodMk (continuous_const (y := c)))).tendsto c
  filter_upwards [ht.eventually (Metric.ball_mem_nhds c hr)] with b hb'
  refine ⟨∑ i, 2*r*B i,?_⟩
  have hm : Tendsto (replace J b) (𝓝 c) (𝓝 (replace J b c)) :=
    ((continuous_replace J).comp (continuous_const.prodMk continuous_id)).tendsto c
  filter_upwards [tendsto_fst.eventually hT,
    tendsto_snd.eventually (Metric.ball_mem_nhds c hr),
    (hm.comp tendsto_snd).eventually (Metric.isOpen_ball.mem_nhds hb')] with p h1 h2 h3
  exact segment_bound (F := F) (J := J) h3 h2 (fun i hi => by simp [replace,hi]) hB
    (fun z hz => ⟨(h' h1 (hS hz)).1.differentiableAt (by simp),(h' h1 (hS hz)).2⟩)

theorem rational_near {P : Ang d → Prop} (he : ∀ᶠ b in 𝓝 c, P b) :
    ∃ b : Fin d → ℚ, P (fun i => b i) := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp he
  choose b hb using fun i => exists_rat_near (c i) hr
  refine ⟨b,h ?_⟩
  rw [dist_comm,dist_eq_norm,pi_norm_lt_iff hr]
  exact fun i => by simpa using hb i

theorem rational_freeze (hf : Tame c h F) (J : Finset (Fin d))
    (hb : ∀ i ∈ J, Bounded c (along (turn (axis i)) F)) :
    ∃ A : Term d, Tame c h A ∧ Bounded c (F-A) ∧
      ∀ p u, (∀ i ∉ J, u i = (0:ℝ)) → A (p.1,p.2 + u) = A p := by
  have h0 : replace J c c = c := by ext i; simp [replace]
  have ht : Tendsto (fun b => replace J b c) (𝓝 c) (𝓝 c) := by
    simpa only [Function.comp_def,h0,id] using!
      ((continuous_replace J).comp (continuous_id.prodMk (continuous_const (y := c)))).tendsto c
  obtain ⟨b,hb,ha⟩ := rational_near ((replace_variation hf J hb).and (ht.eventually hf.near))
  refine ⟨_,replace_tame J b ha,hb,?_⟩
  intro p u hu
  have ee : replace J (fun i => b i) (p.2 + u) = replace J (fun i => b i) p.2 := by
    ext i
    by_cases hm : i ∈ J <;> simp [replace,hm,hu i]
  rw [ee]

end Scalar.Tail.Asymptotic
