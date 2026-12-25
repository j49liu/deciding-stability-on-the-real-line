import Scalar.ChartClip

/-!
# Checking the Euler identity of a removable quotient

For an analytic chart g the identity h = m g + uᵢ ∂ᵢg determines g
on the missing face from an ordinary formula for h. We test the identity
using only points with positive coordinates, where all divisions in
the raw formulas are legitimate.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face
open Filter Primrec
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b : MExpr} {f g : Fn d n}

def speeds (j : ℕ) : List MExpr := (List.range j).map (fun _ => .nat 0) ++ [.nat 1]

theorem speeds_pr : Primrec speeds :=
  list_append.comp (list_map list_range (Primrec₂.const _)) (const _)

def diff (d n i : ℕ) (a : MExpr) := Tail.along (speeds (d+i)) (clip d n [] a)

set_option maxHeartbeats 850000 in
theorem diff_pr : Primrec (fun p : ℕ × ℕ × ℕ × MExpr =>
    diff p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hh := speeds_pr.comp (nat_add.comp (fst (β := ℕ × ℕ × MExpr)) (fst.comp (snd.comp snd)))
  have hc := clip_pr.comp (g := fun p : ℕ × ℕ × ℕ × MExpr => (p.1,p.2.1,([] : Mask),p.2.2.2)) (fst.pair ((fst.comp snd).pair
    ((const ([] : Mask)).pair (snd.comp (snd.comp snd)))))
  apply Primrec.encode_iff.mp
  exact (Search.alongCode_pr.comp (list_map hh (Tubes.code_pr.comp snd).to₂)
    (Tubes.code_pr.comp hc)).of_eq (fun _ => Search.alongCode_spec _ _)

theorem speeds_defined (j : ℕ) (x : MExpr.Point) :
    ∀ b ∈ speeds j, b.Defined x := by
  intro b hb
  simp [speeds] at hb
  rcases hb with ⟨_,rfl⟩|rfl <;> trivial

theorem speeds_eval (j k : ℕ) (x : MExpr.Point) :
    ((speeds j)[k]?.getD (.nat 0)).eval x = if k = j then 1 else 0 := by
  by_cases h : k < j
  · rw [speeds,List.getElem?_append_left (by simpa using h)]
    simp [h,h.ne,MExpr.eval]
  · rw [speeds,List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map,List.length_range]
    by_cases h' : k = j
    · simp [h',MExpr.eval]
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [h',MExpr.eval]

def line (i : Fin n) (y : Dom d n) (t : ℝ) : MExpr.Point := fun j =>
  chartEnv y.1 y.2 j + t * (((MExpr.nat 1 :: speeds (d+i.val))[j]?).getD (.nat 0)).eval
    (chartEnv y.1 y.2)

@[simp] theorem line_zero (i : Fin n) (y : Dom d n) : line i y 0 = chartEnv y.1 y.2 := by
  ext j; simp [line]

theorem line_pair (i : Fin n) (y : Dom d n) (t : ℝ) :
    readPair d n (line i y t) = y + t • smallAxis i := by
  ext j
  · change line i y t (j.val+1) = _
    have h : j.val ≠ d+i.val := by omega
    simp [line,speeds_eval,h,chartEnv,smallAxis]
  · change line i y t (d+j.val+1) = _
    by_cases h : j = i
    · simp [h,line,speeds_eval,chartEnv,smallAxis]
    · simp [h,line,speeds_eval,chartEnv,smallAxis,show j.val ≠ i.val from fun h' => h (Fin.ext h')]

theorem diff_defined (i : Fin n) {y : Dom d n} (ha : a.Defined (chartEnv y.1 y.2)) :
    (diff d n i a).Defined (chartEnv y.1 y.2) := by
  apply along_defined _ (speeds_defined _ _)
  apply (clip_spec _ _ _ _ _).1.mpr
  simpa using ha

theorem Evaluates.diff (ha : Evaluates c [] a f) (hf : AnalyticAt ℝ f (c,0)) (i : Fin n) :
    Evaluates c [] (Face.diff d n i a) (dSmall i f) := by
  filter_upwards [hf.eventually_analyticAt,eventually_eventually_nhds.mpr ha] with y hy he hp
  have hreg := (he.self_of_nhds hp).1
  refine ⟨diff_defined i hreg,?_⟩
  have hc : (clip d n [] a).Defined (line i y 0) := by
    rw [line_zero]
    apply (clip_spec _ _ _ _ _).1.mpr
    simpa using hreg
  have hD := along_deriv (x := line i y) (v := speeds (d+i)) (t := 0)
    (fun j => by
      rw [line_zero]
      simpa only [one_mul,line] using (((hasDerivAt_id' (0:ℝ)).mul_const
        ((((MExpr.nat 1 :: speeds (d+i.val))[j]?).getD (.nat 0)).eval
          (chartEnv y.1 y.2))).const_add (chartEnv y.1 y.2 j))) hc
  rw [line_zero] at hD
  have ht : Tendsto (fun t : ℝ => y + t • smallAxis i) (𝓝 0) (𝓝 y) := by
    simpa using (show Continuous (fun t : ℝ => y + t • smallAxis i) by fun_prop).tendsto 0
  have hE : HasDerivAt (fun t : ℝ => f (y + t • smallAxis i)) (dSmall i f y) 0 := by
    have h := ((hasDerivAt_id' (0:ℝ)).smul_const (smallAxis i : Dom d n)).const_add y
    simp only [one_smul] at h
    exact hy.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ h (by simp)
  apply hD.unique
  apply hE.congr_of_eventuallyEq
  filter_upwards [ht.eventually he,ht.eventually (positive_near hp)] with t h h'
  have hv := (clip_spec a d n [] (line i y t)).2
  rw [shut_none] at hv
  have := line_pair i y t
  rw [← this] at h h' ⊢
  exact hv.trans (h h').2

def euler (i : Fin n) (m : ℕ) (f : Fn d n) : Fn d n :=
  (fun _ => (m:ℝ)) * f + (fun p => p.2 i) * dSmall i f

theorem analytic_euler (hf : AnalyticAt ℝ f (c,0)) (i : Fin n) (m : ℕ) :
    AnalyticAt ℝ (euler i m f) (c,0) :=
  (analyticAt_const.mul hf).add ((((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))).analyticAt _).mul (analytic_D hf i))

def testExpr (d n i m : ℕ) (a b : MExpr) : MExpr :=
  .sub (.add (.mul (.nat m) a) (.mul (slot d i) (diff d n i a))) b

theorem test_eval (hf : AnalyticAt ℝ f (c,0)) (ha : Evaluates c [] a f)
    (hb : Evaluates c [] b g) (i : Fin n) (m : ℕ) :
    Evaluates c [] (testExpr d n i m a b) (euler i m f - g) := by
  filter_upwards [ha,hb,ha.diff hf i] with p h h' h'' hp
  obtain ⟨hf,hf'⟩ := h hp
  obtain ⟨hg,hg'⟩ := h' hp
  obtain ⟨hd,hd'⟩ := h'' hp
  refine ⟨⟨⟨⟨trivial,hf⟩,trivial,hd⟩,hg⟩,?_⟩
  change (m : ℝ) * _ + (slot d i).eval _ * _ - _ = _
  rw [hf',hg',hd',slot_eval]
  rfl

end Scalar.Tail.Asymptotic.Face
