import Scalar.RecurrenceDerivative

/-!
# Recurrence with uniform room around each visit

We carry continuous lifts for a single late visit. They need to satisfy
the orbit and velocity equations only inside a fixed ball about the visit.
A continuous extension outside that ball lets the clock argument apply
even when an earlier phase has a singularity elsewhere.
-/

noncomputable section
namespace Scalar.Tail
open Filter Set Real
open scoped Topology

def Robust (s : System) (W : RBox) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ T : ℝ, ∃ a > T, ∃ w : ℝ → Vec (dim s), Continuous w ∧
    ∀ t ≥ a, dist (w t) (w a) ≤ r →
      Orbit s t (List.ofFn (w t)) ∧ inBox (List.ofFn (w t)) W ∧
      HasDerivAt w (motion s t (w t)) t

def period {n : ℕ} (m : Fin n → ℤ) : Vec n := fun i => 2*π*(m i : ℝ)

def AngularCover {n : ℕ} (Z : RBox) (p : Vec n) (H ε r : ℝ) : Prop :=
  ∀ x : Vec n, ∃ τ ∈ Ioc (0:ℝ) H, ∃ m : Fin n → ℤ,
    ∀ y, dist y (x + τ • p - period m) ≤ ε*H + r → inBox (List.ofFn y) Z

def Fits (W U : RBox) := ∀ w, inBox w W → inBox w U

def Estimates (s : System) (g : List MExpr) (i sign : ℕ)
    (W : RBox) (p : Vec g.length) (ε : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ᶠ t in atTop, ∀ w : Vec (dim s), inBox (List.ofFn w) W →
    let y := List.ofFn w
    let μ := (clock (lastVelocity s g) i sign).eval (point t y)
    regularOn g t y ∧ 1/t ≤ μ ∧ ‖motion s t w‖ ≤ c * μ ∧
      ‖rates s g t y - μ • p‖ ≤ ε * μ

variable {s : System} {g : List MExpr} {W U Z : RBox}

theorem Robust.visits (h : Robust s W) : Visits s W := by
  obtain ⟨r,hr,h⟩ := h
  intro T
  obtain ⟨a,ha,w,_,he⟩ := h T
  obtain ⟨h₁,h₂,_⟩ := he a le_rfl (by simpa using hr.le)
  exact ⟨a,ha.le,_,h₁,h₂⟩

theorem robust_nil : Robust [] [] := by
  refine ⟨1,one_pos,fun T => ⟨T+1,by linarith,fun _ => 0,continuous_const,?_⟩⟩
  intro t _ _
  have hem : List.ofFn (0 : Vec (dim [])) = [] := List.eq_nil_of_length_eq_zero List.length_ofFn
  refine ⟨hem,by rw [hem]; exact .nil,hasDerivAt_pi.mpr ?_⟩
  exact fun i => Fin.elim0 i

theorem inBox_append {x z : List ℝ} (hx : inBox x W) (hz : inBox z Z) :
    inBox (x++z) (W++Z) := by
  induction hx with
  | nil => exact hz
  | cons h _ ih => exact .cons h ih

theorem orbit_append {w : List ℝ} {t : ℝ} {z : Vec g.length}
    (hw : Orbit s t w) (hg : regularOn g t w)
    {m : Fin g.length → ℤ} (hz : z = vals g t w - period m) :
    Orbit (g :: s) t (w ++ List.ofFn z) := by
  refine ⟨_,_,rfl,hw,List.forall₂_iff_get.mpr ⟨by simp,?_⟩⟩
  intro i hi hi'
  refine ⟨hg _ (List.get_mem _ _),m ⟨i,hi⟩,?_⟩
  simp [hz,vals,period]

private theorem clock_deriv {z : ℝ → Vec g.length} {w : List ℝ} {t : ℝ}
    (hz : HasDerivAt z (rates s g t w) t) {i sign : ℕ} (hi : i < g.length) :
    HasDerivAt (fun u => if sign = 0 then z u ⟨i,hi⟩ else -z u ⟨i,hi⟩)
      ((clock (lastVelocity s g) i sign).eval (point t w)) t := by
  have he := hasDerivAt_pi.mp hz ⟨i,hi⟩
  by_cases hh : sign = 0
  · simpa [clock,lastVelocity,hh,List.getElem?_eq_getElem hi,rates] using he
  · simpa [clock,lastVelocity,hh,List.getElem?_eq_getElem hi,rates,MExpr.eval] using! he.neg

private theorem extend_lift {n : ℕ} {D : Set ℝ} (hd : IsClosed D) {z : ℝ → Vec n}
    (h : ∀ t ∈ D, ContinuousAt z t) :
    ∃ z' : ℝ → Vec n, Continuous z' ∧ ∀ t ∈ interior D, z' =ᶠ[𝓝 t] z := by
  have hc : ContinuousOn z D := fun t ht => (h t ht).continuousWithinAt
  let f : C(D,Vec n) := ⟨D.domRestrict z,continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq hd f
  refine ⟨g,g.continuous,fun t ht => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp ht] with u hu
  exact DFunLike.congr_fun hg (⟨u,hu⟩ : D)


set_option maxHeartbeats 600000 in
theorem Robust.step {i sign : ℕ} {p : Vec g.length} {H ε ρ : ℝ}
    (hw : Robust s W) (hsub : Fits W U)
    (hi : i < g.length) (hH : 0 < H) (he : 0 < ε) (hρ : 0 < ρ)
    (hc : AngularCover Z p H ε ρ) (hb : Estimates s g i sign W p ε) :
    Robust (g :: s) (U++Z) := by
  obtain ⟨r,hr,hv⟩ := hw
  let c := (r/4) / H
  have hcp : 0 < c := by unfold c; positivity
  have hcr : c * H < r/2 := by unfold c; rw [div_mul_cancel₀ _ hH.ne']; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hb c hcp)
  refine ⟨min (r/4) ρ,by positivity,fun T => ?_⟩
  obtain ⟨a,ha,w,hcw,hw⟩ := hv (max T (max M 0))
  obtain ⟨hta,ht⟩ := max_lt_iff.mp ha
  obtain ⟨hma,hpa⟩ := max_lt_iff.mp ht
  let y (t : ℝ) := List.ofFn (w t)
  let z (t : ℝ) := vals g t (y t)
  let u (t : ℝ) := if sign = 0 then z t ⟨i,hi⟩ else -z t ⟨i,hi⟩
  let μ (t : ℝ) := (clock (lastVelocity s g) i sign).eval (point t (y t))
  let w' (t : ℝ) := motion s t (w t)
  let z' (t : ℝ) := rates s g t (y t)
  have hh (t : ℝ) (hat : a ≤ t) (h : dist (w t) (w a) ≤ r) :
      HasDerivAt u (μ t) t ∧ HasDerivAt w (w' t) t ∧ HasDerivAt z (z' t) t ∧
      1/t ≤ μ t ∧ ‖w' t‖ ≤ c * μ t ∧ ‖z' t - μ t • p‖ ≤ ε * μ t ∧ regularOn g t (y t) := by
    obtain ⟨_,hbox,hder⟩ := hw t hat h
    obtain ⟨hd,hμ,hv,he⟩ := hM t (hma.le.trans hat) (w t) hbox
    have hz := path_deriv hder g hd
    exact ⟨clock_deriv hz hi,hder,hz,hμ,hv,he,hd⟩
  obtain ⟨τ,hτ,m,hm⟩ := hc (z a)
  have hd : IsClosed {t | ‖w t - w a‖ ≤ r/2} :=
    isClosed_le (hcw.sub continuous_const).norm continuous_const
  have h₀ (t : ℝ) (hat : a ≤ t) (h : ‖w t - w a‖ ≤ r/2) :=
    hh t hat (by rw [dist_eq_norm]; linarith)
  obtain ⟨b,hab,hu,hseg⟩ := reach_clock (w := w) (w' := w') (u := u) (μ := μ)
    hpa hτ.1.le hcp.le ((mul_le_mul_of_nonneg_left hτ.2 hcp.le).trans_lt hcr) hd
    (fun t h ht => (h₀ t h ht).1) (fun t h ht => (h₀ t h ht).2.1)
    (fun t h ht => (h₀ t h ht).2.2.2.1) (fun t h ht => (h₀ t h ht).2.2.2.2.1)
  have hab' : a < b := hab.lt_of_ne fun he => hτ.1.ne (by rw [← hu,he,sub_self])
  have hx : ∀ t ∈ Icc a b, HasDerivAt (fun s => z s - (u s - u a) • p)
      (z' t - μ t • p) t := fun t ht =>
    (h₀ t ht.1 (hseg t ht)).2.2.1.sub
      (((h₀ t ht.1 (hseg t ht)).1.sub_const _).smul_const p)
  have htrack := track (a := a) (b := b) (u := u) (μ := μ) (c := ε) hab
    (fun t ht => (h₀ t ht.1 (hseg t ht)).1) hx
    (fun t ht => (h₀ t ht.1 (hseg t ht)).2.2.2.2.2.1)
  rw [hu,sub_self,zero_smul,sub_zero] at htrack
  have hdist : dist (z b - period m) (z a + τ • p - period m) ≤ ε * H := by
    rw [dist_eq_norm]
    convert htrack.trans (mul_le_mul_of_nonneg_left hτ.2 he.le) using 2
    abel
  let D := Ici a ∩ {t | dist (w t) (w a) ≤ r}
  have hD : IsClosed D :=
    isClosed_Ici.inter (isClosed_le (hcw.dist continuous_const) continuous_const)
  obtain ⟨z₁,hz₁,he₁⟩ := extend_lift (z := fun t => z t - period m) hD
    (fun t ht => ((hh t ht.1 ht.2).2.2.1.sub_const _).continuousAt)
  have hba : dist (w b) (w a) ≤ r/2 := by
    rw [dist_eq_norm]
    exact hseg _ (right_mem_Icc.mpr hab)
  have hwithin (t : ℝ) (hbt : b ≤ t) (h : dist (w t) (w b) ≤ r/4) :
      t ∈ interior D := by
    have htr : dist (w t) (w a) < r := by linarith [dist_triangle (w t) (w b) (w a)]
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (Ici_mem_nhds (hab'.trans_le hbt))
      ((hcw.dist continuous_const).continuousAt.eventually
        (gt_mem_nhds htr) |>.mono fun _ ht => ht.le))
  have hze : z₁ b = z b - period m :=
    (he₁ b (hwithin b le_rfl (by rw [dist_self]; positivity))).self_of_nhds
  refine ⟨b,hta.trans_le hab,fun t => Fin.append (w t) (z₁ t),append_continuous hcw hz₁,?_⟩
  intro t hbt hdist'
  obtain ⟨hw',hz'⟩ := append_dist (w t) (w b) (z₁ t) (z₁ b)
  have hi := hwithin t hbt (hw'.trans (hdist'.trans (min_le_left _ _)))
  have hmt : t ∈ D := interior_subset hi
  obtain ⟨ho,hb,hwd⟩ := hw t hmt.1 hmt.2
  have hh' := hh t hmt.1 hmt.2
  have hz₀ := he₁ t hi
  have hbox := hm (z₁ t) (by
    rw [← hze] at hdist
    linarith [hz'.trans (hdist'.trans (min_le_right _ _)),
      dist_triangle (z₁ t) (z₁ b) (z a + τ • p - period m)])
  simp only [dim,append_ofFn]
  exact ⟨orbit_append ho hh'.2.2.2.2.2.2 hz₀.self_of_nhds,inBox_append (hsub _ hb) hbox,
    append_deriv hwd ((hh'.2.2.1.sub_const (period m)).congr_of_eventuallyEq hz₀)⟩

end Scalar.Tail
