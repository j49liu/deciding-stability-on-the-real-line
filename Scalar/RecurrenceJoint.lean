import Scalar.RecurrenceGuards
import Scalar.AnalyticRational

/-! # From normalized velocities to elementary tube tests -/

namespace Scalar.Tail
open Filter Numeric
open scoped Topology

variable {s : System} {w z : List ℝ}

theorem Admissible.length (h : Admissible s w) : w.length = dim s := by
  induction s generalizing w with
  | nil => rw [Admissible] at h; simp [h,dim]
  | cons g s ih =>
    obtain ⟨w,z,rfl,hz,ha,_⟩ := h
    simp [dim,hz,ih ha]

theorem AtPoint.append {P : ℝ → List ℝ → Prop} (h : AtPoint w P) (z : List ℝ) :
    AtPoint (w++z) (fun t y => P t (y.take w.length)) := by
  let f : Vec (w++z).length → Vec w.length :=
    fun y i => y ⟨i.val,by simp; omega⟩
  have hf : Continuous f := continuous_pi fun i => continuous_apply _
  have he : f (w++z).get = w.get := by
    funext i
    simp [f,List.getElem_append_left]
  have ht : Tendsto f (𝓝 (w++z).get) (𝓝 w.get) := he ▸ hf.tendsto _
  have hp : Tendsto (fun p : ℝ × Vec (w++z).length => (p.1,f p.2))
      (approach (w++z)) (approach w) := tendsto_fst.prodMk (ht.comp tendsto_snd)
  filter_upwards [hp.eventually h] with p hh
  have hh' : (List.ofFn p.2).take w.length = List.ofFn (f p.2) := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [f]
  rw [hh']
  exact hh

theorem truncate_defined {n : ℕ} (hw : w.length = n) (a : MExpr) (t : ℝ) (z : List ℝ) :
    (truncate n a).Defined (point t (w++z)) ↔ a.Defined (point t w) := by
  induction a with
  | nat => rfl
  | var i => simp only [truncate]; split <;> rfl
  | _ => simp only [truncate,MExpr.Defined,truncate_eval hw, *]

theorem truncation_defined (s : System) (w z : List ℝ) (t : ℝ) (hw : w.length = dim s)
    (a : MExpr) (ha : a ∈ velocity s) :
    a.Defined (point t (w++z)) ↔ a.Defined (point t w) := by
  induction s generalizing w z with
  | nil => simp [velocity] at ha
  | cons g s ih =>
    rw [dim] at hw
    let u := w.take (dim s)
    let v := w.drop (dim s)
    have hu : u.length = dim s := by simp [u, hw]
    have he : w = u ++ v := (List.take_append_drop _ _).symm
    rw [he,List.append_assoc]
    rw [velocity] at ha
    rcases List.mem_append.mp ha with h|h
    · exact (ih u _ hu h).trans (ih u v hu h).symm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    rw [truncate_defined hu,truncate_defined hu]

theorem Admissible.domain (h : Admissible s w) : AtPoint w (regularOn (velocity s)) := by
  induction s generalizing w with
  | nil => exact Eventually.of_forall fun _ a ha => by simp [velocity] at ha
  | cons g s ih =>
    obtain ⟨w,z,rfl,_,hw,_,_,_,hb⟩ := h
    filter_upwards [(ih hw).append z,hb.domain.append z] with p hv hg
    let y := List.ofFn p.2
    let u := y.take w.length
    let v := y.drop w.length
    have hu : u.length = dim s := by simp [u,y,← hw.length]
    have he : y = u ++ v := (List.take_append_drop _ _).symm
    intro a ha
    change a.Defined (point p.1 y)
    rw [he]
    rw [velocity] at ha
    rcases List.mem_append.mp ha with hh|hh
    · exact (truncation_defined s u v _ hu a hh).mpr (hv _ hh)
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hh
    exact (truncate_defined hu _ _ _).mpr (along_defined (hg _ hb) hv)

def rational (q : QCode) : MExpr :=
  .div (.sub (.nat q.1) (.nat q.2.1)) (.nat (q.2.2 + 1))

@[simp] theorem rational_eval (q : QCode) (x : MExpr.Point) :
    (rational q).eval x = val q := by simp [rational,MExpr.eval,val]

theorem rational_defined (q : QCode) (x : MExpr.Point) : (rational q).Defined x := by
  simp [rational,MExpr.Defined,MExpr.eval]
  positivity

def posList (V : List MExpr) (μ : MExpr) (p : List QCode) (ε : QCode) : List MExpr :=
  .sub μ (.div (.nat 1) (.var 0)) ::
    (List.range V.length).map fun j =>
      let a := V.getD j (.nat 0)
      let x := MExpr.sub (.div a μ) (rational (p.getD j (natQ 0)))
      .sub (.mul (rational ε) (rational ε)) (.mul x x)

def smallList (v : List MExpr) (μ : MExpr) := v.map fun a => MExpr.div a μ

noncomputable def center (n : ℕ) (p : List QCode) : Vec n :=
  fun j => val (p.getD j.val (natQ 0))

variable {g : List MExpr} {i sign : ℕ} {v : Vec g.length} {ε : QCode} {p : List QCode}

def guard (s : System) (g : List MExpr) (i sign : ℕ) (p : List QCode) (ε : QCode)
    (U W : RBox) : GuardCode :=
  let V := lastVelocity s g
  let μ := clock V i sign
  guardCode g (posList V μ p ε) (smallList (velocity s) μ) U W

theorem lastVelocity_length (s : System) (g : List MExpr) :
    (lastVelocity s g).length = g.length := List.length_map _

theorem rate_get (s : System) (g : List MExpr) (t : ℝ) (w : List ℝ) (j : Fin g.length) :
    ((lastVelocity s g).getD j.val (.nat 0)).eval (point t w) = rates s g t w j := by
  simp [lastVelocity,rates,List.getD_eq_getElem?_getD]

theorem pos_head (μ : MExpr) (t : ℝ) (w : List ℝ) :
    (MExpr.sub μ (.div (.nat 1) (.var 0))).eval (point t w) = μ.eval (point t w) - 1/t := by
  simp [MExpr.eval,point]

private theorem member {α : Type} {xs : List α} {i : ℕ} (d : α) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private theorem clock_defined {V : List MExpr} {t : ℝ} (hv : regularOn V t w)
    (hi : i < V.length) (sign : ℕ) : (clock V i sign).Defined (point t w) := by
  have h := hv _ (member (.nat 0) hi)
  rw [List.getD_eq_getElem?_getD] at h
  unfold clock
  split
  · exact h
  · exact ⟨trivial,h⟩

theorem Block.joint (h : Block s g w i sign v) (ha : Admissible s w)
    (he : 0 < val ε) (hp : dist v (center g.length p) < val ε / 2) :
    let V := lastVelocity s g
    let μ := clock V i sign
    Joint g (posList V μ p ε) (smallList (velocity s) μ) w := by
  intro V μ c hc
  have ht : ∀ᶠ x in approach w, 0 < x.1 := tendsto_fst.eventually (eventually_gt_atTop 0)
  filter_upwards [ht,ha.domain,h.domain,h.lower,h.direction (val ε/2) (by positivity),
    h.drift c hc] with x hx hv hg hlo hdir hdr
  let y := List.ofFn x.2
  let u := point x.1 y
  have hV : regularOn V x.1 y := by
    intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact along_defined (hg b hb) hv
  have hμ : μ.Defined u := clock_defined hV (by rw [lastVelocity_length]; exact h.index) sign
  have hm : 0 < μ.eval u := lt_trans (by positivity : 0 < 1/x.1) hlo
  refine ⟨hg,?_,?_⟩
  · intro a h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨⟨hμ,trivial,trivial,hx.ne'⟩,by rw [pos_head]; exact sub_pos.mpr hlo⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    let k : Fin g.length := ⟨j,by rw [lastVelocity_length] at hj'; exact hj'⟩
    have hvj := hV _ (member (.nat 0) hj')
    have hd : (MExpr.sub (.div (V.getD j (.nat 0)) μ)
        (rational (p.getD j (natQ 0)))).Defined u :=
      ⟨⟨hvj,hμ,hm.ne'⟩,rational_defined _ _⟩
    refine ⟨⟨⟨rational_defined _ _,rational_defined _ _⟩,hd,hd⟩,?_⟩
    have hpk : |v k - center g.length p k| < val ε / 2 := by
      rw [dist_eq_norm] at hp
      exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (v - center g.length p) k).trans_lt hp
    have hl : |((V.getD j (.nat 0)).eval u / μ.eval u - val (p.getD j (natQ 0)))| < val ε := by
      rw [show (V.getD j (.nat 0)).eval u = rates s g x.1 y k from rate_get s g x.1 y k]
      exact (abs_sub_le _ (v k) _).trans_lt ((add_lt_add (hdir k) hpk).trans_eq (add_halves _))
    simp only [MExpr.eval,rational_eval]
    exact sub_pos.mpr (by simpa only [← sq,sq_abs] using pow_lt_pow_left₀ hl (abs_nonneg _) (by decide : (2:ℕ) ≠ 0))
  · intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact ⟨⟨hv _ hb,hμ,hm.ne'⟩,hdr _ hb⟩

theorem uniform_estimates {W : RBox} (he : 0 < val ε)
    (h : let V := lastVelocity s g
         let μ := clock V i sign
         Uniform g (posList V μ p ε) (smallList (velocity s) μ) W) :
    Estimates s g i sign W (center g.length p) (val ε) := by
  intro c hc
  filter_upwards [eventually_gt_atTop 0,h c hc] with t ht hh
  intro w hw
  let y := List.ofFn w
  let V := lastVelocity s g
  let μ := clock V i sign
  let m := μ.eval (point t y)
  obtain ⟨hg,hp,hd⟩ := hh y hw
  have hlo : 1/t < m := by
    have hh := (hp _ List.mem_cons_self).2
    rw [pos_head] at hh
    exact sub_pos.mp hh
  have hm : 0 < m := lt_trans (by positivity : 0 < 1/t) hlo
  refine ⟨hg,hlo.le,(pi_norm_le_iff_of_nonneg (mul_pos hc hm).le).mpr ?_,
    (pi_norm_le_iff_of_nonneg (mul_pos he hm).le).mpr ?_⟩
  · intro j
    have hmem := member (xs := velocity s) (i := j.val) (.nat 0)
      (by rw [velocity_length]; exact j.isLt)
    have hh := (hd _ (List.mem_map_of_mem (f := fun a => MExpr.div a μ) hmem)).2
    rw [List.getD_eq_getElem?_getD,MExpr.eval,abs_div,abs_of_pos hm] at hh
    rw [Real.norm_eq_abs]
    exact ((div_lt_iff₀ hm).mp hh).le
  · intro j
    have hj : j.val ∈ List.range V.length :=
      List.mem_range.mpr (by rw [lastVelocity_length]; exact j.isLt)
    have hh := (hp _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hj))).2
    simp only [MExpr.eval,rational_eval,rate_get s g t y j] at hh
    let d := rates s g t y j / m - center g.length p j
    have hl : |d| < val ε := by
      apply lt_of_pow_lt_pow_left₀ 2 he.le
      rw [sq_abs,sq,sq]
      exact sub_pos.mp hh
    have h₀ := mul_lt_mul_of_pos_right hl hm
    rw [← abs_of_pos hm,← abs_mul] at h₀
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs]
    unfold d at h₀
    rw [sub_mul,div_mul_cancel₀ _ hm.ne',mul_comm _ m,abs_of_pos hm] at h₀
    exact h₀.le

end Scalar.Tail
