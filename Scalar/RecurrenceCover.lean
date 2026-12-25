import Scalar.RecurrenceGrid

/-! # Kronecker recurrence supplies a passing grid certificate -/

noncomputable section
namespace Scalar.Tail
open Filter Real Numeric Set
open scoped Topology

def rationalCode (a : ℚ) : QCode := (a.num.toNat,(-a.num).toNat,a.den-1)

@[simp] theorem val_rationalCode (a : ℚ) : val (rationalCode a) = (a:ℝ) := by
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg a.num)
  push_cast at he
  rw [Rat.cast_def]
  simp only [val,rationalCode,he,Nat.cast_pred a.den_pos,sub_add_cancel]

theorem between {x y : ℝ} (h : x < y) : ∃ q : QCode, x < val q ∧ val q < y := by
  obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h
  exact ⟨rationalCode q,by rw [val_rationalCode]; exact h₁,by rw [val_rationalCode]; exact h₂⟩

variable {n : ℕ} {v z : Vec n} {Z : RBox}

private theorem normalized (h : Nonresonant v) : Nonresonant (fun i => v i / (2*π)) := by
  intro m hm
  simp only [← mul_div_assoc,← Finset.sum_div]
  exact div_ne_zero (h m hm) (by positivity)

private def reduce (x : Vec n) : UnitAddTorus (Fin n) := fun i => ↑(x i / (2*π))

private theorem reduce_close {x : Vec n} {τ δ : ℝ} (j : Fin n)
    (h : dist (reduce x + line (fun i => v i / (2*π)) τ) (reduce z) < δ/(2*π)) :
    ∃ m : ℤ, |x j + τ * v j - 2*π*m - z j| < δ := by
  rw [dist_eq_norm] at h
  have hh := (norm_le_pi_norm _ j).trans_lt h
  simp only [Pi.sub_apply,Pi.add_apply,reduce,line,← AddCircle.coe_add,
    ← AddCircle.coe_sub,AddCircle.norm_eq,inv_one,one_mul,mul_one] at hh
  let m := round (x j / (2*π) + τ*(v j/(2*π)) - z j / (2*π))
  refine ⟨m,?_⟩
  have he : x j/(2*π) + τ*(v j/(2*π)) - z j/(2*π) - m =
      (x j + τ*v j - 2*π*m - z j)/(2*π) := by field_simp; ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*π)] at hh
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2*π)).mp hh

private theorem finite_times (h : Nonresonant v) (z : Vec n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : QCode, 0 < val H ∧ ∀ x : Vec n, ∃ τ : QCode, 0 < val τ ∧ val τ < val H ∧
      ∀ j : Fin n, ∃ m : ℤ, |x j + val τ * v j - 2*π*m - z j| < δ := by
  have hd : 0 < δ/(2*π) := by positivity
  obtain ⟨r,hr,T,hT,hcover⟩ := uniform_visits (normalized h)
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hd : (Metric.ball (reduce z) _).Nonempty)
  obtain ⟨b,hb⟩ := T.bddAbove
  let H : ℚ := max 0 b + 1
  refine ⟨rationalCode H,by rw [val_rationalCode]; unfold H; positivity,fun x => ?_⟩
  obtain ⟨τ,hτ,hc⟩ := hcover (reduce x)
  have h₀ : τ < H := (hb hτ).trans_lt ((le_max_right ..).trans_lt (lt_add_one _))
  refine ⟨rationalCode τ,?_⟩
  rw [val_rationalCode,val_rationalCode]
  exact ⟨by exact_mod_cast hT τ hτ,by exact_mod_cast h₀,
    fun j => reduce_close j (Metric.mem_ball.mp (hc (Metric.mem_closedBall_self hr.le)))⟩

private theorem margin (hz : inBox (List.ofFn z) Z) :
    ∃ d : ℝ, 0 < d ∧ ∀ j : Fin n, lower Z j + d < z j ∧ z j + d < upper Z j := by
  have hh : ∀ᶠ d : ℝ in 𝓝 0, ∀ j : Fin n,
      lower Z j + d < z j ∧ z j + d < upper Z j := by
    rw [eventually_all]
    intro i
    have hi := (box_iff.mp hz).2 i
    exact ((continuous_const.add continuous_id).continuousAt.eventually
      (gt_mem_nhds (by simpa using hi.1))).and
      ((continuous_const.add continuous_id).continuousAt.eventually (gt_mem_nhds (by simpa using hi.2)))
  have hpos : ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d := self_mem_nhdsWithin
  exact (hpos.and (hh.filter_mono nhdsWithin_le_nhds)).exists

private theorem approx (v : Vec n) {ε : QCode} (he : 0 < val ε) :
    ∃ p : List QCode, dist v (center n p) < val ε / 2 := by
  choose q hq hq' using fun i => between
    (show v i - val ε / 4 < v i + val ε / 4 by linarith)
  refine ⟨List.ofFn q,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (show val ε / 4 < val ε / 2 by linarith)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp [center,List.getD_eq_getElem?_getD,abs_le]
  constructor <;> linarith [hq i,hq' i]


theorem grid_exists (h : Nonresonant v) (hz : inBox (List.ofFn z) Z) :
    ∃ (p : List QCode) (H ε ρ : QCode) (N : ℕ),
      0 < val H ∧ 0 < val ε ∧ 0 < val ρ ∧ dist v (center n p) < val ε / 2 ∧
      GridCover n Z p H ε ρ N := by
  obtain ⟨d,hd,hm⟩ := margin hz
  obtain ⟨H,hH,hT⟩ := finite_times h z (show 0 < d/4 by positivity)
  obtain ⟨ε,he,he'⟩ := between (show 0 < d/8/val H by positivity)
  obtain ⟨ρ,hr,hr'⟩ := between (show 0 < d/8 by positivity)
  obtain ⟨p,hp⟩ := approx v he
  obtain ⟨N,hN⟩ := exists_nat_gt (8 / d)
  have hδ : mesh N < d/8 := by
    unfold mesh
    rw [← one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [(div_lt_iff₀ hd).mp hN]
  have heH := (lt_div_iff₀ hH).mp he'
  refine ⟨p,H,ε,ρ,N,hH,he,hr,hp,(box_iff.mp hz).1,fun l _ => ?_⟩
  obtain ⟨τ,hτ,hτ',ht⟩ := hT (fun i => cell N l i.val)
  refine ⟨τ,hτ,hτ',fun j hj => ?_⟩
  let i : Fin n := ⟨j,List.mem_range.mp hj⟩
  obtain ⟨m,hj'⟩ := ht i
  have hdist : |v i - val (p.getD j (natQ 0))| < val ε / 2 := by
    rw [dist_eq_norm] at hp
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (v - center n p) i).trans_lt hp
  have hh : val τ * |v i - val (p.getD j (natQ 0))| < val H * (val ε / 2) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hτ'.le hdist (abs_nonneg _) hH
  rw [← abs_of_pos hτ,← abs_mul] at hh
  obtain ⟨ha,hb⟩ := abs_lt.mp hh
  obtain ⟨hc,hd'⟩ := abs_lt.mp hj'
  obtain ⟨hl,hu⟩ := hm i
  change lower Z j + d < z i at hl
  change z i + d < upper Z j at hu
  refine ⟨m,?_⟩
  dsimp only [Hit,clearance]
  constructor <;> linarith

end Scalar.Tail
