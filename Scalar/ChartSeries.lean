import Scalar.ChartSupport

/-!
# Convergent expansions of charts

The coefficient functions depend on a parameter θ. A summable majorant
on a common polydisc gives convergence and continuity at (θ₀,0). Every
part in the finite splitting inherits a majorant by shifting the old one.
The formal coefficient identity thus holds on a single neighborhood.
-/

noncomputable section
namespace Scalar.Tail.Chart
open Filter
open scoped Topology

variable {ι Θ : Type} [Fintype ι]

abbrev Series (ι Θ : Type) := Index ι → Θ → ℝ
abbrev Variables (ι : Type) := ι → ℝ

/-- Standard operations on arrays of Taylor coefficients. -/
def seriesOps : Ops ι (Series ι Θ) where
  shift β a n := a (β + n)
  place β a n := if β ≤ n then a (n - β) else 0
  sub a b := a - b

theorem seriesOps_correct : (seriesOps (ι := ι) (Θ := Θ)).Correct id :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def mon (u : Variables ι) (n : Index ι) : ℝ := ∏ i, u i ^ n i

@[simp] theorem mon_zero (u : Variables ι) : mon u 0 = 1 := by simp [mon]

theorem zero_mon {n : Index ι} (h : n ≠ 0) : mon 0 n = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

theorem mon_add (u : Variables ι) (m n : Index ι) : mon u (m + n) = mon u m * mon u n := by
  simp [mon, pow_add, Finset.prod_mul_distrib]

theorem mon_pos {u : Variables ι} (h : ∀ i, 0 < u i) (n : Index ι) : 0 < mon u n :=
  Finset.prod_pos fun i _ => pow_pos (h i) _

theorem mon_bound {u : Variables ι} {r : ℝ} (hu : ∀ i, |u i| ≤ r) (n : Index ι) :
    |mon u n| ≤ mon (fun _ => r) n := by
  simp only [mon, Finset.abs_prod, abs_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hu i) _)

theorem mon_continuous (n : Index ι) : Continuous (fun u : Variables ι => mon u n) := by
  unfold mon
  fun_prop

def value (a : Series ι Θ) (p : Θ × Variables ι) : ℝ :=
  ∑' n, a n p.1 * mon p.2 n

@[simp] theorem value_zero (a : Series ι Θ) (θ : Θ) : value a (θ,0) = a 0 θ := by
  rw [value,tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_mon hn]

theorem hasSum_place (a : Series ι Θ) (β : Index ι) (p : Θ × Variables ι)
    (ha : Summable (fun n => a n p.1 * mon p.2 n)) :
    HasSum (fun n => seriesOps.place β a n p.1 * mon p.2 n) (mon p.2 β * value a p) := by
  have hi : Function.Injective (fun n => β + n) := add_right_injective β
  apply (hi.hasSum_iff ?_).mp
  · convert (ha.hasSum.mul_left (mon p.2 β)) using 1
    ext n
    simp [seriesOps,mon_add,add_tsub_cancel_left]
    ring
    rfl
  · intro n hn
    have h : ¬ β ≤ n := fun he => hn ⟨n-β,add_tsub_cancel_of_le he⟩
    simp [seriesOps,h]

variable [TopologicalSpace Θ] {θ₀ : Θ} {a : Series ι Θ}

/-- Normal convergence on a fixed polydisc with coefficients continuous
at the chosen parameter. -/
structure NormalAt (a : Series ι Θ) (θ₀ : Θ) : Prop where
  cont : ∀ n, ContinuousAt (a n) θ₀
  majorant : ∃ r : ℝ, 0 < r ∧ ∃ w : Index ι → ℝ, Summable w ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ n, |a n θ| * mon (fun _ => r) n ≤ w n

namespace NormalAt

theorem bounds (h : NormalAt a θ₀) :
    ∃ w : Index ι → ℝ, Summable w ∧
      ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), ∀ n, ‖a n p.1 * mon p.2 n‖ ≤ w n := by
  obtain ⟨r,hr,w,hw,hb⟩ := h.majorant
  refine ⟨w,hw,?_⟩
  have hu : ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), ∀ i, |p.2 i| ≤ r := by
    rw [eventually_all]
    intro i
    have hc : Continuous (fun p : Θ × Variables ι => |p.2 i|) := by fun_prop
    exact (hc.continuousAt.eventually (ge_mem_nhds (by simpa using hr)))
  filter_upwards [hu,(continuous_fst.tendsto (θ₀, (0 : Variables ι))).eventually hb] with p hp hq
  intro n
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_left (mon_bound hp n) (abs_nonneg _)).trans (hq n)

theorem summable (h : NormalAt a θ₀) :
    ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), Summable (fun n => a n p.1 * mon p.2 n) := by
  obtain ⟨_,hw,hb⟩ := h.bounds
  exact hb.mono (fun _ hp => Summable.of_norm_bounded hw hp)

theorem continuous (h : NormalAt a θ₀) : ContinuousAt (value a) (θ₀,0) := by
  obtain ⟨_,hw,hb⟩ := h.bounds
  exact tendsto_tsum_of_dominated_convergence hw (fun n =>
    ((h.cont n).comp continuousAt_fst).mul
      ((mon_continuous n).continuousAt.comp continuousAt_snd)) hb

theorem of_piece (h : NormalAt a θ₀) {β : Index ι} {d : Series ι Θ}
    (hd : ∀ n, d n = 0 ∨ d n = a (β + n)) : NormalAt d θ₀ := by
  obtain ⟨r,hr,w,hw,hb⟩ := h.majorant
  have hp : 0 < mon (fun _ : ι => r) β := mon_pos (fun _ => hr) _
  have hi : Function.Injective (fun n => β + n) := add_right_injective β
  refine ⟨?_,r,hr,_,(hw.comp_injective hi).div_const (mon (fun _ => r) β),?_⟩
  · intro n
    rcases hd n with hn|hn
    · rw [hn]; exact continuousAt_const
    · rw [hn]; exact h.cont _
  · filter_upwards [hb] with θ hθ
    intro n
    rw [le_div_iff₀ hp,Function.comp_apply]
    apply le_trans _ (hθ (β+n))
    rw [mon_add,mul_assoc,mul_comm (mon _ n)]
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hp.le (mon_pos (fun _ => hr) n).le)
    rcases hd n with hn|hn <;> simp [hn]

/-- Apply the coefficient splitting to an arbitrary chart representation
whose operations satisfy the Taylor coefficient rules. -/
theorem split {C : Type} {o : Ops ι C} {coeff : C → Series ι Θ} {c : C}
    (h : NormalAt (coeff c) θ₀) (ho : o.Correct coeff) :
    ∃ d : Index ι → C, d = o.part (minima (coeff c)).toList c ∧
      (∀ β ∈ minima (coeff c), NormalAt (coeff (d β)) θ₀ ∧ coeff (d β) 0 = coeff c β) ∧
      ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0),
        value (coeff c) p = ∑ β ∈ minima (coeff c), mon p.2 β * value (coeff (d β)) p := by
  obtain ⟨d,hd,he,hz,hp⟩ := ho.split_minima c
  have hn : ∀ β ∈ minima (coeff c), NormalAt (coeff (d β)) θ₀ :=
    fun β hβ => h.of_piece (hp β hβ)
  refine ⟨d,hd,fun β hβ => ⟨hn β hβ,hz β hβ⟩,?_⟩
  have hs : ∀ᶠ p : Θ × Variables ι in 𝓝 (θ₀,0), ∀ β ∈ minima (coeff c),
      Summable (fun n => coeff (d β) n p.1 * mon p.2 n) :=
    (eventually_all_finite (minima (coeff c)).finite_toSet).mpr
      (fun β hβ => (hn β hβ).summable)
  filter_upwards [hs] with p hsum
  have htotal := hasSum_sum (s := minima (coeff c))
    (fun β hβ => hasSum_place _ β p (hsum β hβ))
  suffices hh : HasSum (fun n => coeff c n p.1 * mon p.2 n)
      (∑ β ∈ minima (coeff c), mon p.2 β * value (coeff (d β)) p) from hh.tsum_eq
  convert htotal using 1
  ext n
  rw [he n,Finset.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro β _
  rw [ho.place]
  rfl

end NormalAt

end Scalar.Tail.Chart
