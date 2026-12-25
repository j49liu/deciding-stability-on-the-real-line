import Scalar.AngularRigidity
import Scalar.LocalLimits

/-!
# The normalized total derivative

The normalized time coefficient, divided by time, tends to zero.
Only the fastest angular components survive on a bounded term.
-/
noncomputable section
namespace Scalar.Tail.Asymptotic
open Set Filter Topology

variable {d n : ℕ} {c : Ang d} {h : ℕ} {F : Term d} {a : Ang d → ℝ}

theorem axes (w : Ang d) : (∑ i, w i • axis i) = w := by
  simp [axis,← Pi.single_smul,Finset.univ_sum_single]

theorem expand_linear (L : Ang d →L[ℝ] ℝ) (w : Ang d) :
    L w = ∑ i, w i * L (axis i) := by
  simpa [map_sum, map_smul] using (congrArg L (axes w)).symm

theorem expand_along (D : Point d → Point d) (F : Term d) (p : Point d) (ht : 0 < p.1) :
    along D F p = (D p).1 / p.1 * along time F p +
      ∑ i, (D p).2 i * along (turn (axis i)) F p := by
  have he : D p = ((D p).1 / p.1) • time p + ∑ i, (D p).2 i • turn (axis i) p := by
    apply Prod.ext
    · simp [time,turn,Prod.fst_sum,div_mul_cancel₀ _ ht.ne']
    · simpa [time,turn,Prod.snd_sum] using (axes (D p).2).symm
  unfold along
  conv => lhs; rw [he]
  simp [map_sum,map_smul]

def Direction (c : Ang d) (D : Point d → Point d) (u : Ang d) : Prop :=
  Tendsto (fun p => (D p).1 / p.1) (tube c) (𝓝 0) ∧
  Tendsto (fun p => (D p).2) (tube c) (𝓝 u)

theorem directional_limit {D : Point d → Point d} {u : Ang d}
    (hd : Direction c D u)
    (ht : Tendsto (along time F) (tube c) (𝓝 0))
    (hz : ∀ i, Tendsto (along (turn (axis i)) F) (tube c)
      (𝓝 (fderiv ℝ a c (axis i)))) :
    Tendsto (along D F) (tube c) (𝓝 (fderiv ℝ a c u)) := by
  have hw := tendsto_pi_nhds.mp hd.2
  have hh := (hd.1.mul ht).add (tendsto_finsetSum Finset.univ fun i _ => (hw i).mul (hz i))
  rw [mul_zero,zero_add,← expand_linear] at hh
  exact hh.congr' ((positive_time c).mono fun p h => (expand_along _ _ _ h).symm)

structure Fast (c : Ang d) (D : Point d → Point d)
    (e : Ang n →L[ℝ] Ang d) (v : Ang n) : Prop where
  block : BlockMap e
  irr : Nonresonant v
  regular : ∃ k, Tame c k (fun p => (D p).1) ∧ ∀ i, Tame c k (fun p => (D p).2 i)
  independent : ∀ p z, D (p.1,p.2 + e z) = D p
  limit : Direction c D (e v)

variable {D : Point d → Point d} {e : Ang n →L[ℝ] Ang d} {v : Ang n}

def move (w : Ang d) (p : Point d) : Point d := (p.1,p.2 + w)

theorem move_limit (c w : Ang d) :
    Tendsto (move w) (tube c) (tube (c+w)) :=
  tendsto_fst.prodMk (tendsto_snd.add_const w)

theorem Fast.slice (h : Fast c D e v) (z : Ang n) : Direction (c + e z) D (e v) := by
  have ht : Tendsto (move (e (-z))) (tube (c+e z)) (tube c) := by
    simpa using move_limit (c+e z) (e (-z))
  constructor
  · simpa only [Function.comp_def,move,h.independent] using! h.limit.1.comp ht
  · simpa only [Function.comp_def,move,h.independent] using! h.limit.2.comp ht

theorem Fast.total (hD : Fast c D e v) (hf : Tame c h F) : ∃ k, Tame c k (along D F) := by
  obtain ⟨k,hk,hk'⟩ := hD.regular
  exact ⟨max h k,hf.total (le_max_left _ _) (hk.mono (Set.Subset.refl _) (le_max_right _ _))
    (fun i => (hk' i).mono (Set.Subset.refl _) (le_max_right _ _))⟩

theorem Fast.limit_on_slice (hD : Fast c D e v) (hc : Trichotomy c) (hf : Tame c h F)
    (hl : LocalLimits c F a) (ha : AnalyticAt ℝ a c) :
    ∀ᶠ z in 𝓝 (0 : Ang n),
      Tendsto (along D F) (tube (c + e z)) (𝓝 (fderiv ℝ a (c + e z) (e v))) := by
  have ht : Tendsto (fun z => c + e z) (𝓝 0) (𝓝 c) := by
    simpa using! (show Continuous (fun z => c + e z) by fun_prop).tendsto 0
  have hz : ∀ᶠ w in 𝓝 c, ∀ i, Tendsto (along (turn (axis i)) F) (tube w)
      (𝓝 (fderiv ℝ a w (axis i))) := eventually_all.mpr (hl.angleD hc hf ha)
  filter_upwards [ht.eventually hz,ht.eventually (hl.timeD hc hf)] with z h1 h2
  exact directional_limit (hD.slice z) h2 h1

theorem Fast.bounded (hD : Fast c D e v) (hc : Trichotomy c) (hf : Tame c h F)
    (hb : Bounded c F) : Bounded c (along D F) := by
  obtain ⟨a,_,ha,hl⟩ := hc.bounded hf hb
  have h := (hD.limit_on_slice hc hf hl ha).self_of_nhds
  simp only [map_zero,add_zero] at h
  exact Bounded.of_tendsto h

end Scalar.Tail.Asymptotic
