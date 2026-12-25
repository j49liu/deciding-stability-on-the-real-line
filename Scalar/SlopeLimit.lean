import Mathlib

/-!
# Derivatives of bounded tame terms

The derivative along a short flow has a limit in the extended line.
A mean-value argument identifies it with the finite derivative of the
limit. This applies both to angle translations and to time dilation.
-/
noncomputable section
namespace Scalar.Tail
open Set Filter Topology

variable {α : Type} {l : Filter α} [l.NeBot] {f g : ℝ → α → ℝ} {u : ℝ → ℝ} {b : ℝ}

theorem slope_closed (hd : ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ l,
      HasDerivAt (fun s => f s p.2) (g p.1 p.2) p.1)
    (hl : ∀ᶠ s in 𝓝 (0:ℝ), Tendsto (f s) l (𝓝 (u s)))
    (hu : HasDerivAt u b 0) {s : Set ℝ} (hs : IsClosed s)
    (hg : ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ l, g p.1 p.2 ∈ s) : b ∈ s := by
  obtain ⟨p,hp,q,hq,h⟩ := eventually_prod_iff.mp (hd.and hg)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hp
  apply hs.mem_of_tendsto (hu.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))
  filter_upwards [Ioo_mem_nhdsGT hδ, hl.filter_mono nhdsWithin_le_nhds] with t ht ht'
  rw [slope_def_field]
  apply hs.mem_of_tendsto ((ht'.sub hl.self_of_nhds).div_const _)
  filter_upwards [hq] with x hx
  have hi (a : ℝ) (ha : a ∈ Icc 0 t) : p a :=
    hδ' (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ha.1]; exact ha.2.trans_lt ht.2)
  have h1 (a : ℝ) (ha : a ∈ Icc 0 t) :
      HasDerivAt (fun s => f s x) (g a x) a := (h (hi a ha) hx).1
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope (fun s => f s x) (fun s => g s x)
    ht.1 (fun a ha => (h1 a ha).continuousAt.continuousWithinAt)
    (fun a ha => h1 a (Ioo_subset_Icc_self ha))
  exact he ▸ (h (hi _ (Ioo_subset_Icc_self ha)) hx).2

def Classified (l : Filter α) (g : α → ℝ) : Prop :=
  (∃ y, Tendsto g l (𝓝 y)) ∨ Tendsto g l atTop ∨ Tendsto g l atBot

theorem slope_limit (hd : ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ l,
      HasDerivAt (fun s => f s p.2) (g p.1 p.2) p.1)
    (hl : ∀ᶠ s in 𝓝 (0:ℝ), Tendsto (f s) l (𝓝 (u s)))
    (hu : HasDerivAt u b 0)
    (hc : Classified (𝓝 (0:ℝ) ×ˢ l) (fun p => g p.1 p.2)) :
    Tendsto (fun p : ℝ × α => g p.1 p.2) (𝓝 (0:ℝ) ×ˢ l) (𝓝 b) := by
  rcases hc with ⟨y,hy⟩|ht|ht
  · have he : b = y := by
      by_contra hn
      have hs := isClosed_Iic (a := (b+y)/2)
      rcases lt_or_gt_of_ne hn with hby|hyb
      · have hbad := slope_closed hd hl hu (isClosed_Ici (a := (b+y)/2))
          (hy.eventually (lt_mem_nhds (by linarith : (b+y)/2 < y)) |>.mono fun _ h => le_of_lt h)
        exact (show b < (b+y)/2 by linarith).not_ge hbad
      · have hbad := slope_closed hd hl hu hs
          (hy.eventually (gt_mem_nhds (by linarith : y < (b+y)/2)) |>.mono fun _ h => le_of_lt h)
        exact (show (b+y)/2 < b by linarith).not_ge hbad
    exact he ▸ hy
  · have hbad := slope_closed hd hl hu isClosed_Ici (ht.eventually (eventually_ge_atTop (b+1)))
    exact ((show b < b+1 by linarith).not_ge hbad).elim
  · have hbad := slope_closed hd hl hu isClosed_Iic (ht.eventually (eventually_le_atBot (b-1)))
    exact ((show b-1 < b by linarith).not_ge hbad).elim

theorem flow_limit {F G : α → ℝ} {flow : ℝ → α → α}
    (h0 : ∀ x, flow 0 x = x)
    (ht : Tendsto (fun p : ℝ × α => flow p.1 p.2) (𝓝 0 ×ˢ l) l)
    (hd : ∀ᶠ p in 𝓝 (0:ℝ) ×ˢ l,
      HasDerivAt (fun s => F (flow s p.2)) (G (flow p.1 p.2)) p.1)
    (hl : ∀ᶠ s in 𝓝 (0:ℝ), Tendsto (fun x => F (flow s x)) l (𝓝 (u s)))
    (hu : HasDerivAt u b 0) (hc : Classified l G) :
    Tendsto G l (𝓝 b) := by
  have hc' : Classified (𝓝 (0:ℝ) ×ˢ l) (fun p => G (flow p.1 p.2)) := by
    rcases hc with ⟨y,h⟩|h|h
    · exact Or.inl ⟨y,h.comp ht⟩
    · exact Or.inr (Or.inl (h.comp ht))
    · exact Or.inr (Or.inr (h.comp ht))
  have h := slope_limit (f := fun s x => F (flow s x)) (g := fun s x => G (flow s x)) hd hl hu hc'
  have hx : Tendsto (fun x : α => ((0:ℝ),x)) l (𝓝 0 ×ˢ l) := tendsto_const_nhds.prodMk tendsto_id
  simpa only [Function.comp_def,h0] using h.comp hx

end Scalar.Tail
