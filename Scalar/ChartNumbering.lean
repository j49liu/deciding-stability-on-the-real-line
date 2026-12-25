import Scalar.ChartProfileShift

/-!
# Numbering the small variables

The analytic construction can use arbitrary finite types as sets of
coordinates. Finite certificates number their coordinates from zero,
and list a monomial's factors with repetitions.
-/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face

open Filter Chart
open scoped Topology

variable {d n : ℕ} {c : Ang d} {T : Identities} {ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def relabel (e : Fin n ≃ ι) (f : FunctionOn d ι) (p : Dom d n) : ℝ :=
  f (p.1,p.2 ∘ e.symm)

omit [DecidableEq ι] in
theorem relabel_analytic (e : Fin n ≃ ι) :
    AnalyticAt ℝ (fun p : Dom d n => (p.1,p.2 ∘ e.symm)) (c,0) := by
  apply analyticAt_fst.prod
  apply AnalyticAt.pi
  intro i
  exact ((ContinuousLinearMap.proj (e.symm i)).comp
    (ContinuousLinearMap.snd ℝ (Ang d) (Ang n))).analyticAt _

theorem monomial_row (e : Fin n ≃ ι) (β : Index ι) (hn : β ≠ 0) :
    ∃ r, ∀ u : Ang n, rowVal u r = mon (u ∘ e.symm) β := by
  have aux (β : Index ι) :
      ∃ r : List ℕ, ∀ u : Ang n, (r.map (entry u)).prod = mon (u ∘ e.symm) β := by
    induction β using WellFounded.induction (wellFounded_lt (α := Index ι)) with
    | h β ih =>
      by_cases hβ : β = 0
      · exact ⟨[],by simp [hβ]⟩
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hβ
      let γ := β - basis i
      have he : γ + basis i = β := tsub_add_cancel_of_le ((basis_le i β).mpr hi)
      have hlt : γ < β := by
        rw [← he]
        exact lt_add_of_pos_right _ (lt_of_le_of_ne (fun _ => Nat.zero_le _) fun h => by
          have := congrFun h i
          simp [basis] at this)
      obtain ⟨r,hr⟩ := ih γ hlt
      refine ⟨(e.symm i).val::r,?_⟩
      intro u
      rw [List.map_cons,List.prod_cons,hr,← he,mon_add,mon_basis,mul_comm]
      simp [entry]
  obtain ⟨r,hr⟩ := aux β
  have hne : r ≠ [] := by
    rintro rfl
    have h := hr 0
    rw [show (0 : Ang n) ∘ e.symm = 0 from rfl,zero_mon hn] at h
    simp at h
  exact ⟨r,by simpa only [rowVal,hne,ite_false] using hr⟩

omit [DecidableEq κ] in
theorem make_rows (G : Ang n → κ → ℝ) (h : ∀ j, ∃ r, ∀ u, rowVal u r = G u j) :
    ∃ (w : Rows) (e : Fin w.length ≃ κ), ∀ u, applyRows w u ∘ e.symm = G u := by
  choose r hr using h
  let a := (Fintype.equivFin κ).symm
  let w := List.ofFn (fun i => r (a i))
  have hw : w.length = Fintype.card κ := List.length_ofFn
  refine ⟨w,(finCongr hw).trans a,?_⟩
  intro u
  ext j
  simp [applyRows,w,a,hr]

omit [DecidableEq κ] in
theorem apply_rows {f : FunctionOn d κ} (hf : ∀ {m} (e : Fin m ≃ κ), All T c (relabel e f))
    (G : Ang n → κ → ℝ) (h : ∀ j, ∃ r, ∀ u, rowVal u r = G u j) :
    All T c (fun p : Dom d n => f (p.1,G p.2)) := by
  obtain ⟨w,e,he⟩ := make_rows G h
  intro k
  apply ((hf e k).compose w).congr
  exact Eventually.of_forall fun p => congrArg (fun z => f (p.1,z)) (he p.2)

omit [DecidableEq κ] in
theorem relabel_substitute {f : FunctionOn d κ}
    (hf : ∀ {m} (e : Fin m ≃ κ), All T c (relabel e f))
    {b : κ → Index ι} (hb : ∀ j, b j ≠ 0) (e : Fin n ≃ ι) :
    All T c (relabel e (Chart.substitute b f)) :=
  apply_rows hf (fun u j => mon (u ∘ e.symm) (b j)) fun j => monomial_row e (b j) (hb j)

theorem relabel_restrict {f : FunctionOn d ι}
    (hf : ∀ {m} (e : Fin m ≃ ι), All T c (relabel e f))
    (i : ι) (e : Fin n ≃ ι) :
    All T c (relabel e (fun p : Domain d ι => f (p.1,Function.update p.2 i 0))) := by
  apply apply_rows hf (fun u => Function.update (u ∘ e.symm) i 0)
  intro j
  by_cases hj : j = i
  · exact ⟨[],by simp [rowVal,hj]⟩
  · exact ⟨[(e.symm j).val],by simp [rowVal,hj,entry]⟩

theorem all_constructed {f : FunctionOn d ι} (hf : Constructed c f) :
    ∀ {n} (e : Fin n ≃ ι), All T c (relabel e f) := by
  induction hf with
  | coeffTerm ha hb => exact fun _ _ => Profile.constant ha hb
  | coord i => exact fun e _ => Profile.coordinate (e.symm i)
  | congr _ he ih =>
    intro n e k
    exact (ih e k).congr (he.comp_tendsto (relabel_analytic e).continuousAt.tendsto)
  | add _ _ ih ij => exact fun e k => (ih e k).add (ij e k)
  | sub _ _ ih ij => exact fun e k => (ih e k).sub (ij e k)
  | mul _ _ ih ij => exact fun e k => (ih e k).mul (ij e k)
  | inv _ hn ih => exact fun e k => (ih e k).inv hn
  | sin _ ih => exact fun e k => (ih e k).sin_cos.1
  | cos _ ih => exact fun e k => (ih e k).sin_cos.2
  | exp _ ih => exact fun e k => (ih e k).exp
  | substitute _ hn ih => exact fun e => relabel_substitute ih hn e
  | restrict _ i ih => exact fun e => relabel_restrict ih i e
  | remove_factor hg i _ ih =>
    intro n e
    exact All.remove (hg.comp_of_eq (relabel_analytic e) rfl) (e.symm i) (ih e)

end Scalar.Tail.Asymptotic.Face
