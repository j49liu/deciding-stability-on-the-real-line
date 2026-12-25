import Scalar.TubeScale
import Scalar.TubeEnclose

/-!
# Plugging positive infinitesimals into a chart
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic Numeric
open scoped Topology

theorem all_list {α β : Type} {s : List β} {l : Filter α} {P : β → α → Prop}
    (h : ∀ b ∈ s, ∀ᶠ x in l, P b x) : ∀ᶠ x in l, ∀ b ∈ s, P b x :=
  (eventually_all_finite (I := {b | b ∈ s}) (p := P) (List.finite_toSet _)).mpr h

def slot (d : ℕ) (s : List MExpr) (i : ℕ) : MExpr :=
  if i = 0 then .nat 0 else if i ≤ d then .var i else s.getD (i-1-d) (.nat 0)

def plug (d : ℕ) (s : List MExpr) (a : MExpr) := replace (slot d s) a

theorem plug_pr : Primrec fun p : ℕ × List MExpr × MExpr => plug p.1 p.2.1 p.2.2 := by
  open Primrec in
    have h : Primrec₂ (fun p : ℕ × List MExpr => slot p.1 p.2) :=
      Primrec.ite (Primrec.eq.comp snd (const 0)) (const _)
        (Primrec.ite (nat_le.comp snd (fst.comp fst)) (var_pr.comp snd)
          ((list_getD (MExpr.nat 0)).comp (snd.comp fst)
            (nat_sub.comp (nat_sub.comp snd (const 1)) (fst.comp fst))))
    exact (replace_pr h).comp (fst.pair (fst.comp snd)) (snd.comp snd)

variable {d n : ℕ} {c : Ang d} {s : List MExpr} {a b : MExpr}

def args (n : ℕ) (s : List MExpr) (p : Point d) : Ang n :=
  fun i => value (s.getD i.val (.nat 0)) p

theorem slot_env (h : s.length = n) (p : Point d) :
    (fun i => (slot d s i).eval (env p)) = chartEnv p.2 (args n s p) := by
  ext i
  cases i with
  | zero => simp [slot,chartEnv,MExpr.eval]
  | succ i =>
    by_cases hi : i < d
    · simp [slot,chartEnv,MExpr.eval,env,hi]
    · by_cases hj : i-d < n
      · simp [slot,chartEnv,hi,hj,args,value]
      · have hh : s.length ≤ i-d := by omega
        simp [slot,chartEnv,hi,hj,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh,MExpr.eval]

theorem slot_domain {x : MExpr.Point} (h : ∀ b ∈ s, b.Defined x) (i : ℕ) :
    (slot d s i).Defined x := by
  unfold slot
  split_ifs
  · trivial
  · trivial
  · rw [List.getD_eq_getElem?_getD]
    cases he : s[i-1-d]? with
    | none => trivial
    | some b => exact h b (List.mem_of_getElem? he)

theorem plug_value (h : s.length = n) (a : MExpr) (p : Point d) :
    value (plug d s a) p = a.eval (chartEnv p.2 (args n s p)) := by
  rw [value,plug,replace_eval,slot_env h]

theorem plug_defined (h : s.length = n) (a : MExpr) (p : Point d)
    (hs : ∀ b ∈ s, b.Defined (env p)) :
    (plug d s a).Defined (env p) ↔ a.Defined (chartEnv p.2 (args n s p)) := by
  rw [plug,replace_defined a (slot_domain (d := d) hs),slot_env h]

theorem args_mem (h : s.length = n) (i : Fin n) : s.getD i.val (.nat 0) ∈ s := by
  have hi : i.val < s.length := h.symm ▸ i.isLt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact List.getElem_mem hi

structure SmallArgs (c : Ang d) (s : List MExpr) : Prop where
  dom : ∀ a ∈ s, Domain c a
  pos : ∀ a ∈ s, ∀ᶠ p in tube c, 0 < value a p
  small : ∀ a ∈ s, Tendsto (value a) (tube c) (𝓝 0)

theorem SmallArgs.joint (hs : SmallArgs c s) (h : s.length = n) :
    Tendsto (fun p => (p.2,args n s p)) (tube c) (𝓝 (c,0)) :=
  tendsto_snd.prodMk_nhds (tendsto_pi_nhds.mpr fun i => hs.small _ (args_mem h i))

theorem SmallArgs.realize (hs : SmallArgs c s) (h : s.length = n)
    {f : FunctionOn d (Fin n)}
    (hf : ∀ᶠ y in 𝓝 ((c,0) : Ang d × Ang n), (∀ i, 0 < y.2 i) →
          a.Defined (chartEnv y.1 y.2) ∧ a.eval (chartEnv y.1 y.2) = f y) :
    Domain c (plug d s a) ∧
    value (plug d s a) =ᶠ[tube c] fun p => f (p.2,args n s p) := by
  rw [Domain,Filter.EventuallyEq,← eventually_and]
  filter_upwards [(hs.joint h).eventually hf,all_list hs.pos,
    all_list (P := fun (b : MExpr) p => b.Defined (env p)) hs.dom] with p hp hpos hdom
  rw [plug_defined h _ _ hdom,plug_value h]
  exact hp fun i => hpos _ (args_mem h i)

theorem chart_limit (C : ChartTests) {gs : List MExpr} (hs : SmallArgs c s)
    (ht : C.chartTest (d,s.length,a.code,b.code,gs.map MExpr.code))
    (hg : ∀ g ∈ gs, g.Defined (aenv c)) :
    Domain c (plug d s a) ∧ Tendsto (value (plug d s a)) (tube c) (𝓝 (b.eval (aenv c))) := by
  obtain ⟨_,f,hf,hb,hy⟩ := C.sound ht hg
  obtain ⟨hd,he⟩ := hs.realize rfl hy
  rw [← hb]
  exact ⟨hd,(hf.tendsto.comp (hs.joint rfl)).congr' he.symm⟩

end Scalar.Tail.Tubes
