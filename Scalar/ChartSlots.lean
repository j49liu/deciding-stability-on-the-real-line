import Scalar.ChartSubst

/-! # Coordinates and substitution lists for chart evaluations -/

noncomputable section
namespace Scalar.Tail.Asymptotic.Face
open Filter Primrec
open scoped Topology Tubes

variable {d n : ℕ} {c : Ang d} {s : Mask} {a b : MExpr} {f g : Fn d n}

def slot (d i : ℕ) : MExpr := .var (d+i+1)

theorem slot_pr : Primrec₂ slot := var_pr.comp (succ.comp (nat_add.comp fst snd))

theorem slot_eval (θ : Ang d) (u : Ang n) (i : Fin n) :
    (slot d i).eval (chartEnv θ u) = u i := by
  simp [slot,MExpr.eval,chartEnv]

theorem slot_out (θ : Ang d) (u : Ang n) {i : ℕ} (h : ¬ i < n) :
    (slot d i).eval (chartEnv θ u) = 0 := by
  simp [slot,MExpr.eval,chartEnv,h]

def slots (d : ℕ) (l : List MExpr) : List MExpr :=
  .nat 0 :: ((List.range d).map (slot 0) ++ l)

theorem slots_pr : Primrec₂ slots :=
  list_cons.comp (const _) (list_append.comp (list_map (list_range.comp fst)
    (slot_pr.comp₂ (Primrec₂.const _) .right)) snd)

theorem slots_defined {x : MExpr.Point} {l : List MExpr} (hl : ∀ a ∈ l, a.Defined x) :
    ∀ a ∈ slots d l, a.Defined x := by
  intro a h
  simp only [slots,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl|⟨i,_,rfl⟩|h
  · trivial
  · trivial
  · exact hl _ h

def readAng (d : ℕ) (x : MExpr.Point) : Ang d := fun i => x (i.val+1)
def readSmall (d n : ℕ) (x : MExpr.Point) : Ang n := fun i => x (d+i.val+1)

@[simp] theorem readAng_env (θ : Ang d) (u : Ang n) : readAng d (chartEnv θ u) = θ := by
  ext i
  simp [readAng,chartEnv]

@[simp] theorem readSmall_env (θ : Ang d) (u : Ang n) :
    readSmall d n (chartEnv θ u) = u := by
  ext i
  simp [readSmall,chartEnv]

theorem slots_value {l : List MExpr} {u : Ang n} {x : MExpr.Point} (hl : l.length = n)
    (hu : ∀ i : Fin n, (l.getD i (.nat 0)).eval x = u i) :
    replaceEnv (slots d l) x = chartEnv (readAng d x) u := by
  ext i
  cases i with
  | zero => simp [replaceEnv,slots,MExpr.eval,chartEnv]
  | succ i =>
    simp only [replaceEnv,slots,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,chartEnv]
    by_cases hi : i < d
    · rw [List.getElem?_append_left (by simpa using hi)]
      simp [hi,slot,MExpr.eval,readAng]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp only [hi,dite_false,List.length_map,List.length_range]
      by_cases hi' : i-d < n
      · rw [dite_eq_left hi']
        exact hu ⟨i-d,hi'⟩
      · simp [hi',List.getElem?_eq_none (show l.length ≤ i-d by omega),MExpr.eval]

theorem slots_empty (d : ℕ) (x : MExpr.Point) :
    replaceEnv (slots d []) x = aenv (readAng d x) := by
  have h : replaceEnv (slots d []) x = chartEnv (readAng d x) (0 : Ang 0) :=
    slots_value rfl (fun i => i.elim0)
  simpa only [env_zero] using h

def trim (d : ℕ) (a : MExpr) := paste (slots d []) a

theorem trim_pr : Primrec₂ trim := paste_pr.comp (slots_pr.comp fst (const _)) snd

theorem trim_spec (a : MExpr) (θ : Ang d) (u : Ang n) :
    ((trim d a).Defined (chartEnv θ u) ↔ a.Defined (aenv θ)) ∧
      (trim d a).eval (chartEnv θ u) = a.eval (aenv θ) :=
  paste_equiv _ (slots_defined (by simp)) (by simp [slots_empty])

theorem coeff_eval (s : Mask) (ha : a.Defined (aenv c)) :
    Evaluates c s (trim d a) (fun p : Dom d n => a.eval (aenv p.1)) := by
  have h := ((continuous_aenv.comp continuous_fst).tendsto (c,(0 : Ang n))).eventually
    (MExpr.regular_near ha)
  filter_upwards [h] with p hp _
  exact ⟨(trim_spec _ _ _).1.mpr hp,(trim_spec _ _ _).2⟩

theorem coeff_analytic (ha : a.Defined (aenv c)) :
    AnalyticAt ℝ (fun y : Ang d => a.eval (aenv y)) c := by
  induction a with
  | nat => exact analyticAt_const
  | var i =>
    cases i with
    | zero => exact analyticAt_const
    | succ i =>
      by_cases hi : i < d
      · simp only [MExpr.eval,aenv,env,hi,dite_true]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) ⟨i,hi⟩).analyticAt _
      · simp only [MExpr.eval,aenv,env,hi,dite_false]
        exact analyticAt_const
  | add _ _ hf hg => exact (hf ha.1).add (hg ha.2)
  | sub _ _ hf hg => exact (hf ha.1).sub (hg ha.2)
  | mul _ _ hf hg => exact (hf ha.1).mul (hg ha.2)
  | div _ _ hf hg => exact (hf ha.1).div (hg ha.2.1) ha.2.2
  | sin _ hf => exact Real.analyticAt_sin.comp (hf ha)
  | exp _ hf => exact (hf ha).rexp

end Scalar.Tail.Asymptotic.Face
