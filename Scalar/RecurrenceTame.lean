import Scalar.RecurrenceJoint

/-!
# Tameness of the recurrence tests

Both the values and every denominator are controlled. The derivative of
a tame function is treated semantically, so that the half-angle formula
in the syntax for cosine does not impose an extra hypothesis.
-/

noncomputable section
namespace Scalar.Tail

open Filter Asymptotic Numeric
open scoped Topology

variable {w z : List ℝ} {a b : MExpr} {s : System} {g : List MExpr}

def TermTame (a : MExpr) (w : List ℝ) : Prop :=
  ∃ h, Tame w.get h (fun p => a.eval (env p))

theorem point_env {n : ℕ} (p : Point n) : point p.1 (List.ofFn p.2) = env p := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    by_cases hi : i < n <;> simp [point,env,hi]

namespace TermTame

theorem nat (n : ℕ) : TermTame (.nat n) w :=
  ⟨0,by simpa [MExpr.eval] using! TameWithin.rat (c := w.get) (S := Set.univ) (h := 0) n⟩

theorem time : TermTame (.var 0) w :=
  ⟨0,by simpa [MExpr.eval,env] using! TameWithin.power (c := w.get) (S := Set.univ) (h := 0) 1⟩

theorem add (ha : TermTame a w) (hb : TermTame b w) : TermTame (.add a b) w := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨max u v,(hu.mono Set.Subset.rfl (le_max_left u v)).add
    (hv.mono Set.Subset.rfl (le_max_right u v))⟩

theorem sub (ha : TermTame a w) (hb : TermTame b w) : TermTame (.sub a b) w := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨max u v,(hu.mono Set.Subset.rfl (le_max_left u v)).sub
    (hv.mono Set.Subset.rfl (le_max_right u v))⟩

theorem mul (ha : TermTame a w) (hb : TermTame b w) : TermTame (.mul a b) w := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨max u v,(hu.mono Set.Subset.rfl (le_max_left u v)).mul
    (hv.mono Set.Subset.rfl (le_max_right u v))⟩

theorem div (ha : TermTame a w) (hb : TermTame b w)
    (hn : ∀ᶠ p in tube w.get, b.eval (env p) ≠ 0) : TermTame (.div a b) w := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  exact ⟨max u v,(hu.mono Set.Subset.rfl (le_max_left u v)).div
    (hv.mono Set.Subset.rfl (le_max_right u v)) hn⟩

def proj (w z : List ℝ) (p : Point (w++z).length) : Point w.length :=
  (p.1,fun i => p.2 ⟨i.val,by simp; omega⟩)

theorem tends_proj (w z : List ℝ) : Tendsto (proj w z) (tube (w++z).get) (tube w.get) := by
  let f : Ang (w++z).length → Ang w.length :=
    fun y i => y ⟨i.val,by simp; omega⟩
  have hf : Continuous f := continuous_pi fun i => continuous_apply _
  have he : f (w++z).get = w.get := by
    funext i
    simp [f,List.getElem_append_left]
  have ht : Tendsto f (𝓝 (w++z).get) (𝓝 w.get) := he ▸ hf.tendsto _
  exact tendsto_fst.prodMk (ht.comp tendsto_snd)

theorem lift {h : ℕ} {A : Term w.length} (ha : Tame w.get h A) (z : List ℝ) :
    Tame (w++z).get h (A ∘ proj w z) := by
  have ht := tends_proj w z
  generalize he : (Set.univ : Set (Term w.length)) = S at ha
  induction ha with
  | rat q => exact .rat q
  | power q => exact .power q
  | sinAngle i => exact .sinAngle ⟨i.val,by simp; omega⟩
  | cosAngle i => exact .cosAngle ⟨i.val,by simp; omega⟩
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib
  | div _ _ hn ia ib => exact ia.div ib (ht.eventually hn)
  | sin _ hb ia => exact ia.sin ⟨_,ht.eventually hb.choose_spec⟩
  | cos _ hb ia => exact ia.cos ⟨_,ht.eventually hb.choose_spec⟩
  | exp _ _ ia => exact ia.exp (Set.mem_univ _)
  | congr _ h ia => exact ia.congr (ht.eventually h)

theorem trunc (h : TermTame a w) {n : ℕ} (hw : w.length = n) (z : List ℝ) :
    TermTame (truncate n a) (w++z) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,(lift hk z).congr (Eventually.of_forall fun p => ?_)⟩
  simp only [Function.comp_apply,← point_env]
  let y := List.ofFn p.2
  have he : y.take w.length = List.ofFn (proj w z p).2 := by
    apply List.ext_getElem
    · simp [y]
    · intro i hi hi'
      simp [y,proj]
  have hu : (y.take w.length).length = n := by simp [y,← hw]
  have ht := truncate_eval hu a p.1 (y.drop w.length)
  rw [List.take_append_drop,he] at ht
  exact ht.symm

end TermTame

namespace TameExpr

theorem val (ha : TameExpr a w) : TermTame a w := ha _ List.mem_cons_self

theorem den (ha : TameExpr a w) : ∀ c ∈ denoms a, TermTame c w :=
  fun c hc => ha c (List.mem_cons_of_mem _ hc)

theorem of_val_den (ha : TermTame a w) (hd : ∀ c ∈ denoms a, TermTame c w) :
    TameExpr a w := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact ha
  · exact hd c hc

theorem nat (n : ℕ) : TameExpr (.nat n) w :=
  of_val_den (.nat n) (by simp [denoms])

theorem time : TameExpr (.var 0) w :=
  of_val_den .time (by simp [denoms])

private theorem append (ha : TameExpr a w) (hb : TameExpr b w) :
    ∀ c ∈ denoms a ++ denoms b, TermTame c w := by
  intro c hc
  exact (List.mem_append.mp hc).elim (ha.den c) (hb.den c)

theorem sub (ha : TameExpr a w) (hb : TameExpr b w) : TameExpr (.sub a b) w :=
  of_val_den (ha.val.sub hb.val) (append ha hb)

theorem mul (ha : TameExpr a w) (hb : TameExpr b w) : TameExpr (.mul a b) w :=
  of_val_den (ha.val.mul hb.val) (append ha hb)

theorem div (ha : TameExpr a w) (hb : TameExpr b w)
    (hn : ∀ᶠ p in tube w.get, b.eval (env p) ≠ 0) : TameExpr (.div a b) w := by
  apply of_val_den (ha.val.div hb.val hn)
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact hb.val
  · exact append ha hb c hc

theorem rational (q : QCode) : TameExpr (Tail.rational q) w :=
  ((nat _).sub (nat _)).div (nat _) (Eventually.of_forall fun _ => by simp [MExpr.eval]; positivity)

theorem trunc (h : TameExpr a w) {n : ℕ} (hw : w.length = n) (z : List ℝ) :
    TameExpr (truncate n a) (w++z) := by
  have he : denoms (truncate n a) = (denoms a).map (truncate n) := by
    clear h
    induction a with
    | var i => rw [truncate]; split <;> rfl
    | _ => simp only [denoms,truncate,List.map_nil,List.map_cons,List.map_append, *]
  intro b hb
  rw [he,← List.map_cons] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  exact TermTame.trunc (h c hc) hw z

end TameExpr


private theorem contains_getD {α : Type} {xs : List α} {i : ℕ} (a : α) (h : i < xs.length) :
    xs.getD i a ∈ xs := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h

private theorem along_den {v : List MExpr} (hv : TameList v w)
    (ha : ∀ b ∈ denoms a, TermTame b w) : ∀ b ∈ denoms (along v a), TermTame b w := by
  induction a with
  | nat => simp [along,denoms]
  | var i =>
    simp only [along]
    cases h : (MExpr.nat 1 :: v)[i]? with
    | none => simp [denoms]
    | some b =>
      rcases List.mem_cons.mp (List.mem_of_getElem? h) with rfl|hb
      · simp [denoms]
      · exact (hv b hb).den
  | exp a ih =>
    simp only [along,denoms,List.forall_mem_append] at ha ⊢
    exact ⟨ha,ih ha⟩
  | sin a ih =>
    simp only [along,cosGate,denoms,List.forall_mem_append,List.forall_mem_cons] at ha ⊢
    simp [TermTame.nat]
    exact ⟨ha,ih ha⟩
  | add a b ia ib | sub a b ia ib =>
    simp only [along,denoms,List.forall_mem_append] at ha ⊢
    exact ⟨ia ha.1,ib ha.2⟩
  | mul a b ia ib =>
    simp only [along,denoms,List.forall_mem_append] at ha ⊢
    exact ⟨⟨ia ha.1,ha.2⟩,ha.1,ib ha.2⟩
  | div a b ia ib =>
    simp only [along,denoms,List.forall_mem_append,List.forall_mem_cons] at ha ⊢
    obtain ⟨hb,ha,hb'⟩ := ha
    exact ⟨hb.mul hb,⟨⟨ia ha,hb'⟩,ha,ib hb'⟩,hb',hb'⟩

def field (v : List MExpr) (p : Point w.length) : Point w.length :=
  (1,fun i => (v.getD i.val (.nat 0)).eval (env p))

theorem path_along {v : List MExpr} {p : Point w.length} (hv : v.length = w.length)
    (had : a.Defined (env p)) : PathD (field (w := w) v)
    (fun p => a.eval (env p)) (fun p => (along v a).eval (env p)) p := by
  let x (t : ℝ) := env (p + t • field v p)
  have hx : x 0 = env p := by simp [x]
  unfold PathD
  change HasDerivAt (fun t => a.eval (x t)) ((along v a).eval (env p)) 0
  rw [← hx]
  apply along_deriv _ (hx.symm ▸ had)
  intro i
  rw [hx]
  cases i with
  | zero =>
    simpa [x,env,field,MExpr.eval] using (hasDerivAt_id' (0:ℝ)).const_add p.1
  | succ i =>
    by_cases hi : i < w.length
    · simpa [x,env,field,hi,List.getD_eq_getElem?_getD] using
        ((hasDerivAt_id' (0:ℝ)).mul_const ((v.getD i (.nat 0)).eval (env p))).const_add (p.2 ⟨i,hi⟩)
    · have hle : v.length ≤ i := hv.trans_le (not_lt.mp hi)
      simp [x,env,field,hi,List.getElem?_eq_none hle,MExpr.eval]
      exact hasDerivAt_const _ _

theorem TameExpr.along_tame {v : List MExpr} (ha : TameExpr a w) (hv : TameList v w)
    (hl : v.length = w.length) (hd : ∀ᶠ p in tube w.get, a.Defined (env p)) :
    TameExpr (along v a) w := by
  apply TameExpr.of_val_den _ (along_den hv ha.den)
  have hfld (i : Fin w.length) : TermTame (v.getD i.val (.nat 0)) w :=
    (hv _ (contains_getD _ (by rw [hl]; exact i.isLt))).val
  unfold TermTame at hfld
  choose k hk using hfld
  obtain ⟨m,hm⟩ := ha.val
  let n := max m (Finset.univ.sup k)
  have hfst : Tame w.get n (fun p => (field (w := w) v p).1) := by
    simpa [field] using! TameWithin.rat (S := Set.univ) (h := n) (c := w.get) 1
  have hsnd (i : Fin w.length) : Tame w.get n (fun p => (field (w := w) v p).2 i) :=
    (hk i).mono Set.Subset.rfl ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans (le_max_right _ _))
  refine ⟨n,(hm.total (v := field (w := w) v) (le_max_left ..) hfst hsnd).congr ?_⟩
  filter_upwards [hd,hm.path (field v)] with p hp he
  exact HasDerivAt.unique he (path_along hl hp)

private theorem truncate_velocity {n : ℕ} (hn : dim s ≤ n) (ha : a ∈ velocity s) :
    truncate n a = a := by
  induction s with
  | nil => simp [velocity] at ha
  | cons g s ih =>
    rw [dim] at hn
    have hn' : dim s ≤ n := by omega
    rw [velocity] at ha
    rcases List.mem_append.mp ha with h|h
    · exact ih hn' h
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    generalize along (velocity s) b = x
    induction x with
    | var i =>
      by_cases hi : i ≤ dim s
      · simp [truncate,hi,hi.trans hn']
      · simp [truncate,hi]
    | _ => simp only [truncate, *]

variable {chk : TubeChecks}

theorem lastVelocity_tame (hv : TameList (velocity s) w) (hg : TameList g w)
    (hw : Admissible s w) (hd : AtPoint w (regularOn g)) :
    TameList (lastVelocity s g) w := by
  intro a h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  apply (hg _ hb).along_tame hv (by rw [hw.length,velocity_length])
  filter_upwards [hd] with p hp
  rw [← point_env]
  exact hp _ hb

theorem PrefixGood.velocity_tame (h : PrefixGood chk s w) (ha : Admissible s w) :
    TameList (velocity s) w := by
  induction s generalizing w with
  | nil => simp [TameList,velocity]
  | cons g s ih =>
    obtain ⟨u,v,rfl,_,hu,_,_,_,hb⟩ := ha
    rw [PrefixGood,List.take_left' hu.length] at h
    have hv := ih h.2.2 hu
    have hl := lastVelocity_tame hv h.2.1 hu hb.domain
    intro a ha
    rw [velocity] at ha
    rcases List.mem_append.mp ha with hm|hm
    · have h' := (hv _ hm).trunc hu.length v
      rw [truncate_velocity le_rfl hm] at h'
      exact h'
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact (hl _ (List.mem_map_of_mem hb)).trunc hu.length v

theorem Block.guard_complete {v : Vec g.length} {i sign : ℕ} {ε : QCode} {p : List QCode}
    {U : RBox} (h : Block s g w i sign v) (hw : Admissible s w)
    (hgen : PrefixGood chk s w) (hgood : chk.Good w) (hg : TameList g w)
    (he : 0 < val ε) (hp : dist v (center g.length p) < val ε / 2) (hu : inBox w U) :
    ∃ W, inBox w W ∧ chk.ok (guard s g i sign p ε U W) := by
  let V := lastVelocity s g
  let μ := clock V i sign
  have hv := hgen.velocity_tame hw
  have hV := lastVelocity_tame hv hg hw h.domain
  have ht : TameExpr μ w := by
    have hi := hV _ (contains_getD (i := i) (.nat 0)
      (by rw [lastVelocity_length]; exact h.index))
    rw [List.getD_eq_getElem?_getD] at hi
    unfold μ clock
    split
    · exact hi
    · exact (TameExpr.nat 0).sub hi
  have hn : ∀ᶠ x in tube w.get, μ.eval (env x) ≠ 0 := by
    filter_upwards [positive_time w.get,h.lower] with x hx hl
    rw [point_env] at hl
    exact (lt_trans (by positivity : 0 < 1/x.1) hl).ne'
  apply chk.complete w hgood _ _ _ U hu (h.joint hw he hp) hg
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · exact ht.sub ((TameExpr.nat _).div .time ((positive_time w.get).mono fun _ h => h.ne'))
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    have ha := (hV _ (contains_getD (.nat 0) (List.mem_range.mp hj))).div ht hn
    have hd := ha.sub (TameExpr.rational (p.getD j (natQ 0)))
    exact ((TameExpr.rational ε).mul (TameExpr.rational ε)).sub (hd.mul hd)
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hv _ hb).div ht hn

end Scalar.Tail
