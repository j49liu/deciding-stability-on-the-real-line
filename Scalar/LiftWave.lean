import Scalar.LiftDomain

/-! # Integer shifts at a sine gate and transport along phase refinements -/

noncomputable section
namespace Scalar.Tail.Insertion

open Asymptotic Filter Real

variable {chk : TubeChecks} {s r : System} {w z : List ℝ} {x y : MExpr} {n : ℕ}

theorem linear_eval (f : ℕ → MExpr) (l : Word) (p : Point n) :
    value (linear f l) p =
      (l.map (fun a => ((a.2.1:ℝ)-a.2.2)*value (f a.1) p)).sum := by
  induction l with
  | nil => simp [value,linear,MExpr.eval]
  | cons a l ih =>
    rcases a with ⟨i,m,k⟩
    rw [List.map_cons,List.sum_cons,← ih]
    rfl

theorem linear_sum (f : ℕ → MExpr) (k : Fin n → ℤ) :
    ∃ l : Word, ∀ p : Point n,
      value (linear f l) p = ∑ i : Fin n, (k i:ℝ) * value (f i) p := by
  refine ⟨List.ofFn (fun i => (i.val,(k i).toNat,(-(k i)).toNat)),fun p => ?_⟩
  rw [linear_eval,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have he := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg (k i))
  push_cast at he
  simp only [Function.comp_apply,he]

def Trig (w : List ℝ) (h : ℕ) (F : Term w.length) : Prop :=
  Tame w.get h (fun p => sin (F p)) ∧ Tame w.get h (fun p => cos (F p))

namespace Trig

variable {F G : Term w.length} {h : ℕ}

theorem add (hf : Trig w h F) (hg : Trig w h G) : Trig w h (F+G) := by
  simp only [Trig,Pi.add_apply,sin_add,cos_add]
  exact ⟨(hf.1.mul hg.2).add (hf.2.mul hg.1),(hf.2.mul hg.2).sub (hf.1.mul hg.1)⟩

theorem sub (hf : Trig w h F) (hg : Trig w h G) : Trig w h (F-G) := by
  simp only [Trig,Pi.sub_apply,sin_sub,cos_sub]
  exact ⟨(hf.1.mul hg.2).sub (hf.2.mul hg.1),(hf.2.mul hg.2).add (hf.1.mul hg.1)⟩

theorem zero : Trig w h 0 := ⟨TameWithin.zero.sin ⟨0,by simp⟩,TameWithin.zero.cos ⟨0,by simp⟩⟩

theorem multiple (i m : ℕ) : Trig w h (fun p => (m:ℝ) * value (angle i) p) := by
  by_cases hi : i < w.length
  · have hh := multiples w.get ⟨i,hi⟩ m
    simpa only [value,angle,MExpr.eval,env,dite_eq_left hi,Trig] using
      And.intro (hh.1.mono Set.Subset.rfl (Nat.zero_le h)) (hh.2.mono Set.Subset.rfl (Nat.zero_le h))
  · simpa [value,angle,MExpr.eval,env,hi] using! (zero (w := w) (h := h))

theorem angles (l : Word) : Trig w h (value (linear angle l)) := by
  induction l with
  | nil =>
    rw [show value (n := w.length) (linear angle []) = 0 from
      funext fun p => by simp [linear,value,MExpr.eval]]
    exact zero
  | cons a l ih =>
    rcases a with ⟨i,m,n⟩
    have he : value (n := w.length) (linear angle ((i,m,n)::l)) =
        (fun p => (m:ℝ) * value (angle i) p) - (fun p => (n:ℝ) * value (angle i) p) +
          value (linear angle l) := by
      funext p
      simp only [linear,value,MExpr.eval,sub_mul,Pi.sub_apply,Pi.add_apply]
    rw [he]
    exact ((multiple i m).sub (multiple i n)).add ih

end Trig

theorem Comb.wave_tame (hc : Comb s w (value x)) (h : Valid chk s w) (hx : Nice w x) :
    ∃ l : Word, TermTame (wave s l x) w := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨l,hl⟩ := linear_sum (node s) k
  let b := MExpr.sub x (linear (node s) l)
  obtain ⟨d,hd⟩ := (hx.sub (h.nice_linear l)).1.val
  have hb : Bounded w.get (value b) := by
    have he : value (n := w.length) b =
        fun p => value x p - ∑ i : Fin w.length, (k i:ℝ) * value (node s i) p := by
      funext p
      rw [← hl]
      rfl
    rwa [he]
  have ht : Trig w d (value b) := ⟨hd.sin hb,hd.cos hb⟩
  exact ⟨l,d,(ht.add (Trig.angles l)).1⟩

theorem Map.shift_entry (M : Map s w r z) (ha : Admissible s w) (i : ℕ) :
    ∃ j d : ℕ, ∀ᶠ p in tube z.get,
      Insertion.value (node s i) (M.pull p) = d * Insertion.value (node r j) p ∧
      Insertion.value (Insertion.angle i) (M.pull p) = d * Insertion.value (Insertion.angle j) p := by
  by_cases hi : i < w.length
  · let k : Fin w.length := ⟨i,hi⟩
    refine ⟨(M.index k).val,(M.degree k).val,?_⟩
    filter_upwards [M.phase k] with p hp
    exact ⟨hp,by simp [Insertion.value,Insertion.angle,MExpr.eval,env,pull,hi,k]⟩
  · have he : (phases s).length ≤ i := by
      rw [phases_length,← ha.length]
      exact not_lt.mp hi
    refine ⟨0,0,Eventually.of_forall fun p => ?_⟩
    simp [Insertion.value,node,Insertion.angle,MExpr.eval,env,hi,List.getD_eq_getElem?_getD,
      List.getElem?_eq_none he]


theorem Map.linear_pull (M : Map s w r z) (ha : Admissible s w) (l : Word) :
    ∃ k : Word, ∀ᶠ p in tube z.get,
      Insertion.value (linear (node s) l) (M.pull p) = Insertion.value (linear (node r) k) p ∧
      Insertion.value (linear Insertion.angle l) (M.pull p) = Insertion.value (linear Insertion.angle k) p := by
  induction l with
  | nil => exact ⟨[],Eventually.of_forall fun _ => ⟨rfl,rfl⟩⟩
  | cons a l ih =>
    rcases a with ⟨i,m,n⟩
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,d,hd⟩ := M.shift_entry ha i
    refine ⟨(j,m*d,n*d)::k,?_⟩
    filter_upwards [hk,hd] with p hp hq
    simp only [Insertion.value] at hp hq
    simp only [Insertion.value,linear,MExpr.eval,hp.1,hp.2,hq.1,hq.2,Nat.cast_mul]
    constructor <;> ring

theorem Map.wave_pull (M : Map s w r z) (ha : Admissible s w) (l : Word)
    (he : Insertion.value x ∘ M.pull =ᶠ[tube z.get] Insertion.value y) (ht : TermTame (wave s l x) w) :
    ∃ k : Word, TermTame (wave r k y) z ∧
      Insertion.value (wave s l x) ∘ M.pull =ᶠ[tube z.get] Insertion.value (wave r k y) := by
  obtain ⟨k,hk⟩ := M.linear_pull ha l
  have hw : Insertion.value (wave s l x) ∘ M.pull =ᶠ[tube z.get] Insertion.value (wave r k y) := by
    filter_upwards [he,hk] with p hp hq
    simp only [Function.comp_apply,Insertion.value] at hp hq
    simp only [Function.comp_apply,Insertion.value,wave,MExpr.eval,hp,hq.1,hq.2]
  obtain ⟨d,hd⟩ := ht
  exact ⟨k,⟨d,(M.tame hd).congr hw⟩,hw⟩

end Scalar.Tail.Insertion
