import Scalar.LiftWave

/-!
# Lifting an arbitrary elementary expression

The induction maintains regularity at division gates and tameness at sine
gates. An earlier operand can be transported through the phase refinements
made while processing a later operand.
-/

namespace Scalar.Tail.Insertion

open Asymptotic Filter

inductive Prepared (s : System) (w : List ℝ) : Expr → MExpr → Prop
  | nat (n : ℕ) : Prepared s w (.nat n) (.nat n)
  | var : Prepared s w .var (.var 0)
  | add {a b x y} : Prepared s w a x → Prepared s w b y → Prepared s w (.add a b) (.add x y)
  | sub {a b x y} : Prepared s w a x → Prepared s w b y → Prepared s w (.sub a b) (.sub x y)
  | mul {a b x y} : Prepared s w a x → Prepared s w b y → Prepared s w (.mul a b) (.mul x y)
  | div {a b x y} : Prepared s w a x → Prepared s w b y →
      (∀ᶠ p in tube w.get, value y p ≠ 0) → Prepared s w (.div a b) (.div x y)
  | exp {a x} : Prepared s w a x → Prepared s w (.exp a) (.exp x)
  | sin {a x} (l : Word) : Prepared s w a x → TermTame (wave s l x) w →
      Prepared s w (.sin a) (wave s l x)

variable {chk : TubeChecks} {s r : System} {w z : List ℝ}
    {a b : Expr} {x y : MExpr}

theorem Prepared.rep (h : Prepared s w a x) : Rep s a x := by
  induction h with
  | nat => exact .nat _
  | var => exact .var
  | add _ _ ia ib => exact .add ia ib
  | sub _ _ ia ib => exact .sub ia ib
  | mul _ _ ia ib => exact .mul ia ib
  | div _ _ _ ia ib => exact .div ia ib
  | exp _ ia => exact .exp ia
  | sin l _ _ ia => exact .sin l ia

theorem Prepared.nice (h : Prepared s w a x) (hv : Valid chk s w) : Nice w x := by
  induction h with
  | nat => exact .nat _ _
  | var => exact .time _
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib
  | div _ _ hn ia ib => exact ia.div ib hn
  | exp _ ia => exact ia.exp
  | sin l _ ht ia => exact hv.nice_wave l ia ht

theorem Prepared.transfer (h : Prepared s w a x) (hs : Admissible s w) (M : Map s w r z) :
    ∃ y, Prepared r z a y ∧ value x ∘ M.pull =ᶠ[tube z.get] value y := by
  induction h with
  | nat => exact ⟨_,.nat _,EventuallyEq.rfl⟩
  | var => exact ⟨_,.var,EventuallyEq.rfl⟩
  | add _ _ ia ib =>
    obtain ⟨_,ha,he⟩ := ia
    obtain ⟨_,hb,hf⟩ := ib
    exact ⟨_,.add ha hb,he.add hf⟩
  | sub _ _ ia ib =>
    obtain ⟨_,ha,he⟩ := ia
    obtain ⟨_,hb,hf⟩ := ib
    exact ⟨_,.sub ha hb,he.sub hf⟩
  | mul _ _ ia ib =>
    obtain ⟨_,ha,he⟩ := ia
    obtain ⟨_,hb,hf⟩ := ib
    exact ⟨_,.mul ha hb,he.mul hf⟩
  | div _ _ hn ia ib =>
    obtain ⟨_,ha,he⟩ := ia
    obtain ⟨_,hb,hf⟩ := ib
    refine ⟨_,.div ha hb ?_,he.div hf⟩
    filter_upwards [M.tends.eventually hn,hf] with p hp hq
    exact hq ▸ hp
  | exp _ ia =>
    obtain ⟨_,ha,he⟩ := ia
    exact ⟨_,.exp ha,he.fun_comp Real.exp⟩
  | sin l _ ht ia =>
    obtain ⟨_,ha,he⟩ := ia
    obtain ⟨k,hk,hw⟩ := M.wave_pull hs l he ht
    exact ⟨_,.sin k ha hk,hw⟩

namespace Engine

variable {E : Engine chk}

def CanLift (E : Engine chk) (a : Expr) : Prop :=
  ∀ s w, E.sound s w →
    ∃ r z, E.sound r z ∧ Nonempty (Map s w r z) ∧ ∃ x, Prepared r z a x

private theorem pair (ha : E.CanLift a) (hb : E.CanLift b) (hs : E.sound s w) :
    ∃ r z, E.sound r z ∧ Nonempty (Map s w r z) ∧
      ∃ x y, Prepared r z a x ∧ Prepared r z b y := by
  obtain ⟨r,u,hr,⟨M⟩,x,hx⟩ := ha s w hs
  obtain ⟨t,z,ht,⟨N⟩,y,hy⟩ := hb r u hr
  obtain ⟨x',hx',_⟩ := hx.transfer (E.valid _ _ hr).adm N
  exact ⟨t,z,ht,⟨M.trans N⟩,x',y,hx',hy⟩

theorem prepare (E : Engine chk) (a : Expr) (ha : ∀ᶠ t in atTop, a.Defined t) : E.CanLift a := by
  induction a with
  | nat n => exact fun s w hs => ⟨s,w,hs,⟨Map.refl ..⟩,_,.nat n⟩
  | var => exact fun s w hs => ⟨s,w,hs,⟨Map.refl ..⟩,_,.var⟩
  | add a b ia ib | sub a b ia ib | mul a b ia ib =>
    intro s w hs
    obtain ⟨r,z,hr,hm,x,y,hx,hy⟩ :=
      pair (ia (ha.mono fun _ h => h.1)) (ib (ha.mono fun _ h => h.2)) hs
    first
      | exact ⟨r,z,hr,hm,_,.add hx hy⟩
      | exact ⟨r,z,hr,hm,_,.sub hx hy⟩
      | exact ⟨r,z,hr,hm,_,.mul hx hy⟩
  | div a b ia ib =>
    intro s w hs
    obtain ⟨r,z,hr,hm,x,y,hx,hy⟩ :=
      pair (ia (ha.mono fun _ h => h.1)) (ib (ha.mono fun _ h => h.2.1)) hs
    have hv := E.valid _ _ hr
    exact ⟨r,z,hr,hm,_,.div hx hy (hv.nonzero hy.rep (hy.nice hv) (ha.mono fun _ h => h.2.2))⟩
  | exp a ia =>
    intro s w hs
    obtain ⟨r,z,hr,hm,x,hx⟩ := ia ha s w hs
    exact ⟨r,z,hr,hm,_,.exp hx⟩
  | sin a ia =>
    intro s w hs
    obtain ⟨r,z,hr,⟨M⟩,x,hx⟩ := ia ha s w hs
    have hv := E.valid _ _ hr
    obtain ⟨t,u,ht,N,hc⟩ := E.insert r z hr x (hx.nice hv)
    obtain ⟨y,hy,he⟩ := hx.transfer hv.adm N
    have hcy : Comb t u (value y) := by
      obtain ⟨k,C,hb⟩ := hc
      refine ⟨k,C,?_⟩
      filter_upwards [hb,he] with p hp hq
      rw [← hq]
      exact hp
    have hv' := E.valid _ _ ht
    obtain ⟨l,hl⟩ := hcy.wave_tame hv' (hy.nice hv')
    exact ⟨t,u,ht,⟨M.trans N⟩,_,.sin l hy hl⟩

theorem representative (E : Engine chk) (a : Expr) (ha : ∀ᶠ t in atTop, a.Defined t) :
    ∃ s w x, Valid chk s w ∧ Rep s a x ∧ Nice w x := by
  obtain ⟨s,w,hs,_,x,hx⟩ := E.prepare a ha [] [] E.empty
  exact ⟨s,w,x,E.valid _ _ hs,hx.rep,hx.nice (E.valid _ _ hs)⟩

end Engine
end Scalar.Tail.Insertion
