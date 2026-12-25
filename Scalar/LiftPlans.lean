import Scalar.LiftCompiler

/-!
# Enumerating every representative

Every leaf carries a list of integer shifts. A binary operation retains
the unused shifts of its left child. A sine gate takes the first remaining
shift. Thus an extra shift for a sine gate can be supplied at a leaf of
its own operand, independently of all other gates.
-/

namespace Scalar.Tail.Insertion.Program
open MExpr Primrec Expr.Compiler Tail.Search Denumerable

abbrev Output := ℕ × ℕ × List Word

def merge (i : ℕ) (x y : Output) : Output :=
  (bin i x.1 y.1,bin i x.2.1 y.2.1,x.2.2)

def program (v : List ℕ) : Ops Output where
  num n := (Nat.pair 0 n.unpair.1,Nat.pair 0 n.unpair.1,ofNat (List Word) n.unpair.2)
  arg n := (Expr.var.code,Expr.var.code,ofNat (List Word) n)
  add := merge 2
  sub := merge 3
  mul := merge 4
  div := merge 5
  sin x := (Nat.pair 6 x.1,waveCode v x.2.2.headI x.2.1,x.2.2.tail)
  exp x := (Nat.pair 7 x.1,Nat.pair 7 x.2.1,x.2.2)

theorem merge_pr (i : ℕ) : Primrec₂ (merge i) :=
  ((bin_pr i).comp (fst.comp fst) (fst.comp snd)).pair
    (((bin_pr i).comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
      (snd.comp (snd.comp fst)))

theorem program_uniform : Ops.Uniform program := by
  have hh : Primrec fun x : List ℕ × Output => x.2.2.2 := snd.comp (snd.comp snd)
  have hx : Primrec fun x : List ℕ × Output => x.2.2.1 := fst.comp (snd.comp snd)
  have hn : Primrec fun x : List ℕ × ℕ => Nat.pair 0 x.2.unpair.1 :=
    (tag_pr 0).comp (fst.comp (unpair.comp snd))
  exact ⟨hn.pair (hn.pair ((Primrec.ofNat (List Word)).comp (snd.comp (unpair.comp snd)))),
    (const _).pair ((const _).pair ((Primrec.ofNat (List Word)).comp snd)),
    (merge_pr 2).comp (fst.comp snd) (snd.comp snd),
    (merge_pr 3).comp (fst.comp snd) (snd.comp snd),
    (merge_pr 4).comp (fst.comp snd) (snd.comp snd),
    (merge_pr 5).comp (fst.comp snd) (snd.comp snd),
    ((tag_pr 6).comp (fst.comp snd)).pair
      ((wave_pr fst (list_headI.comp hh) hx).pair (list_tail.comp hh)),
    ((tag_pr 7).comp (fst.comp snd)).pair (((tag_pr 7).comp hx).pair hh)⟩

def run (s : Raw) (n : ℕ) := (program (nodes s)).run n

theorem run_pr : Primrec₂ run :=
  (Ops.uniform_run program_uniform).comp (nodes_pr.comp fst) snd

theorem run_sound (s : System) (n : ℕ) :
    ∃ (a : Expr) (x : MExpr), Rep s a x ∧
      (run (sysCode s) n).1 = a.code ∧ (run (sysCode s) n).2.1 = x.code := by
  unfold run
  rw [nodes_spec]
  apply Ops.run_closed (program (codes (phases s))) (fun y => ∃ (a : Expr) (x : MExpr),
    Rep s a x ∧ y.1 = a.code ∧ y.2.1 = x.code)
  · exact ⟨_,_,.nat 0,rfl,rfl⟩
  · exact fun i => ⟨_,_,.nat i.unpair.1,rfl,rfl⟩
  · exact fun _ => ⟨_,_,.var,rfl,rfl⟩
  · rintro x y ⟨a,u,ha,h₁,h₂⟩ ⟨b,v,hb,h₃,h₄⟩
    exact ⟨_,_,.add ha hb,congrArg₂ (bin 2) h₁ h₃,congrArg₂ (bin 2) h₂ h₄⟩
  · rintro x y ⟨a,u,ha,h₁,h₂⟩ ⟨b,v,hb,h₃,h₄⟩
    exact ⟨_,_,.sub ha hb,congrArg₂ (bin 3) h₁ h₃,congrArg₂ (bin 3) h₂ h₄⟩
  · rintro x y ⟨a,u,ha,h₁,h₂⟩ ⟨b,v,hb,h₃,h₄⟩
    exact ⟨_,_,.mul ha hb,congrArg₂ (bin 4) h₁ h₃,congrArg₂ (bin 4) h₂ h₄⟩
  · rintro x y ⟨a,u,ha,h₁,h₂⟩ ⟨b,v,hb,h₃,h₄⟩
    exact ⟨_,_,.div ha hb,congrArg₂ (bin 5) h₁ h₃,congrArg₂ (bin 5) h₂ h₄⟩
  · rintro x ⟨a,u,ha,h₁,h₂⟩
    exact ⟨_,_,.sin x.2.2.headI ha,congrArg (Nat.pair 6) h₁,
      (congrArg (waveCode (codes (phases s)) x.2.2.headI) h₂).trans (wave_spec ..)⟩
  · rintro x ⟨a,u,ha,h₁,h₂⟩
    exact ⟨_,_,.exp ha,congrArg (Nat.pair 7) h₁,congrArg (Nat.pair 7) h₂⟩

private theorem fold_complete {s : System} {a : Expr} {x : MExpr} (h : Rep s a x)
    (l : List Word) :
    ∃ p : MExpr, fold (program (codes (phases s))) p = (a.code,x.code,l) := by
  induction h generalizing l with
  | nat n =>
    refine ⟨.nat (Nat.pair n (Encodable.encode l)),?_⟩
    simp only [fold,program,Nat.unpair_pair,ofNat_encode,Expr.code,MExpr.code]
  | var =>
    refine ⟨.var (Encodable.encode l),?_⟩
    simp only [fold,program,ofNat_encode,Expr.code,MExpr.code]
  | add _ _ ia ib =>
    obtain ⟨p,hp⟩ := ia l
    obtain ⟨q,hq⟩ := ib []
    exact ⟨.add p q,by rw [fold,hp,hq]; rfl⟩
  | sub _ _ ia ib =>
    obtain ⟨p,hp⟩ := ia l
    obtain ⟨q,hq⟩ := ib []
    exact ⟨.sub p q,by rw [fold,hp,hq]; rfl⟩
  | mul _ _ ia ib =>
    obtain ⟨p,hp⟩ := ia l
    obtain ⟨q,hq⟩ := ib []
    exact ⟨.mul p q,by rw [fold,hp,hq]; rfl⟩
  | div _ _ ia ib =>
    obtain ⟨p,hp⟩ := ia l
    obtain ⟨q,hq⟩ := ib []
    exact ⟨.div p q,by rw [fold,hp,hq]; rfl⟩
  | exp _ ia =>
    obtain ⟨p,hp⟩ := ia l
    exact ⟨.exp p,by rw [fold,hp]; rfl⟩
  | sin k _ ia =>
    obtain ⟨p,hp⟩ := ia (k::l)
    refine ⟨.sin p,?_⟩
    rw [fold,hp]
    exact congrArg (fun y => (_,y,l)) (wave_spec s k _)

theorem run_complete {s : System} {a : Expr} {x : MExpr} (h : Rep s a x) :
    ∃ n, run (sysCode s) n = (a.code,x.code,[]) := by
  obtain ⟨p,hp⟩ := fold_complete h []
  exact ⟨p.code,by rw [run,nodes_spec,Ops.run_code,hp]⟩

end Scalar.Tail.Insertion.Program
