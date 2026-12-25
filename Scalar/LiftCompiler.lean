import Scalar.LiftSyntax

/-!
# Coding systems and integer shifts

Normalization maps every natural number to a valid expression code and
fixes every valid code. A list of lists of naturals thus suffices to
enumerate triangular systems without any promise on the enumerated data.
-/

namespace Scalar.Tail.Insertion.Program
open Primrec Expr.Compiler Tail.Search MExpr

private def identityOps : Ops ℕ :=
  ⟨Nat.pair 0,Nat.pair 1,bin 2,bin 3,bin 4,bin 5,Nat.pair 6,Nat.pair 7⟩

def normalizeCode := identityOps.run

theorem normalize_pr : Primrec normalizeCode := by
  have h : Ops.Uniform (fun _ : Unit => identityOps) :=
    ⟨(tag_pr 0).comp snd,(tag_pr 1).comp snd,
      (bin_pr 2).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 3).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 4).comp (fst.comp snd) (snd.comp snd),
      (bin_pr 5).comp (fst.comp snd) (snd.comp snd),
      (tag_pr 6).comp snd,(tag_pr 7).comp snd⟩
  exact (Ops.uniform_run h).comp (const ()) .id

theorem normalize_spec (a : MExpr) : normalizeCode a.code = a.code := by
  rw [normalizeCode,Ops.run_code]
  induction a <;> simp only [fold, *] <;> rfl

theorem normalize_valid (n : ℕ) : ∃ a : MExpr, normalizeCode n = a.code := by
  apply Ops.run_closed identityOps (fun x => ∃ a : MExpr, x = a.code)
  · exact ⟨.nat 0,rfl⟩
  · exact fun i => ⟨.nat i,rfl⟩
  · exact fun i => ⟨.var i,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.add a b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.sub a b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.mul a b,rfl⟩
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨.div a b,rfl⟩
  · rintro _ ⟨a,rfl⟩; exact ⟨.sin a,rfl⟩
  · rintro _ ⟨a,rfl⟩; exact ⟨.exp a,rfl⟩

abbrev Raw := List (List ℕ)
def clean (r : Raw) := r.map (List.map normalizeCode)

theorem clean_pr : Primrec clean :=
  list_map .id (list_map snd (normalize_pr.comp snd).to₂).to₂

theorem clean_spec (s : System) : clean (sysCode s) = sysCode s := by
  simp [clean,sysCode,Function.comp_def,normalize_spec]

theorem clean_valid (r : Raw) : ∃ s, clean r = sysCode s := by
  choose a h using normalize_valid
  refine ⟨r.map (List.map a),?_⟩
  simp [clean,sysCode,Function.comp_def,h]

def grow (g v : List ℕ) := v ++ g.map (truncCode v.length)
def nodes (r : Raw) := r.foldr grow []

theorem nodes_pr : Primrec nodes := by
  have hg : Primrec₂ grow := list_append.comp snd
    (list_map fst (truncCode_pr.comp (list_length.comp (snd.comp fst)) snd).to₂)
  have h : Primrec₂ (fun _ : Raw => fun p : List ℕ × List ℕ => grow p.1 p.2) :=
    hg.comp (fst.comp snd) (snd.comp snd)
  exact list_foldr .id (const []) h

theorem nodes_spec (s : System) : nodes (sysCode s) = codes (phases s) := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    change grow (codes g) (nodes (sysCode s)) = _
    rw [ih]
    simp [codes,grow,phases,phases_length,Function.comp_def,truncCode_spec]

def linearCode (f : ℕ → ℕ) (l : Word) :=
  l.foldr (fun u x => bin 2 (bin 4
    (bin 3 (Nat.pair 0 u.2.1) (Nat.pair 0 u.2.2)) (f u.1)) x) (MExpr.nat 0).code

theorem linear_spec (b : ℕ → MExpr) {f : ℕ → ℕ} (hf : ∀ i, f i = (b i).code) (l : Word) :
    linearCode f l = (linear b l).code := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rcases r with ⟨i,m,n⟩
    change bin 2 (bin 4 _ (f i)) (linearCode f l) = _
    rw [ih,hf]
    rfl

variable {α : Type} [Primcodable α]

theorem linear_pr {f : α → ℕ → ℕ} {l : α → Word} (hf : Primrec₂ f) (hl : Primrec l) :
    Primrec (fun x => linearCode (f x) (l x)) := by
  let F (x : α) (t : (ℕ × ℕ × ℕ) × ℕ) := bin 2 (bin 4
    (bin 3 (Nat.pair 0 t.1.2.1) (Nat.pair 0 t.1.2.2)) (f x t.1.1)) t.2
  have hh : Primrec fun a : α × (ℕ × ℕ × ℕ) × ℕ => a.2.1 := fst.comp snd
  have hm := (tag_pr 0).comp (fst.comp (snd.comp hh))
  have hn := (tag_pr 0).comp (snd.comp (snd.comp hh))
  have hF : Primrec₂ F := (bin_pr 2).comp
    ((bin_pr 4).comp ((bin_pr 3).comp hm hn) (hf.comp fst (fst.comp hh))) (snd.comp snd)
  exact list_foldr hl (const _) hF

def nodeCode (v : List ℕ) (i : ℕ) := v.getD i (MExpr.nat 0).code
def waveCode (v : List ℕ) (l : Word) (x : ℕ) :=
  Nat.pair 6 (bin 2 (bin 3 x (linearCode (nodeCode v) l))
    (linearCode (fun i => (angle i).code) l))

theorem wave_spec (s : System) (l : Word) (x : MExpr) :
    waveCode (codes (phases s)) l x.code = (wave s l x).code := by
  have he (i : ℕ) : nodeCode (codes (phases s)) i = (node s i).code := by
    simp only [nodeCode,codes,node,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases (phases s)[i]? <;> rfl
  rw [waveCode,linear_spec _ he,linear_spec angle (fun _ => rfl)]
  rfl

theorem wave_pr {v : α → List ℕ} {l : α → Word} {x : α → ℕ}
    (hv : Primrec v) (hl : Primrec l) (hx : Primrec x) :
    Primrec fun a => waveCode (v a) (l a) (x a) := by
  have hn : Primrec₂ (fun a i => nodeCode (v a) i) :=
    (list_getD _).comp (hv.comp fst) snd
  have ha : Primrec₂ (fun _ : α => fun i => (angle i).code) :=
    (tag_pr 1).comp (succ.comp snd)
  exact (tag_pr 6).comp ((bin_pr 2).comp
    ((bin_pr 3).comp hx (linear_pr hn hl)) (linear_pr ha hl))

end Scalar.Tail.Insertion.Program
