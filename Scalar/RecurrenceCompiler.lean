import Scalar.RecurrenceCertificate
import Scalar.RecurrenceFold
import Scalar.CompactDerivative

/-! # Compiling the chain rule and the tube guards -/

namespace Scalar.Tail.Search

open MExpr Expr.Compiler Numeric Primrec

def codes (L : List MExpr) := L.map MExpr.code

private theorem getD_codes (L : List MExpr) (i : ℕ) :
    (codes L).getD i (MExpr.nat 0).code = (L.getD i (.nat 0)).code := by
  simp only [codes,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases L[i]? <;> rfl

private def truncOps (n : ℕ) : Ops ℕ :=
  ⟨Nat.pair 0,fun i => if i ≤ n then Nat.pair 1 i else (MExpr.nat 0).code,
    bin 2,bin 3,bin 4,bin 5,Nat.pair 6,Nat.pair 7⟩

private theorem truncUniform : Ops.Uniform truncOps :=
  ⟨(tag_pr 0).comp snd,Primrec.ite (nat_le.comp snd fst) ((tag_pr 1).comp snd) (const _),
    (bin_pr 2).comp (fst.comp snd) (snd.comp snd),
    (bin_pr 3).comp (fst.comp snd) (snd.comp snd),
    (bin_pr 4).comp (fst.comp snd) (snd.comp snd),
    (bin_pr 5).comp (fst.comp snd) (snd.comp snd),
    (tag_pr 6).comp snd,(tag_pr 7).comp snd⟩

def truncCode (n x : ℕ) := (truncOps n).run x

theorem truncCode_pr : Primrec₂ truncCode := Ops.uniform_run truncUniform

theorem truncCode_spec (n : ℕ) (a : MExpr) : truncCode n a.code = (truncate n a).code := by
  rw [truncCode, Ops.run_code]
  induction a with
  | var i => by_cases h : i ≤ n <;> simp [fold,truncOps,truncate,h,code]
  | _ => simp only [fold, *]; rfl

private def alongOps (v : List ℕ) : Ops (ℕ × ℕ) :=
  ⟨fun k => ((MExpr.nat k).code, (MExpr.nat 0).code),
    fun i => (Nat.pair 1 i, ((MExpr.nat 1).code :: v).getD i (MExpr.nat 0).code),
    fun a b => (bin 2 a.1 b.1, bin 2 a.2 b.2),
    fun a b => (bin 3 a.1 b.1, bin 3 a.2 b.2),
    fun a b => (bin 4 a.1 b.1, bin 2 (bin 4 a.2 b.1) (bin 4 a.1 b.2)),
    fun a b => (bin 5 a.1 b.1, bin 5 (bin 3 (bin 4 a.2 b.1) (bin 4 a.1 b.2)) (bin 4 b.1 b.1)),
    fun a => (Nat.pair 6 a.1,bin 4 (cosCode a.1) a.2),
    fun a => (Nat.pair 7 a.1,bin 4 (Nat.pair 7 a.1) a.2)⟩

private theorem alongUniform : Ops.Uniform alongOps := by
  let σ := (ℕ × ℕ) × (ℕ × ℕ)
  have a : Primrec (fun x : σ => x.1.1) := Primrec.fst.comp .fst
  have b : Primrec (fun x : σ => x.2.1) := Primrec.fst.comp .snd
  have a' : Primrec (fun x : σ => x.1.2) := Primrec.snd.comp .fst
  have b' : Primrec (fun x : σ => x.2.2) := Primrec.snd.comp .snd
  have ab := (bin_pr 4).comp a' b
  have ba := (bin_pr 4).comp a b'
  exact ⟨((tag_pr 0).comp snd).pair (const _),
    ((tag_pr 1).comp snd).pair ((list_getD (MExpr.nat 0).code).comp
      (list_cons.comp (const (MExpr.nat 1).code) fst) snd),
    (((bin_pr 2).comp a b).pair ((bin_pr 2).comp a' b')).comp .snd,
    (((bin_pr 3).comp a b).pair ((bin_pr 3).comp a' b')).comp .snd,
    (((bin_pr 4).comp a b).pair ((bin_pr 2).comp ab ba)).comp .snd,
    (((bin_pr 5).comp a b).pair ((bin_pr 5).comp ((bin_pr 3).comp ab ba)
      ((bin_pr 4).comp b b))).comp .snd,
    (((tag_pr 6).comp fst).pair ((bin_pr 4).comp (cos_pr.comp fst) snd)).comp .snd,
    (((tag_pr 7).comp fst).pair ((bin_pr 4).comp ((tag_pr 7).comp fst) snd)).comp .snd⟩

def alongCode (v : List ℕ) (x : ℕ) : ℕ := ((alongOps v).run x).2

theorem alongCode_pr : Primrec₂ alongCode := snd.comp ((Ops.uniform_run alongUniform).comp fst snd)

theorem alongCode_spec (v : List MExpr) (a : MExpr) :
    alongCode (codes v) a.code = (along v a).code := by
  have hh : fold (alongOps (codes v)) a = (a.code,(along v a).code) := by
    induction a with
    | var i =>
      exact congrArg (fun x => (Nat.pair 1 i,x)) (getD_codes (.nat 1 :: v) i)
    | _ => simp only [fold, *]; rfl
  simp only [alongCode,Ops.run_code,hh]

def latest (v g : List ℕ) := g.map (alongCode v)
def extend (v g : List ℕ) := v ++ (latest v g).map (truncCode v.length)

theorem latest_pr : Primrec₂ latest :=
  list_map snd (alongCode_pr.comp (fst.comp fst) snd).to₂

theorem extend_pr : Primrec₂ extend :=
  list_append.comp fst (list_map (latest_pr.comp fst snd)
    (truncCode_pr.comp (list_length.comp (fst.comp fst)) snd).to₂)

theorem latest_spec (s : System) (g : List MExpr) :
    latest (codes (velocity s)) (codes g) = codes (lastVelocity s g) := by
  unfold latest
  rw [show codes g = g.map MExpr.code from rfl,List.map_map]
  unfold codes lastVelocity
  rw [List.map_map]
  exact congrArg (fun f => g.map f) (funext (alongCode_spec (velocity s)))

theorem extend_spec (s : System) (g : List MExpr) :
    extend (codes (velocity s)) (codes g) = codes (velocity (g::s)) := by
  rw [extend,latest_spec]
  simp [codes,velocity,lastVelocity,velocity_length,Function.comp_def,truncCode_spec]


private def clockCode (V : List ℕ) (c : ℕ × ℕ) : ℕ :=
  let a := V.getD c.1 (MExpr.nat 0).code
  if c.2 = 0 then a else bin 3 (MExpr.nat 0).code a

private theorem clockCode_pr : Primrec₂ clockCode := by
  have ha : Primrec fun x : List ℕ × ℕ × ℕ => x.1.getD x.2.1 (MExpr.nat 0).code :=
    (list_getD _).comp fst (fst.comp snd)
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const 0)) ha
    ((bin_pr 3).comp (const _) ha)

private theorem clockCode_spec (V : List MExpr) (c : ℕ × ℕ) :
    clockCode (codes V) c = (clock V c.1 c.2).code := by
  unfold clockCode clock
  rw [getD_codes,List.getD_eq_getElem?_getD]
  split <;> rfl

private theorem rational_pr : Primrec (fun q => (rational q).code) :=
  (bin_pr 5).comp ((bin_pr 3).comp ((tag_pr 0).comp fst) ((tag_pr 0).comp (fst.comp snd)))
    ((tag_pr 0).comp (succ.comp (snd.comp snd)))

private def posCodes (V : List ℕ) (μ : ℕ) (p : List QCode) (ε : QCode) :=
  bin 3 μ (MExpr.div (.nat 1) (.var 0)).code ::
    (List.range V.length).map fun j =>
      let a := V.getD j (MExpr.nat 0).code
      let x := bin 3 (bin 5 a μ) (rational (p.getD j (natQ 0))).code
      bin 3 (bin 4 (rational ε).code (rational ε).code) (bin 4 x x)

private theorem posCodes_spec (V : List MExpr) (μ : MExpr) (p : List QCode) (ε : QCode) :
    posCodes (codes V) μ.code p ε = codes (posList V μ p ε) := by
  have he : (codes V).length = V.length := List.length_map _
  rw [posCodes,he]
  simp only [getD_codes]
  simp only [codes,posList,List.map_cons,List.map_map,MExpr.code,bin,Function.comp_def]

variable {α : Type} [Primcodable α]

private theorem posCodes_pr {V : α → List ℕ} {μ : α → ℕ} {p : α → List QCode} {ε : α → QCode}
    (hv : Primrec V) (hm : Primrec μ) (hp : Primrec p) (he : Primrec ε) :
    Primrec fun a => posCodes (V a) (μ a) (p a) (ε a) := by
  have h₀ := (bin_pr 3).comp hm (const (MExpr.div (.nat 1) (.var 0)).code)
  have ha := (list_getD (MExpr.nat 0).code).comp (hv.comp fst) snd
  have hr := rational_pr.comp ((list_getD (natQ 0)).comp (hp.comp fst) snd)
  have hx := (bin_pr 3).comp ((bin_pr 5).comp ha (hm.comp fst)) hr
  have hε := rational_pr.comp he
  have hsq := (bin_pr 4).comp hε hε
  exact list_cons.comp h₀ (list_map (list_range.comp (list_length.comp hv))
    ((bin_pr 3).comp (hsq.comp fst) ((bin_pr 4).comp hx hx)).to₂)

private def driftCodes (v : List ℕ) (μ : ℕ) := v.map fun a => bin 5 a μ

private theorem driftCodes_pr : Primrec₂ driftCodes :=
  list_map fst ((bin_pr 5).comp snd (snd.comp fst)).to₂

private theorem driftCodes_spec (v : List MExpr) (μ : MExpr) :
    driftCodes (codes v) μ.code = codes (smallList v μ) := by
  simp only [driftCodes,codes,smallList,List.map_map]
  rfl

abbrev Input := List ℕ × List ℕ × RBox × Params

def rawGuard (x : Input) : GuardCode :=
  let a := x.2.2.2
  let V := latest x.1 x.2.1
  let μ := clockCode V a.2.1
  (x.2.1,posCodes V μ a.2.2.1 a.2.2.2.2.1,driftCodes x.1 μ,a.1.1,x.2.2.1)

theorem rawGuard_pr : Primrec rawGuard := by
  have h : Primrec fun x : Input => x.2.2.2 := snd.comp (snd.comp snd)
  have hg : Primrec fun x : Input => x.2.1 := fst.comp snd
  have hV := latest_pr.comp fst hg
  have hm := clockCode_pr.comp hV (fst.comp (snd.comp h))
  have hp := snd.comp (snd.comp h)
  have he := snd.comp (snd.comp hp)
  have hpos := posCodes_pr hV hm (fst.comp hp) (fst.comp he)
  have hd := driftCodes_pr.comp fst hm
  exact hg.pair (hpos.pair (hd.pair
    ((fst.comp (fst.comp h)).pair (fst.comp (snd.comp snd)))))

theorem rawGuard_spec (s : System) (g : List MExpr) (W : RBox) (a : Params) :
    rawGuard (codes (velocity s),codes g,W,a) =
      guard s g a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2.2.1 a.1.1 W := by
  simp only [rawGuard,latest_spec,clockCode_spec,posCodes_spec,driftCodes_spec]
  rfl

end Scalar.Tail.Search
