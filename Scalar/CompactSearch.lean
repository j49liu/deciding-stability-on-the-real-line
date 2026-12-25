import Scalar.Germ
import Scalar.CompactVerifier

/-!
# Enumeration of finite vanishing certificates

The candidate is a list of real expression codes. The algorithm constructs
the identity and the inequality, then checks a finite computation of the
germ algorithm and a rational isolating interval.
-/

namespace Scalar.Certificate

open Expr.Compiler Nat.Partrec.Code

private def sqCode (p : Pair) : ℕ :=
  let a := Expr.Compiler.normalize p.1
  let b := Expr.Compiler.normalize p.2
  bin 2 (bin 4 a a) (bin 4 b b)

private def errCode (p : Row) : ℕ :=
  let a := Expr.Compiler.normalize p.1.1
  let b := Expr.Compiler.normalize p.1.2
  let c := Expr.Compiler.normalize p.2.1
  let d := Expr.Compiler.normalize p.2.2
  let r := bin 3 (bin 3 (bin 4 (Nat.pair 7 a) (cosCode b)) (Expr.nat 1).code) a
  let s := bin 3 (bin 4 (Nat.pair 7 a) (Nat.pair 6 b)) b
  bin 3 (bin 4 c r) (bin 4 d s)

private def costCode (p : Row) := bin 2 (sqCode p.1) (sqCode p.2)
private def totalCode (f : Row → ℕ) (l : Table) :=
  l.foldr (fun p s => bin 2 (f p) s) (Expr.nat 0).code

abbrev Args := (ℕ × ℕ) × ℕ × Table

private def identityCode (a : Args) : ℕ :=
  let (⟨F,G⟩,u,l) := a
  bin 3 (bin 2 (bin 4 F F) (totalCode (fun p => sqCode p.1) l))
    (bin 2 (bin 4 (Expr.Compiler.normalize u) G) (totalCode errCode l))

private def guardCode (a : Args) : ℕ :=
  bin 2 (bin 3 (Expr.nat 1).code (totalCode costCode a.2.2))
    (bin 4 (Expr.nat 0).code (identityCode a))

private theorem sq_code (p : Pair) : sqCode p = (sq p).code := by
  simp only [sq,read,Expr.code,code_decode]
  rfl

private theorem err_code (p : Row) : errCode p = (err p).code := by
  simp only [err,read,Expr.cosTerm,Expr.code,code_decode]
  rfl

private theorem cost_code (p : Row) : costCode p = (cost p).code := by
  rw [costCode,sq_code,sq_code]
  rfl

private theorem total_code {f : Row → ℕ} {g : Row → Expr}
    (h : ∀ p, f p = (g p).code) (l : Table) : totalCode f l = (total g l).code := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change bin 2 (f p) (totalCode f l) = _
    rw [h,ih]
    rfl

private theorem identity_code (F G : Expr) (u : ℕ) (l : Table) :
    identityCode ((F.code,G.code),u,l) = (identity F G u l).code := by
  have hs := total_code (f := fun p => sqCode p.1) (g := fun p => sq p.1)
    (fun p => sq_code p.1) l
  simp only [identityCode,hs,total_code err_code,identity,Expr.code,code_decode]
  rfl

private theorem guard_code (F G : Expr) (u : ℕ) (l : Table) :
    guardCode ((F.code,G.code),u,l) = (guard F G u l).code := by
  simp only [guardCode,total_code cost_code,identity_code]
  rfl

private theorem sq_pr : Primrec sqCode := by
  have a := normalize_pr.comp (Primrec.fst (α := ℕ) (β := ℕ))
  have b := normalize_pr.comp (Primrec.snd (α := ℕ) (β := ℕ))
  exact (bin_pr 2).comp ((bin_pr 4).comp a a) ((bin_pr 4).comp b b)

private theorem err_pr : Primrec errCode := by
  have l : Primrec (fun p : Row => p.1) := .fst
  have h : Primrec (fun p : Row => p.2) := .snd
  have a := normalize_pr.comp (Primrec.fst.comp l)
  have b := normalize_pr.comp (Primrec.snd.comp l)
  have c := normalize_pr.comp (Primrec.fst.comp h)
  have d := normalize_pr.comp (Primrec.snd.comp h)
  have e := (tag_pr 7).comp a
  have r := (bin_pr 3).comp ((bin_pr 3).comp ((bin_pr 4).comp e (cos_pr.comp b))
    (.const (Expr.nat 1).code)) a
  have s := (bin_pr 3).comp ((bin_pr 4).comp e ((tag_pr 6).comp b)) b
  exact (bin_pr 3).comp ((bin_pr 4).comp c r) ((bin_pr 4).comp d s)

private theorem cost_pr : Primrec costCode :=
  (bin_pr 2).comp (sq_pr.comp .fst) (sq_pr.comp .snd)

private theorem total_pr {f : Row → ℕ} (hf : Primrec f) : Primrec (totalCode f) := by
  let h (_ : Table) (p : Row × ℕ) := bin 2 (f p.1) p.2
  have hh : Primrec₂ h :=
    ((bin_pr 2).comp (hf.comp (Primrec.fst.comp .snd)) (Primrec.snd.comp .snd)).to₂
  exact Primrec.list_foldr .id (.const _) hh

private theorem identity_pr : Primrec identityCode := by
  have a : Primrec (fun p : Args => p.1.1) := Primrec.fst.comp .fst
  have b : Primrec (fun p : Args => p.1.2) := Primrec.snd.comp .fst
  have c : Primrec (fun p : Args => Expr.Compiler.normalize p.2.1) := normalize_pr.comp (Primrec.fst.comp .snd)
  have d : Primrec (fun p : Args => p.2.2) := Primrec.snd.comp .snd
  exact (bin_pr 3).comp
    ((bin_pr 2).comp ((bin_pr 4).comp a a) ((total_pr (sq_pr.comp .fst)).comp d))
    ((bin_pr 2).comp ((bin_pr 4).comp c b) ((total_pr err_pr).comp d))

private theorem guard_pr : Primrec guardCode :=
  (bin_pr 2).comp
    ((bin_pr 3).comp (.const (Expr.nat 1).code)
      ((total_pr cost_pr).comp (Primrec.snd.comp .snd)))
    ((bin_pr 4).comp (.const (Expr.nat 0).code) identity_pr)

abbrev Witness := (ℕ × Table) × Bracket.Data × ℕ

private abbrev Packed := (ℕ × ℕ × Bracket.Data) × (ℕ × ℕ)

private def pack (p : (ℕ × ℕ) × Witness) : Packed :=
  let t := (p.1,p.2.1)
  ((p.1.2,guardCode t,p.2.2.1),(p.2.2.2,identityCode t))

private theorem pack_pr : Primrec pack := by
  have a : Primrec (fun p : (ℕ × ℕ) × Witness => p.1) := .fst
  have b : Primrec (fun p : (ℕ × ℕ) × Witness => p.2) := .snd
  have t := a.pair (Primrec.fst.comp b)
  have d := Primrec.fst.comp (Primrec.snd.comp b)
  have n := Primrec.snd.comp (Primrec.snd.comp b)
  exact ((Primrec.snd.comp a).pair ((guard_pr.comp t).pair d)).pair (n.pair (identity_pr.comp t))

private def core (c : Nat.Partrec.Code) (p : Packed) :=
  Bracket.Good p.1.1 p.1.2.1 p.1.2.2 ∧ evaln p.2.1 c p.2.2 = some 1

private theorem core_pr (c : Nat.Partrec.Code) : PrimrecPred (core c) := by
  have he : Primrec (fun p : Packed => evaln p.2.1 c p.2.2) :=
    (primrec_evaln.comp (((Primrec.fst.comp .snd).pair (.const c)).pair
      (Primrec.snd.comp .snd))).of_eq (fun _ => rfl)
  exact (Bracket.good_pr.comp .fst).and (Primrec.eq.comp he (.const (some 1)))

def Test (c : Nat.Partrec.Code) (a : ℕ × ℕ) (w : Witness) : Prop := core c (pack (a,w))

theorem test_pr (c : Nat.Partrec.Code) : PrimrecRel (Test c) :=
  (core_pr c).comp pack_pr

theorem witnesses_re (c : Nat.Partrec.Code) : REPred (fun a => ∃ w, Test c a w) := by
  let P (a : ℕ × ℕ) (n : ℕ) := Test c a (Denumerable.ofNat Witness n)
  have hp : PrimrecRel P := (test_pr c).comp .fst ((Primrec.ofNat Witness).comp .snd)
  apply (exists_re (P := P) hp.computablePred).of_eq
  intro a
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,h⟩
  · rintro ⟨w,hw⟩
    exact ⟨Encodable.encode w,by simpa only [P,Denumerable.ofNat_encode] using hw⟩

end Scalar.Certificate

namespace Scalar

open Certificate Nat.Partrec.Code Filter
open scoped Topology

theorem ImplicitCertificates.simpleImplicitZeros (h : ImplicitCertificates)
    (sc : Schanuel) : SimpleImplicitZeros := by
  obtain ⟨c,hc⟩ := sc.germ
  refine ⟨_,witnesses_re c,fun F G hf hg => ?_⟩
  constructor
  · rintro ⟨⟨⟨u,l⟩,p,k⟩,hw⟩
    simp only [Test,core,pack,guard_code,identity_code] at hw
    obtain ⟨x,hg',hd,hv,hp⟩ := hw.1.sound hg
    have hi := evaln_sound (Option.mem_def.mpr hw.2)
    obtain ⟨b,hb,he⟩ := hc (identity F G u l) x hv.2.2
    exact ⟨x,hg',hd,sound hg' hp (he.mp (Part.mem_unique hb hi))⟩
  · rintro ⟨x,hz,hd,hf'⟩
    obtain ⟨u,l,hv,hp,he⟩ := complete (h F G hf hg x hz hd hf') (hf x) (hg x)
    obtain ⟨p,hp⟩ := Bracket.good_of_root hg hz hd hv hp
    obtain ⟨b,hb,hi⟩ := hc (identity F G u l) x hv.2.2
    obtain ⟨k,hk⟩ := evaln_complete.mp hb
    refine ⟨((u,l),p,k),?_⟩
    simp only [Test,core,pack,guard_code,identity_code]
    exact ⟨hp,(Option.mem_def.mp hk).trans (congrArg some (hi.mpr he))⟩

theorem ImplicitCertificates.compactFailures (h : ImplicitCertificates)
    (sc : Schanuel) : CompactFailures := (h.simpleImplicitZeros sc).compactFailures

end Scalar
