import Scalar.AnalyticCompare
import Scalar.AnalyticLeading

/-!
# Recognizing an analytic extension

We first work with right germs of real expressions, with arbitrary
finite value at zero. Multiplication by the variable and transfer of a
regular identity will recover the prescribed value zero on both sides.
-/
noncomputable section
namespace Scalar.Recognition

open Filter Scalar.Right Set
open scoped Topology

def Finite (a : Expr) := ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ a.eval =ᶠ[U] f

theorem finite_iff {a : Expr} (ha : a.Regular) :
    Finite a ↔ Reg (j (elt ha)) := by
  constructor
  · rintro ⟨f,hf,he⟩
    have h := (Complex.ofRealCLM.analyticAt _).comp hf
    refine ⟨_,_,h,rfl,congrArg j (germ_eq.mpr ?_)⟩
    filter_upwards [he] with x hx
    exact congrArg Complex.ofReal hx.symm
  · rintro ⟨_,f,hf,_,he⟩
    refine ⟨_,(Complex.reCLM.analyticAt _).comp hf,?_⟩
    have ht := (germ_eq (hf := smooth hf) (hg := smooth_eval ha)).mp (j_injective he)
    filter_upwards [ht] with x hx
    simp [hx]

theorem pair_iff {a b : Expr} (ha : a.Regular) (hb : b.Regular) :
    Reg (j (elt ha + elt hb * I)) ↔ Finite a ∧ Finite b := by
  constructor
  · rintro ⟨_,f,hf,_,he⟩
    have ht := (germ_eq (hf := smooth hf)
      (hg := (smooth_eval ha).add ((smooth_eval hb).mul (Smooth.const Complex.I)))).mp
      (j_injective he)
    refine ⟨⟨_,(Complex.reCLM.analyticAt _).comp hf,?_⟩,
      ⟨_,(Complex.imCLM.analyticAt _).comp hf,?_⟩⟩
    · filter_upwards [ht] with x hx
      simp [hx]
    · filter_upwards [ht] with x hx
      simp [hx]
  · rintro ⟨h,g⟩
    rw [map_add,map_mul]
    exact ((finite_iff ha).mp h).add (((finite_iff hb).mp g).mul ⟨_,At.const _⟩)

theorem diff_regular {a b : Expr} (ha : a.Regular) (hb : b.Regular) : (a.sub b).Regular :=
  fun x hx ↦ ⟨ha x hx,hb x hx⟩

theorem diff_elt {a b : Expr} (ha : a.Regular) (hb : b.Regular) :
    elt (diff_regular ha hb) = elt ha - elt hb := by
  apply j_injective
  rw [elt_sub ha hb,map_sub]

theorem real_pair {a b c d : Expr} (ha : a.Regular) (hb : b.Regular)
    (hc : c.Regular) (hd : d.Regular) :
    Reg (j (elt ha + elt hb * I - (elt hc + elt hd * I))) ↔
    Finite (a.sub c) ∧ Finite (b.sub d) := by
  rw [← pair_iff (diff_regular ha hc) (diff_regular hb hd),
    diff_elt ha hc,diff_elt hb hd]
  rw [sub_mul,add_sub_add_comm]

variable {a : Expr}

theorem admissible_domain (ha : a.Admissible) : ∀ᶠ x in P, a.Defined x := by
  induction ha with
  | nat n | var => exact .of_forall fun _ ↦ trivial
  | sin _ _ h | exp _ _ h => exact h
  | add _ _ h g | sub _ _ h g | mul _ _ h g => exact h.and g
  | div _ _ hn h g => exact h.and (g.and hn)

theorem transfer (sc : Schanuel) {b : Expr} (ha : a.Regular)
    (hb : b.Admissible) (he : a.eval =ᶠ[U] b.eval) : a.eval =ᶠ[P] b.eval := by
  have hd := admissible_domain hb
  have ht := (eventually_nhdsWithin_iff.mp he).eventually_nhds
  obtain ⟨x,hx,hx',h⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (((hd.filter_mono (nhdsGT_le_nhdsNE _))).and (ht.filter_mono nhdsWithin_le_nhds))).exists
  have hd' : (a.sub b).Defined x := ⟨ha x (show 0 < x from hx).ne',hx'⟩
  have hz : ∀ᶠ y in 𝓝 x, (a.sub b).eval y = 0 := by
    filter_upwards [h,isOpen_Ioi.mem_nhds hx] with y hy hy'
    exact sub_eq_zero.mpr (hy hy')
  filter_upwards [hd,self_mem_nhdsWithin] with y hy hy'
  exact sub_eq_zero.mp (sc.transport hd' ⟨ha y hy',hy⟩ hz).self_of_nhds

theorem Finite.two_sided (sc : Schanuel) (ha : a.Regular) (h : Finite a) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ a.eval =ᶠ[P] f := by
  obtain ⟨f,hf,he⟩ := h
  have hg := (Complex.ofRealCLM.analyticAt _).comp hf
  have hge : analytic _ hg = j (elt ha) := by
    apply congrArg j
    apply germ_eq.mpr
    filter_upwards [he] with x hx
    exact congrArg Complex.ofReal hx.symm
  have hm := (show Reg (j (elt ha)) from ⟨_,_,hg,rfl,hge⟩).mem
  have hB := eliminate B_le_M exp_mem_B I_mem_B X_mem_B ha hm
  have hr := (form_of_regular (hf := hg) (hge.symm ▸ hB)).1
  obtain ⟨b,hb,he'⟩ := hr
  have he' : f =ᶠ[P] b.eval := he'
  exact ⟨f,hf,(transfer sc ha hb (he.trans (he'.filter_mono
    (nhdsGT_le_nhdsNE _)))).trans he'.symm⟩

end Scalar.Recognition
