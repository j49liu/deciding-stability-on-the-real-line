import Scalar.TubeIdentity

/-!
# Ramification and exponential scales

A finite certificate may replace time by a positive integral power.
The inverse change of time is cofinal, so signs, regularity,
convergence to zero, and a power lower bound all descend.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

variable {d : ℕ} {c : Ang d} {a b : MExpr} {A B : Term d} {m n : ℕ}

def retime (m : ℕ) (p : Point d) : Point d := (p.1 ^ m,p.2)

theorem retime_mul (m n : ℕ) (p : Point d) :
    retime m (retime n p) = retime (m*n) p := by
  simp [retime,mul_comm m,pow_mul]

@[simp] theorem retime_one : retime (d := d) 1 = id := by
  ext p <;> simp [retime]

theorem retime_tends (hm : 0 < m) : Tendsto (retime m) (tube c) (tube c) :=
  ((tendsto_pow_atTop hm.ne').comp tendsto_fst).prodMk tendsto_snd

theorem revtime (hm : 0 < m) {P : Point d → Prop} :
    (∀ᶠ p in tube c, P (retime m p)) ↔ ∀ᶠ p in tube c, P p := by
  refine ⟨fun h => ?_,(retime_tends hm).eventually⟩
  let f (p : Point d) : Point d := (p.1 ^ (m:ℝ)⁻¹,p.2)
  have ht : Tendsto f (tube c) (tube c) :=
    ((tendsto_rpow_atTop (by positivity : 0 < (m:ℝ)⁻¹)).comp tendsto_fst).prodMk tendsto_snd
  filter_upwards [ht.eventually h,positive_time c] with p hp hp'
  simpa only [f,retime,Real.rpow_inv_natCast_pow hp'.le hm.ne',Prod.mk.eta] using hp

theorem grows_iff (h : A =ᶠ[tube c] B) : Grows c A ↔ Grows c B := by
  unfold Grows
  refine exists_congr fun C => exists_congr fun η =>
    and_congr_right fun _ => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [h] with p hp
  rw [hp]

theorem grows_retime (hm : 0 < m) : Grows c (A ∘ retime m) ↔ Grows c A := by
  constructor
  · rintro ⟨C,η,hC,hη,h⟩
    refine ⟨C,η / m,hC,by positivity,(revtime hm).mp ?_⟩
    filter_upwards [h,positive_time c] with p hp hp'
    simp only [Function.comp_apply,retime] at hp ⊢
    rw [← Real.rpow_natCast_mul hp'.le,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    exact hp
  · rintro ⟨C,η,hC,hη,h⟩
    refine ⟨C,m * η,hC,by positivity,?_⟩
    filter_upwards [(retime_tends hm).eventually h,positive_time c] with p hp hp'
    rw [Real.rpow_natCast_mul hp'.le]
    exact hp

theorem rescale_env (m : ℕ) (p : Point d) :
    (fun i => (revar m i).eval (env p)) = env (retime m p) := by
  ext i; cases i <;> simp [revar,tpow_eval,MExpr.eval,env,retime]

theorem rescale_defined (a : MExpr) (m : ℕ) (p : Point d) :
    (rescale m a).Defined (env p) ↔ a.Defined (env (retime m p)) := by
  have hu (i : ℕ) : (revar m i).Defined (env p) := by
    unfold revar
    split
    · exact tpow_defined ..
    · trivial
  rw [rescale,replace_defined a hu,rescale_env]

@[simp] theorem rescale_value (m : ℕ) (a : MExpr) :
    value (d := d) (rescale m a) = value a ∘ retime m := by
  ext p
  simp [rescale,value,replace_eval,rescale_env]

theorem rescale_domain (hm : 0 < m) : Domain c (rescale m a) ↔ Domain c a := by
  simp only [Domain,rescale_defined]
  exact revtime hm (P := fun p => a.Defined (env p))

theorem monomial_domain (m n : ℕ) (h : Domain c a) : Domain c (monomial m n a) := by
  filter_upwards [positive_time c,h] with p hp hd
  exact ⟨⟨tpow_defined _ _,tpow_defined _ _,by
    rw [tpow_eval]
    exact pow_ne_zero _ hp.ne'⟩,hd⟩

theorem monomial_value (m n : ℕ) (a : MExpr) :
    value (d := d) (monomial m n a) =ᶠ[tube c] scale (m-n) (value a) := by
  filter_upwards [positive_time c] with p hp
  simp [monomial,value,MExpr.eval,tpow_eval,env,scale,Real.rpow_sub hp]

theorem shifted_power {m : ℕ} {q : ℚ} :
    scale q A ∘ retime m =ᶠ[tube c] scale (m*q) (A ∘ retime m) := by
  filter_upwards [positive_time c] with p hp
  simp [scale,retime,Real.rpow_natCast_mul hp.le]

theorem rational_power {q : ℚ} (hm : q.den ∣ m) :
    ∃ i j : ℕ, (m:ℚ) * q = i - j := by
  obtain ⟨r,rfl⟩ := hm
  let k := (r:ℤ) * q.num
  refine ⟨k.toNat,(-k).toNat,?_⟩
  have h := congrArg (Int.cast : ℤ → ℚ) (Int.toNat_sub_toNat_neg k)
  push_cast at h
  rw [h]
  simp only [k,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rw [mul_comm (q.den:ℚ),mul_assoc,Rat.den_mul_eq_num]

theorem scale_pos (c : Ang d) (q : ℚ) (A : Term d) : ∀ᶠ p in tube c, 0 < scale q A p := by
  filter_upwards [positive_time c] with p hp
  exact mul_pos (Real.rpow_pos_of_pos hp _) (Real.exp_pos _)

theorem scale_large {q : ℚ} (hh : A = 0 ∧ 0 < q ∨ Grows c A) :
    Grows c (scale q A) := by
  rcases hh with ⟨rfl,hq⟩|⟨C,η,hC,hη,h⟩
  · exact ⟨1,q,one_pos,by exact_mod_cast hq,.of_forall fun p => by simp [scale]⟩
  have hl := ((isLittleO_log_rpow_atTop hη).const_mul_left (1-(q : ℝ))).bound hC
  refine ⟨1,1,one_pos,one_pos,?_⟩
  filter_upwards [positive_time c,h,
    (show Tendsto Prod.fst (tube c) atTop from tendsto_fst).eventually hl] with p hp hg hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp η)] at hu
  have h' := (le_abs_self _).trans (hu.trans hg)
  rw [one_mul,Real.rpow_one,scale,Real.rpow_def_of_pos hp,← Real.exp_add,
    ← Real.exp_log hp,Real.log_exp,Real.exp_le_exp]
  linarith

theorem scale_small {q : ℚ} (hh : A = 0 ∧ q < 0 ∨ Grows c (-A)) :
    Tendsto (scale q A) (tube c) (𝓝 0) := by
  have hh' : -A = 0 ∧ 0 < -q ∨ Grows c (-A) := by simpa using hh
  refine (scale_large hh').tendsto.inv_tendsto_atTop.congr' ?_
  filter_upwards [positive_time c] with p hp
  simp [scale,Real.rpow_neg hp.le,Real.exp_neg,mul_comm]

end Scalar.Tail.Tubes
