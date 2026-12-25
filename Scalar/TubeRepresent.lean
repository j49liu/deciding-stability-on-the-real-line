import Scalar.TubeScale
import Scalar.TubeEnclose

/-!
# Clearing all rational powers in a finite derivation

The divisibility filter packages a common multiple for a finite family.
A semantic tame term of height h has ordinary representatives after every
such change of time. Every new denominator also has height at most h.
-/

noncomputable section
namespace Scalar.Tail.Tubes
open Filter Asymptotic
open scoped Topology

def multiples : Filter ℕ where
  sets := {s | ∃ m : ℕ, 0 < m ∧ ∀ n, 0 < n → m ∣ n → n ∈ s}
  univ_sets := ⟨1,one_pos,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro x y ⟨m,hm,h⟩ hxy
    exact ⟨m,hm,fun n hn hd => hxy (h n hn hd)⟩
  inter_sets := by
    rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
    exact ⟨m*n,mul_pos hm hn,fun k hk hd =>
      ⟨hx k hk (dvd_trans (dvd_mul_right _ _) hd),hy k hk (dvd_trans (dvd_mul_left _ _) hd)⟩⟩

instance : multiples.NeBot := by
  rw [Filter.neBot_iff]
  intro h
  have he : (∅ : Set ℕ) ∈ multiples := h.symm ▸ (show (∅ : Set ℕ) ∈ (⊥ : Filter ℕ) from trivial)
  obtain ⟨m,hm,h'⟩ := he
  exact h' m hm dvd_rfl

theorem multiples_pos : ∀ᶠ m in multiples, 0 < m := ⟨1,one_pos,fun _ h _ => h⟩
theorem multiple_den (q : ℚ) : ∀ᶠ m in multiples, q.den ∣ m := ⟨_,q.den_pos,fun _ _ h => h⟩

variable {d h m : ℕ} {c : Ang d} {A B : Term d} {S : Set (Term d)}
  {a b : MExpr}

theorem retime_tame (hm : 0 < m) (ha : TameWithin c S h A) : Tame c h (A ∘ retime m) := by
  induction ha with
  | rat q => exact .rat _
  | power q =>
    refine (TameWithin.power (m*q)).congr ?_
    filter_upwards [positive_time c] with p hp
    simp [retime,Real.rpow_natCast_mul hp.le]
  | sinAngle i => exact .sinAngle i
  | cosAngle i => exact .cosAngle i
  | add _ _ ia ib => exact ia.add ib
  | sub _ _ ia ib => exact ia.sub ib
  | mul _ _ ia ib => exact ia.mul ib
  | div _ _ hn ia ib => exact ia.div ib ((retime_tends hm).eventually hn)
  | sin _ hb ia => exact ia.sin ⟨_,(retime_tends hm).eventually hb.choose_spec⟩
  | cos _ hb ia => exact ia.cos ⟨_,(retime_tends hm).eventually hb.choose_spec⟩
  | exp _ _ ia => exact ia.exp (Set.mem_univ _)
  | congr _ he ia => exact ia.congr ((retime_tends hm).eventually he)

def Written (c : Ang d) (h : ℕ) (A : Term d) :=
  ∃ a : MExpr, value a =ᶠ[tube c] A ∧ Domain c a ∧ ∀ b ∈ denoms a, Tame c h (value b)

theorem tame_nat (c : Ang d) (h n : ℕ) : Tame c h (value (.nat n)) := by
  simpa [MExpr.eval,value] using! TameWithin.rat (c := c) (S := Set.univ) (h := h) n

theorem Written.zero (c : Ang d) (h : ℕ) : Written c h 0 :=
  ⟨.nat 0,.of_forall fun _ => by simp [value,MExpr.eval],
    .of_forall fun _ => trivial,by simp [denoms]⟩

theorem Written.rat (c : Ang d) (h : ℕ) (q : ℚ) : Written c h (fun _ => q) := by
  refine ⟨rational (rationalCode q),.of_forall fun p => by simp [value],
    .of_forall fun _ => rational_defined ..,?_⟩
  simp [rational,denoms,tame_nat]

theorem denoms_tpow (m : ℕ) : denoms (tpow m) = [] := by
  unfold tpow
  induction m <;> simp [denoms, *]

theorem Written.power (q : ℚ) (hm : q.den ∣ m) :
    Written c h ((fun p : Point d => p.1 ^ (q:ℝ)) ∘ retime m) := by
  obtain ⟨i,j,hq⟩ := rational_power hm
  refine ⟨.div (tpow i) (tpow j),?_,?_,?_⟩
  · filter_upwards [positive_time c] with p hp
    have hq' := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at hq'
    simp [retime,value,MExpr.eval,tpow_eval,env,← Real.rpow_natCast_mul hp.le,
      hq',Real.rpow_sub hp]
  · filter_upwards [positive_time c] with p hp
    exact ⟨tpow_defined ..,tpow_defined ..,by rw [tpow_eval]; exact pow_ne_zero _ hp.ne'⟩
  · simp only [denoms,denoms_tpow,List.append_nil,List.forall_mem_singleton]
    exact (TameWithin.power j).congr (.of_forall fun p => by simp [value,tpow_eval,env])

theorem Written.add (ha : Written c h A) (hb : Written c h B) : Written c h (A+B) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  obtain ⟨b,eb,db,gb⟩ := hb
  exact ⟨.add a b,ea.add eb,da.and db,List.forall_mem_append.mpr ⟨ga,gb⟩⟩

theorem Written.sub (ha : Written c h A) (hb : Written c h B) : Written c h (A-B) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  obtain ⟨b,eb,db,gb⟩ := hb
  exact ⟨.sub a b,ea.sub eb,da.and db,List.forall_mem_append.mpr ⟨ga,gb⟩⟩

theorem Written.mul (ha : Written c h A) (hb : Written c h B) : Written c h (A*B) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  obtain ⟨b,eb,db,gb⟩ := hb
  exact ⟨.mul a b,ea.mul eb,da.and db,List.forall_mem_append.mpr ⟨ga,gb⟩⟩

theorem Written.div (ha : Written c h A) (hb : Written c h B) (ht : Tame c h B)
    (hn : ∀ᶠ p in tube c, B p ≠ 0) : Written c h (A/B) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  obtain ⟨b,eb,db,gb⟩ := hb
  refine ⟨.div a b,ea.div eb,?_,List.forall_mem_cons.mpr
    ⟨ht.congr eb.symm,List.forall_mem_append.mpr ⟨ga,gb⟩⟩⟩
  filter_upwards [da,db,eb,hn] with p hp hp' he hn'
  exact ⟨hp,hp',fun hz => hn' (he.symm.trans hz)⟩

theorem Written.sin (ha : Written c h A) : Written c h (fun p => Real.sin (A p)) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  exact ⟨.sin a,ea.fun_comp _,da,ga⟩

theorem Written.cos (ha : Written c h A) : Written c h (fun p => Real.cos (A p)) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  refine ⟨cosGate a,?_,?_,?_⟩
  · filter_upwards [ea] with p hp
    simp [value,cosGate_eval,← hp]
  · filter_upwards [da] with p hp
    simp [cosGate,MExpr.Defined,MExpr.eval,hp]
  · simp only [cosGate,denoms,List.forall_mem_append,List.forall_mem_cons]
    simpa [tame_nat] using ga

theorem Written.exp (ha : Written c h A) : Written c (h+1) (fun p => Real.exp (A p)) := by
  obtain ⟨a,ea,da,ga⟩ := ha
  exact ⟨.exp a,ea.fun_comp _,da,fun b hb => (ga b hb).mono Set.Subset.rfl (Nat.le_succ _)⟩

theorem Written.congr (ha : Written c h A) (he : A =ᶠ[tube c] B) : Written c h B := by
  obtain ⟨a,ea,da,ga⟩ := ha
  exact ⟨a,ea.trans he,da,ga⟩

theorem write_tame (ha : TameWithin c S h A) :
    ∀ᶠ m in multiples, Written c h (A ∘ retime m) := by
  induction ha with
  | rat q => exact .of_forall fun _ => Written.rat c _ q
  | power q => exact (multiple_den q).mono fun _ hm => Written.power q hm
  | sinAngle i =>
    refine .of_forall fun m => ⟨.sin (.var (i.val+1)),?_,.of_forall fun _ => trivial,by simp [denoms]⟩
    exact .of_forall fun p => by simp [value,MExpr.eval,retime,env]
  | cosAngle i =>
    refine .of_forall fun m => Written.cos (A := fun p => p.2 i)
      ⟨.var (i.val+1),?_,.of_forall fun _ => trivial,by simp [denoms]⟩
    exact .of_forall fun p => by simp [value,MExpr.eval,env]
  | add _ _ ia ib => exact (ia.and ib).mono fun _ h => h.1.add h.2
  | sub _ _ ia ib => exact (ia.and ib).mono fun _ h => h.1.sub h.2
  | mul _ _ ia ib => exact (ia.and ib).mono fun _ h => h.1.mul h.2
  | div _ hb hn ia ib =>
    filter_upwards [ia,ib,multiples_pos] with m ha hb' hm
    exact ha.div hb' (retime_tame hm hb) ((retime_tends hm).eventually hn)
  | sin _ _ ia => exact ia.mono fun _ h => h.sin
  | cos _ _ ia => exact ia.mono fun _ h => h.cos
  | exp _ _ ia => exact ia.mono fun _ h => h.exp
  | congr _ he ia =>
    filter_upwards [ia,multiples_pos] with m ha hm
    exact ha.congr ((retime_tends hm).eventually he)

end Scalar.Tail.Tubes
