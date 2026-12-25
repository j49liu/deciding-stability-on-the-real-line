import Scalar.RelationSystem
import Scalar.Nullspace
import Scalar.AnalyticRadius

/-!
# Computing a basis of rational relations between closed complex terms

Each complex term is a pair of real expressions. We evaluate at zero
so the representation also allows terms with a dummy variable.
The output consists of integer vectors forming a basis over ℚ.
-/
noncomputable section
namespace Scalar.Relations
open Scalar.Germ Nat.Partrec Primrec

theorem table_pr : Primrec table :=
  (fst.comp (common_pr.comp (list_map .id (fst.comp snd).to₂))).pair
    (fst.comp (common_pr.comp (list_map .id (snd.comp snd).to₂)))

theorem check_pr (c : Code) : PrimrecRel (check c) :=
  (Primrec.eq.comp (ready_primrec (const c) snd
    (list_flatten.comp (fst.comp (table_pr.comp fst)))) (const true)).and
  (Primrec.eq.comp (ready_primrec (const c) snd
    (list_flatten.comp (snd.comp (table_pr.comp fst)))) (const true))

theorem system_pr (c : Code) : Primrec₂ (system c) :=
  (list_append.comp ((rows_pr c).comp snd (fst.comp (table_pr.comp fst)))
    ((rows_pr c).comp snd (snd.comp (table_pr.comp fst)))).to₂

def BasisOutput (l : Input) (B : Mat) : Prop :=
  (∀ r ∈ B, r.length = l.length) ∧
  LinearIndependent ℚ (fun i : Fin B.length => vec l.length (B.get i)) ∧
    ∀ q, q ∈ Submodule.span ℚ (Set.range (fun i : Fin B.length => vec l.length (B.get i))) ↔
      relation l q

def Procedure : Prop :=
  ∃ f : Data →. Mat, Partrec f ∧ ∀ l, defined l → ∃ B ∈ f (codes l), BasisOutput l B

end Scalar.Relations

namespace Scalar
open Relations

theorem Schanuel.rational_relations (sc : Schanuel) : Relations.Procedure := by
  obtain ⟨c,hc⟩ := at_zero sc
  obtain ⟨T,hT,hfind⟩ := Numeric.find_witness (check_pr c)
  obtain ⟨f,hf,hkernel⟩ := kernel
  have h : Computable₂ (fun (l : Data) t => f (l.length,system c l t)) :=
    (hf.comp (((Primrec.list_length.comp Primrec.fst).pair (system_pr c)).to_comp)).to₂
  refine ⟨_,hT.map h,fun l hl => ?_⟩
  obtain ⟨t,ht,he⟩ := hfind _ (available hc hl)
  obtain ⟨hr,heq⟩ := system_ok sc hc hl he
  refine ⟨_,(Part.mem_map_iff _).mpr ⟨t,ht,rfl⟩,?_⟩
  have hlen : (codes l).length = l.length := by simp [codes]
  rw [hlen]
  obtain ⟨h1,h2,h3⟩ := hkernel _ _ hr
  exact ⟨h1,h2,fun q => (h3 q).trans (heq q)⟩

end Scalar
