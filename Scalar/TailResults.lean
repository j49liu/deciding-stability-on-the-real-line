import Scalar.PhaseInsert
import Scalar.TubeSchanuel
import Scalar.TailConverse

/-! Section 7. No stabilization threshold or isolation radius is supplied. -/
namespace Scalar

open Tail

theorem Schanuel.eventual_sign (sc : Schanuel) : Solves Promise Positive :=
  Insertion.solve (Tubes.systemChecks sc) (Tubes.systemChecks_good sc)

theorem Schanuel.local_germ (sc : Schanuel) : GermDecision :=
  germ_decision sc.eventual_sign

theorem Schanuel.isolated_stability (sc : Schanuel) :
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LS a.field) ∧
    Solves (fun a => a.Valid ∧ Isolated a.field) (fun a => LAS a.field) :=
  isolated_decisions sc.eventual_sign

theorem Schanuel.flat_stability (sc : Schanuel) :
    Solves flatInput (fun a => LS a.field) ∧ Solves flatInput (fun a => LAS a.field) := by
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := sc.isolated_stability
  exact ⟨⟨c,fun a ha => hc a ⟨ha.1.1,ha.2⟩⟩,⟨d,fun a ha => hd a ⟨ha.1.1,ha.2⟩⟩⟩

end Scalar
