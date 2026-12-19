import ReciprocalSums.LevelStructures.CrossKApex
import ReciprocalSums.Modularity.Assembly

/-! Supply the original assembled modularity theorem without a new input. -/
namespace ReciprocalSums.CrossPrime.Triad

theorem unjam {α β:ℚ} (P:Packet α β) : ¬P.jammed :=
  P.no_jam OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled

theorem stiff_achieved : ReciprocalSums.CrossX.StiffRule := tiny_gate.mpr unjam

end ReciprocalSums.CrossPrime.Triad
