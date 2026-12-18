import DotsCrossKApex
import DotsCP22Assembled

/-! Supply the original assembled modularity theorem without a new input. -/
namespace DotsLift.CrossPrime.Triad

theorem unjam {α β:ℚ} (P:Packet α β) : ¬P.jammed :=
  P.no_jam OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled

theorem stiff_achieved : DotsLift.CrossX.StiffRule := tiny_gate.mpr unjam

#print axioms unjam
#print axioms stiff_achieved
end DotsLift.CrossPrime.Triad
