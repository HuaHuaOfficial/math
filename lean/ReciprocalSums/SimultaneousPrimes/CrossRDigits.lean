import ReciprocalSums.LevelStructures.CrossKUnfold
import ReciprocalSums.PrimeSelection.CrossPFrob
import ReciprocalSums.SimultaneousPrimes.CrossTwistRows
import ReciprocalSums.SimultaneousPrimes.CrossCompass

/-! A and C are fixed before the companion is selected. The latter is
the product of the original requested reading with the actual β root. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Selmer (Quad Cuts cuts_exists)
open ReciprocalSums.CrossX
open scoped Classical ReciprocalSums.EllipticCurves.Center.System
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Triad

structure Paired (α β p Y : ℚ) (a c : Govern.Mark) : Prop where
  first : Cuts α a.1
  second : Cuts (α*(α-β)) a.2
  third : Cuts (β*p) c.1
  fourth : Cuts (-(α-β)*Y) c.2
  posA : Govern.Positive a
  posC : Govern.Positive c
  actual : EveryChart α β (β*p) (-(α-β)*Y)

variable {α β p Y : ℚ} {a c : Govern.Mark}

theorem two_readings (hb : 0<β) (hlt : β<α) (hp : 0<p) (hy : Y<0)
    (hv : EveryChart α β p Y) :
    ∃ a c : Govern.Mark, Paired α β p Y a c := by
  have ha := hb.trans hlt
  have h₂ := mul_pos ha (sub_pos.mpr hlt)
  have h₃ := mul_pos hb hp
  have h₄ := mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.mpr hlt)) hy
  obtain ⟨ξ,hξ⟩ := cuts_exists ha.ne'
  obtain ⟨η,hη⟩ := cuts_exists h₂.ne'
  obtain ⟨ζ,hζ⟩ := cuts_exists h₃.ne'
  obtain ⟨δ,hδ⟩ := cuts_exists h₄.ne'
  refine ⟨(ξ,η),(ζ,δ),hξ,hη,hζ,hδ,⟨⟨_,ha,hξ⟩,⟨_,h₂,hη⟩⟩,⟨⟨_,h₃,hζ⟩,⟨_,h₄,hδ⟩⟩,?_⟩
  exact (EveryChart.torsionB ha.ne' hb.ne' hlt.ne').mul hv ha.ne' hb.ne' hlt.ne'

theorem Paired.cycle (z : Paired α β p Y a c) (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    ∃ f : (diagram α β).cycles, ∀ σ, f.val σ = geomTor ha hb hab (c.1 σ) (c.2 σ) :=
  binary ha hb hab z.third z.fourth z.actual

theorem Paired.reduce (z : Paired α β p Y a c) (ha : α≠0) (hb : β≠0) (hab : α≠β)
    {d : ℚ} {χ : Quad ℚ} (hχ : Cuts d χ) (ht : TwistRows α β p Y d)
    (hA : ¬ TwistedLift ha hb hab χ a.1 a.2)
    (hC : ¬ TwistedLift ha hb hab χ c.1 c.2)
    (hAC : ¬ TwistedLift ha hb hab χ (a.1*c.1) (a.2*c.2)) :
    ∀ x : ((diagram α β).twist χ).Sel, (2:ℕ) • x=0 :=
  exponent_of_three ha hb hab hχ ht z.first z.second z.third z.fourth hA hC hAC

end Triad

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem paired_live (hns : NonSplitB a b r s) :
    ∃ u₀ v₀ : Govern.Mark, Triad.Paired (alpha ((A:ℚ)/D) a b r s) (beta ((A:ℚ)/D) a b r s)
      ((r:ℚ)/s) (-2*(r:ℚ)*s*((s:ℚ)-r)*N a b r s) u₀ v₀ := by
  obtain ⟨hb,hlt,hp',_,hy⟩ := d.real_order hp
  exact Triad.two_readings hb hlt ((hb.trans hlt).trans hp') hy (d.cross_live hp hns)

end MovingData
end ReciprocalSums.CrossPrime
