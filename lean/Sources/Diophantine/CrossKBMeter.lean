import DotsCrossKBRate
import DotsCrossKBBridge
import DotsCrossDBalance
import DotsCrossDNodal
import DotsCrossRadicals

/-! The measured rows are all on the original curve.
Only the calculation in the completion uses the normalized parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsLift.CrossPrime.Triad.Bank
open DotsCurve.Center DotsCurve.Center.Receiver Tube
open AstraSelmer (Γ Ω Quad resGal Cuts)
open DotsCurve.Tower
open G5.AstraFrob AstraRay AstraResidual
open DotsCT.LocalTwo DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open DotsCT.Bank.FiniteRow (Index clock)
open DotsLift.CrossDyad.Node (Core)
open DotsWeil.Clock (Dual)
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "Cp" => ℂ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {n b e d r c h j:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F' : cutField χ→+*k} {S:Finset ℕ}
    {D:Row (α:cutField χ) (β:cutField χ)} {T U:Γ (cutField χ)→ℕ}
    {g:Γ k} {Z:Points (α:Cp) (β:Cp)→+Cp} {Y:DotsCT.Bank.Row ((β/α:ℚ):k)}
    {t u:Γ k→*Multiplicative (Index h)}
local notation "r₀" => ((β/α:ℚ):k)

theorem meter [Fact r.Prime] (he:Intertwines i ρ) (hρ:Continuous ρ)
    (hd:0<d) (hχ:Cuts (-(d:ℚ)) χ) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (sm:RadicalFrame α β) (pk:Packet α β)
    (co:Covers χ S r c α β (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne.symm) (hf:F≠F')
    (hs:Dual ⊤ T U (n+1+b) e)
    (hy:Ready ⊤ U (n+1+b) e D) (hys:∀σ∈outside ρ r S,D σ=0)
    (ht:T ∘ resGal F=clock t) (hu:U ∘ resGal F=clock u)
    (hg:cyclo 2 g) (ht':IsLocallyConstant t) (hu':IsLocallyConstant u)
    (ho:∀σ,(t σ).toAdd+(u σ).toAdd=0)
    (hi:∀σ∈inertia,t σ=1) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hh:e+(n+1+b)≤h)
    (hn:locate pk F D∈Core (β/α) (clock u) h (n+1+b) e)
    (hw:Y∈DotsCT.Bank.Walls r₀ (clock u) (n+1+b) e)
    (hz:DotsCT.Bank.move r₀ (n+1) (locate pk F D-Y)=0)
    {L:DotsCurve.Points r₀→+k} (hL:DotsLift.CrossDyad.Matches L)
    {P:DotsCurve.Points r₀} (hj:(1/2:ℝ)^j≤‖L P‖)
    {Q:AstraSelmer.Geom r₀} (hQ:((2:ℕ)^e) • Q=AstraSelmer.base r₀ P)
    (hP:∀σ,((16:ℕ)^b • (locate pk F D-Y)) σ n=AstraSelmer.act r₀ σ Q-Q)
    {I:Type} (X:I→Row (α:cutField χ) (β:cutField χ)) (hc:∀l,Ready ⊤ T (n+1+b) e (X l))
    (hx:∀l,∀σ∈outside ρ r S,X l σ=0)
    (hb:∀l,locate pk F' (X l)∈DotsCT.Bank.Walls r₀ (T ∘ resGal F') (n+1+b) e) :
    ∃φ:I→Fin (2^(e*b)),∀l q,φ l=φ q→
      (2:ℕ)^((j+7)*(n+1)+6*b+(n+1+b)*c^2) • locate pk F (X l-X q)∈
        Core (β/α) (clock t) h (n+1+b) e:=by
  have hm:r₀≠0:=by
    exact_mod_cast div_ne_zero sm.pos.ne' (sm.pos.trans sm.lt).ne'
  have hnz:(β/α:ℚ)≠1:=fun heq=>sm.lt.ne ((div_eq_one_iff_eq (sm.pos.trans sm.lt).ne').mp heq)
  have hl:r₀≠1:=by exact_mod_cast hnz
  obtain ⟨_,_,hLog,_⟩:=hZ
  let ℓ:ℕ:=(n+1+b)*c^2
  let W:I→DotsCT.Bank.Row r₀:=fun l=>((2:ℕ)^ℓ) • locate pk F (X l)
  have hW (l:I):DotsWeil.Clock.Ready ⊤ (clock t) (n+1+b) e (W l):=by
    rw [←ht]
    exact (at_center pk he hρ F (hc l)).scale _
  have hA (l:I):DotsCT.Bank.FiniteRow.Against hm hl (clock u) (n+1+b) e (locate pk F D) (W l):=by
    rw [←hu]
    exact against pk hm hl he hρ hd hχ hS co le_rfl hf hs (hc l) hy
      (fun σ h=>⟨hx l σ h,hys σ h⟩) (hb l)
  obtain ⟨φ,hφ⟩:=Core.compare hm hl pk.node_depth hg ht' hu' ho hi hLog hh hn hw hz pk.stiff_ratio hL hj hQ hP W hW hA
  refine ⟨φ,fun l q h=>?_⟩
  rw [pow_add,mul_smul,map_sub,smul_sub]
  exact hφ l q h

#print axioms meter

end DotsLift.CrossPrime.Triad.Bank
end
