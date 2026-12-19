import ReciprocalSums.PrimeSelection.CrossPSettle
import ReciprocalSums.GaloisActions.CrossGGood
import ReciprocalSums.DescentConditions.CrossDAugment
import ReciprocalSums.DescentConditions.CrossDNodal
import ReciprocalSums.DescentCohomology.CTTariff
import ReciprocalSums.DescentCohomology.CTCarrier
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index Valued clock)
open ReciprocalSums.CrossDyad.Node (Core)
open ReciprocalSums.EllipticCurves.Center.Receiver Tube
open Artin (act)
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {S:Finset ℕ} {r n e h:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}
    {T U:Γ (cutField χ)→ℕ}
    {X Y:Row (α:cutField χ) (β:cutField χ)}
    {t u:G₂→*Multiplicative (Index h)}

lemma quiet_signed (sm:RadicalFrame α β) (he:Intertwines i ρ)
    (hB:divisors (Geometry.bad α β)⊆S)
    {a:(cutField χ).fixingSubgroup} {ψ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Digit h}
    (hψ:Signed r a ψ) (e:ℕ) :
    quiet (α:cutField χ) (β:cutField χ) (outside ρ r S) (fun σ=>(ψ (ρ σ)).toAdd.val) e:=by
  intro σ hσ
  constructor
  · obtain ⟨Q,hQ,hv,hg⟩:=hσ.1
    have hh:ψ (ρ σ)=1:=hψ.2.2.1 _ ⟨Q,hQ,fun w=>hv (Q.mul_mem_left _ w),hg⟩
    change (ψ (ρ σ)).toAdd.val=0
    rw [hh]
    exact ZMod.val_zero
  intro P hP
  exact Geometry.fixed sm he hB hσ P hP

variable {g:G₂} {Z:Points (α:K₂) (β:K₂)→+K₂}


lemma lower_pay (sm:Packet α β) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hh:e+(n+1)≤h)
    (hx:locate sm F X∈Core (β/α) (T ∘ resGal F) h (n+1) e)
    (hw:Y∈Walls (α:cutField χ) (β:cutField χ) T (n+1) e) (hy:∀σ,(X-Y) σ n=0) :
    locate sm F ((16:ℕ) • (X-Y))∈Core (β/α) (T ∘ resGal F) h n e:=by
  have hw':=Core.wall (β/α) (T ∘ resGal F) hh (locate_wall sm F hw)
  rw [map_nsmul,map_sub,ht]
  rw [ht] at hx hw'
  obtain ⟨d,Z₀,hZ₀,_⟩:=hZ
  refine Core.drop sm.node_depth hg ht' hi hZ₀ hh ((Core _ _ _ _ _).sub_mem hx hw') ?_
  intro σ
  rw [←map_sub]
  change place sm F ((X-Y) (resGal F σ) n)=0
  rw [hy,map_zero]

lemma Settled.reduce (sm:Packet α β) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hh:e+(n+1)≤h)
    (hx:Settled sm ρ r S T F F' h (n+1) e X)
    (hq:quiet (α:cutField χ) (β:cutField χ) (outside ρ r S) T e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T (n+1) e)
    {P:Geom (α:cutField χ) (β:cutField χ)} (hp:(2:ℕ)^e • P=0)
    (hz:∀σ,act (α:cutField χ) (β:cutField χ) σ P-P=X σ n) :
    ∃Y:Row (α:cutField χ) (β:cutField χ),Y∈Walls (α:cutField χ) (β:cutField χ) T (n+1) e ∧
      Settled sm ρ r S T F F' h n e ((16:ℕ) • (X-Y)):=by
  obtain ⟨Y,hY,ha⟩:=hq.pulse hd hp hx.hold hz
  have hy (σ:Γ (cutField χ)):(X-Y) σ n=0:=(ha.ready.support σ trivial).tail _ le_rfl
  exact ⟨Y,hY,ha.scale _,lower_pay sm hg ht ht' hi hZ hh hx.left hY hy,
      lower_pay sm hg hu hu' hi' hZ hh hx.right hY hy⟩

variable {b j:ℕ} {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k}
theorem Settled.swing
    (sm:Packet α β) (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hh:e+(n+1+b+1)≤h)
    (hq:quiet (α:cutField χ) (β:cutField χ) (outside ρ r S) T e)
    (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T (n+1+b+1) e)
    (hx:Settled sm ρ r S T F F' h (n+1+b+1) e X)
    (hv:Valued (β/α) L (T ∘ resGal F') (n+1) b e j (locate sm F' X))
    {P:Geom (α:cutField χ) (β:cutField χ)} (hp:(2:ℕ)^e • P=0)
    (hz:∀σ,act (α:cutField χ) (β:cutField χ) σ P-P=X σ (n+1+b)) :
    ∃Y:Row (α:cutField χ) (β:cutField χ),Settled sm ρ r S T F F' h (n+1+b) e Y ∧
      Valued (β/α) L (T ∘ resGal F') (n+1) b e (j+4) (locate sm F' Y):=by
  obtain ⟨Y,hY,hy⟩:=hq.pulse hd hp hx.hold hz
  have he:∀σ,(X-Y) σ (n+1+b)=0:=fun σ=>(hy.ready.support σ trivial).tail _ le_rfl
  refine ⟨(16:ℕ) • (X-Y),⟨hy.scale _,lower_pay sm hg ht ht' hi hZ hh hx.left hY he,
    lower_pay sm hg hu hu' hi' hZ hh hx.right hY he⟩,?_⟩
  have hw:locate sm F' (X-Y)-locate sm F' X∈ReciprocalSums.DescentCohomology.Bank.Walls ((β/α:ℚ):k) (T ∘ resGal F') (n+1+1+b) e:=by
    rw [map_sub,show n+1+1+b=n+1+b+1 by omega,
      show locate sm F' X-locate sm F' Y-locate sm F' X= -locate sm F' Y by abel]
    exact AddSubgroup.neg_mem _ (locate_wall sm F' hY)
  rw [map_nsmul]
  exact (hv.replace hw).scale 4

end ReciprocalSums.CrossPrime.Triad.Bank
end
