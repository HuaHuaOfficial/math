import DotsCrossPPlace
import DotsCrossPSetup
import DotsCrossDCore
import DotsCTPortage

noncomputable section
set_option autoImplicit false
namespace DotsLift.CrossPrime.Triad.Bank
open AstraSelmer (Γ resGal)
open DotsCurve.Center DotsCurve.Tower G5.AstraFrob AstraRay AstraResidual
open DotsLift.CrossDyad.Node (Core)
open scoped Classical
local notation "k" => ℚ_[2]
variable {χ:AstraSelmer.Quad ℚ} {α β:ℚ} {pk:Packet α β} {S:Finset ℕ} {r n e h:ℕ}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}
    {T:Γ (cutField χ)→ℕ}
    {X Y:Row (α:cutField χ) (β:cutField χ)}

structure Settled (pk:Packet α β) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (r:ℕ) (S:Finset ℕ) (T:Γ (cutField χ)→ℕ)
    (F F':cutField χ→+*k) (h n e:ℕ) (X:Row (α:cutField χ) (β:cutField χ)) : Prop where
  hold : Pledge (outside ρ r S) T n e X
  left : locate pk F X ∈ Core (β/α) (T ∘ resGal F) h n e
  right : locate pk F' X ∈ Core (β/α) (T ∘ resGal F') h n e

lemma Settled.sub (hx:Settled pk ρ r S T F F' h n e X)
    (hy:Settled pk ρ r S T F F' h n e Y) : Settled pk ρ r S T F F' h n e (X-Y):=
  ⟨hx.hold.sub hy.hold, by rw [map_sub];exact AddSubgroup.sub_mem _ hx.left hy.left,
    by rw [map_sub];exact AddSubgroup.sub_mem _ hx.right hy.right⟩

lemma Settled.scale (hx:Settled pk ρ r S T F F' h n e X) (b:ℕ) :
    Settled pk ρ r S T F F' h n e (b • X):=
  ⟨hx.hold.scale b,by rw [map_nsmul];exact (Core _ _ _ _ _).nsmul_mem hx.left _,
    by rw [map_nsmul];exact (Core _ _ _ _ _).nsmul_mem hx.right _⟩

#print axioms Settled.sub
#print axioms Settled.scale
end DotsLift.CrossPrime.Triad.Bank
end
