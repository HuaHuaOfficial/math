import ReciprocalSums.PrimeSelection.CrossPPlace
import ReciprocalSums.PrimeSelection.CrossPSetup
import ReciprocalSums.DescentConditions.CrossDCore
import ReciprocalSums.DescentCohomology.CTPortage

noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.CrossDyad.Node (Core)
open scoped Classical
local notation "k" => ℚ_[2]
variable {χ:ReciprocalSums.Selmer.Quad ℚ} {α β:ℚ} {pk:Packet α β} {S:Finset ℕ} {r n e h:ℕ}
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

end ReciprocalSums.CrossPrime.Triad.Bank
end
