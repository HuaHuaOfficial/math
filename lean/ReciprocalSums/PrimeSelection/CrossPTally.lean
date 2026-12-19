import ReciprocalSums.PrimeSelection.CrossPBlade
import ReciprocalSums.PrimeSelection.CrossPLeg
import ReciprocalSums.DescentConditions.CrossDBalance
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ resGal Quad)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.Bank (Fresh)
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index Valued)
open ReciprocalSums.DescentCohomology.Centre (liftKey)
open ReciprocalSums.CrossDyad (Matches)
open Artin Bank
open scoped Classical
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {J B:Type} [Fintype J] [Fintype B] {α β:ℚ}
    {a b c n N e r j d d₀ w f h q:ℕ}
section
variable {K:Type} [Field K] [CharZero K]
    {s t:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*k}
    {l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:K) (β:K) s t I F a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)} {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k}

theorem separate (sm:Packet α β)
    (hp:Complete (K:=K) l) (he:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    {y:Row (α:K) (β:K)} (hL:Matches L)
    (hy:Valued (β/α) L (t ∘ resGal F) (n+1) b e j (locate sm F y))
    (hN:N=n+1+b)
    (h₀:r+f+(2*N+(c+d)+1)≤e) (h₁:r+(2*(N+1)+c)+j+1≤e)
    (u v:J→Index r) (u₀ v₀:Fin (n+2)→Index r)
    (h:(2:ℕ)^c • ((2:ℕ)^d • (leg e l D u-leg e l D v)-
      (blades (α:K) (β:K) u₀ y-blades (α:K) (β:K) v₀ y))∈Walls (α:K) (β:K) t N e) :
    u=v ∧ u₀=v₀:=by
  have h₂:=locate_wall sm F h
  rw [map_nsmul,map_sub,map_nsmul,map_sub,leg_zero,leg_zero,sub_zero,
    smul_zero,zero_sub,smul_neg,map_sub,blades_local,blades_local] at h₂
  have h₃:=(ReciprocalSums.DescentCohomology.Bank.Walls_mono ((β/α:ℚ):k) (t ∘ resGal F) (show N≤n+1+1+b by omega) e)
    (neg_mem_iff.mp h₂)
  have h₄:=ReciprocalSums.CrossDyad.Node.blades_separate sm.stiff_ratio hL hy h₃ (by omega)
  refine ⟨?_,h₄⟩
  subst v₀
  rw [sub_self,sub_zero,←mul_smul,←pow_add] at h
  have hpick:pick (K:=K) l (D (liftKey u-liftKey v))=
      pick (K:=K) l (D (liftKey u))-pick (K:=K) l (D (liftKey v)):=by
    rw [map_sub,eq_sub_iff_add_eq,←pick_add,sub_add_cancel]
  have hh:(2:ℕ)^(c+d) • portion e (pick (K:=K) l (D (liftKey u-liftKey v)))∈
      Walls (α:K) (β:K) t N e:=by rw [hpick,map_sub];exact h
  funext i
  have hi:=strict_separates sm hD hp he h₀ hh i
  simpa only [liftKey,map_natCast,ZMod.natCast_zmod_val] using hi


end
variable {χ:Quad ℚ} {S:Finset ℕ} {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {s T:Γ (cutField χ)→ℕ}
    {l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:cutField χ) (β:cutField χ) s T (outside ρ q S) F' a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)} {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k}
    {Y:Row (α:cutField χ) (β:cutField χ)}

theorem tally (sm:Packet α β)
    (hp:Complete (K:=cutField χ) l) (he:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    (hL:Matches L)
    (hy:Valued (β/α) L (T ∘ resGal F') (n+1) b e j (locate sm F' Y))
    (hN:N=n+1+b) (h₀:r+f+(2*N+(c+d)+1)≤e) (h₁:r+(2*(N+1)+c)+j+1≤e)
    (hh:e+N≤h) (hf:Settled sm ρ q S T F F' h N e Y)
    (hX:∃φ:(J→Index r)→Fin (2^(e*b)),∀i j',φ i=φ j'→
      Settled sm ρ q S T F F' h N e ((2:ℕ)^d • (leg e l D i-leg e l D j')))
    (hW:∀Z:((J→Index r)×(Fin (n+2)→Index r))→Row (α:cutField χ) (β:cutField χ),
      (∀i,Settled sm ρ q S T F F' h N e (Z i))→
        ∃φ:((J→Index r)×(Fin (n+2)→Index r))→Fin (2^(e*N)),
          ∀i j',φ i=φ j'→(2:ℕ)^c • (Z i-Z j')∈Walls (α:cutField χ) (β:cutField χ) T N e) :
    r*(Fintype.card J+(n+2))≤e*(N+b):=by
  apply ReciprocalSums.DescentCohomology.Bank.charge_size (J:=J) (n:=n)
  exact ReciprocalSums.DescentCohomology.Bank.balanced (Settled sm ρ q S T F F' h N e) (Walls (α:cutField χ) (β:cutField χ) T N e)
    (leg e l D) (fun u=>blades (α:cutField χ) (β:cutField χ) u Y)
    (fun _ _ h₁ h₂=>h₁.sub h₂) hX (hf.blade hh) hW
    (separate sm hp he hD hL hy hN h₀ h₁)


end ReciprocalSums.CrossPrime.Triad.Centre
end
