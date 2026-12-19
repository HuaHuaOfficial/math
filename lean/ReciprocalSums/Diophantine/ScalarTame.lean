import ReciprocalSums.Diophantine.ArithmeticFiber

/-! Extend the arithmetic coefficient system along an actual
ring homomorphism on constants. The algebra of primitive roots is
defined using the entire shifted cyclotomic polynomial. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Horizontal
open PowerSeries IsLocalRing

variable {O V : Type*} [CommRing O] [CommRing V]
def scalarSeries (ρ : O →+* V) : Sheet O →+* Sheet V :=
  PowerSeries.map (PowerSeries.map ρ)

theorem scalar_swap (ρ : O →+* V) (L : Sheet O) :
    swapVars V (scalarSeries ρ L) = scalarSeries ρ (swapVars O L) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  change coeff j (coeff i (flip (scalarSeries ρ L))) =
    coeff j (coeff i (scalarSeries ρ (flip L)))
  rw [coeff_flip,scalarSeries,coeff_map,coeff_map,coeff_map,coeff_map,coeff_flip]

variable [IsDomain O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsDomain V] [IsLocalRing V] [IsAdicComplete (maximalIdeal V) V]
  (h₂ : (2:O) ∈ maximalIdeal O) (h₂' : (2:V) ∈ maximalIdeal V)
  (ρ : O →+* V) (n : ℕ)

theorem kernel_monotone :
    RingHom.ker (specialize h₂ n) ≤
      RingHom.ker ((specialize h₂' n).comp (PowerSeries.map ρ)) := by
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply,specialize_kernel]
  rw [RingHom.mem_ker,specialize_kernel] at hx
  simpa only [test,map_add,map_pow,map_one,map_X] using map_dvd (PowerSeries.map ρ) hx

def liftSpec : RootRing O n →+* RootRing V n :=
  (specialize h₂ n).liftOfRightInverse _
    (Function.rightInverse_surjInv (specialize_surj h₂ n))
    ⟨_,kernel_monotone h₂ h₂' ρ n⟩

theorem liftSpec_apply (x : PowerSeries O) :
    liftSpec h₂ h₂' ρ n (specialize h₂ n x) =
      specialize h₂' n (PowerSeries.map ρ x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem liftSpec_tame (L : Sheet O) :
    PowerSeries.map (liftSpec h₂ h₂' ρ n) (tame (specialize h₂ n) L) =
      tame (specialize h₂' n) (scalarSeries ρ L) := by
  change PowerSeries.map (liftSpec h₂ h₂' ρ n) (PowerSeries.map (specialize h₂ n) (swapVars O L)) =
    PowerSeries.map (specialize h₂' n) (swapVars V (scalarSeries ρ L))
  apply PowerSeries.ext
  intro i
  rw [scalar_swap,coeff_map,coeff_map,coeff_map,scalarSeries,coeff_map,liftSpec_apply]

end ReciprocalSums.EllipticCurves.Horizontal
