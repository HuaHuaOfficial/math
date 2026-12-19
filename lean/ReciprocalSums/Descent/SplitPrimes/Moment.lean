import ReciprocalSums.Descent.SplitPrimes.Pack
import ReciprocalSums.Descent.TubeLift
import ReciprocalSums.Characters.Identity
import ReciprocalSums.Diophantine.ArithmeticFiber
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-! Genuine finite Gauss-normalized reads of the two conjugate
eigenvectors at one height. Same 2-adic group logarithm and same old
class labels on both sides. Nothing here asserts integral interpolation
by a *single* power series across different heights. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray

open Tate ReciprocalSums.Selmer ReciprocalSums.Frobenius NumberField ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.OnePlace ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical TensorProduct
local notation "K₂" => ℂ_[2]

variable {F:Type} [Field F] {n d r:ℕ} {m ε:ℚ} {χ:Quad ℚ}
    {W:Type} [Field W] [NumberField W]
    {a:ClassGroup (𝓞 W)→ℤ_[2]} {u:ℤ_[2]ˣ}
    {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}

/-- Pair the actual tensor with a single additive readout of all geometric points. -/
def observe (G:Geom m→+F) : (F ⊗[ℤ] Geom m) →ₗ[F] F :=
  G.toIntLinearMap.liftBaseChange F

theorem gauss_read [CharZero F] {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (G:Geom m→+F) (Y:Disk (𝓞 W) n→Geom m) :
    kernel η ζ 1 * orbital η ζ a (G ∘ Y) = observe G (sum η (coord a) Y) := by
  rw [global_fourier η ζ a hn hη hζ]
  simp only [observe,sum,map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul]
  rfl

theorem read_multiplier [CharZero F] {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (G:Geom m→+F) {Y Z:Disk (𝓞 W) n→Geom m} {e:F}
    (h:sum η (coord a) Z=e • sum η (coord a) Y) :
    orbital η ζ a (G ∘ Z)= e * orbital η ζ a (G ∘ Y) := by
  apply mul_left_cancel₀ (gauss_ne η ζ hn hη hζ)
  rw [gauss_read hn hη hζ, h, map_smul, smul_eq_mul,
      mul_left_comm _ e, gauss_read hn hη hζ]

def paired [CharZero F] (η:AddChar (ZMod (2^n)) F) (ζ:AddChar (R n) F)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom m→+F) (Y:Disk (𝓞 W) n→Geom m) : F :=
  orbital η ζ a (G ∘ Y) * orbital η⁻¹ ζ a (G ∘ Y)

theorem Compare.paired [Fact r.Prime] {g:cutGroup χ} {Y Z:Disk (𝓞 W) (n+d)→Geom m}
    (h:Compare n d u ψ r g a Y Z)
    [CharZero F] {θ:AddChar (ZMod (2^n)) F} {η:AddChar (ZMod (2^(n+d))) F}
    {ζ:AddChar (R (n+d)) F} (hn:0<n+d) (hη:η.IsPrimitive)
    (hζ:ζ.IsPrimitive) (he:Down d n u η θ) (G:Geom m→+F) :
    Ray.paired η ζ a G Z=
      (factor (pointTrace m r) (θ (shave n (ψ g)).toAdd))^2 * Ray.paired η ζ a G Y := by
  obtain ⟨hp,hm⟩ := h F θ η he
  rw [Ray.paired,Ray.paired,read_multiplier hn hη hζ G hp,
    read_multiplier hn (backwards hη) hζ G hm]
  ring

variable {O:Type} [CommRing O] [IsDomain O] [CharZero O]

def tested (π:RootRing O n →+* F) (hπ:Function.Injective π) :
    AddChar (ZMod (2^(n+1))) F :=
  AddChar.zmodChar _ ((character_primitive O n).map_of_injective hπ).pow_eq_one

theorem tested_primitive (π:RootRing O n →+* F) (hπ:Function.Injective π) :
    (tested π hπ).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root _
    ((character_primitive O n).map_of_injective hπ)

theorem tested_one (π:RootRing O n →+* F) (hπ:Function.Injective π) :
    tested π hπ 1=π (character O n) := by
  rw [tested,←(Nat.cast_one : (↑(1:ℕ):ZMod (2^(n+1)))=1),AddChar.zmodChar_apply',pow_one]

variable [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- Frequency-by-frequency comparison; no liftability to the power series
ring is presupposed for the finite identity `Compare.paired`. -/
theorem Compare.at_specialization [Fact r.Prime] {g:cutGroup χ}
    {Y Z:Disk (𝓞 W) (n+1+d)→Geom m}
    (h:Compare (n+1) d u ψ r g a Y Z)
    [CharZero F] {η:AddChar (ZMod (2^(n+1+d))) F}
    {ζ:AddChar (R (n+1+d)) F} (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (h₂:(2:O)∈IsLocalRing.maximalIdeal O) (π:RootRing O n→+*F) (hπ:Function.Injective π)
    (he:Down d (n+1) u η (tested π hπ)) (G:Geom m→+F)
    {B Bᵣ:PowerSeries O} (hy:π (specialize h₂ n B)=Ray.paired η ζ a G Y)
    (hz:π (specialize h₂ n Bᵣ)=Ray.paired η ζ a G Z) :
    π (specialize h₂ n Bᵣ)=
      ((pointTrace m r:F)-tested π hπ (shave (n+1) (ψ g)).toAdd-
        (tested π hπ (shave (n+1) (ψ g)).toAdd)⁻¹)^2 * π (specialize h₂ n B) := by
  rw [hy,hz]
  exact h.paired (by omega) hη hζ he G

/-- One readout, fixed once for all heights, characters and split primes. -/
theorem with_log {K:ℕ} (s:Sample K ε m) (ρ:AA→+*K₂)
    {δ:K₂} (hδ:δ≠0) (hδ₁:‖δ‖≤1) :
    ∃ G:Geom m→+K₂, (∀P,‖Tube.tag ρ δ P‖≤1→‖G P-Tube.tag ρ δ P‖≤1/2) ∧
      ∀(n d r:ℕ)[Fact r.Prime](g:cutGroup χ)(u:ℤ_[2]ˣ)
        (Y Z:Disk (𝓞 W) (n+1+d)→Geom m),
      Compare (n+1) d u ψ r g a Y Z →
      ∀(π:RootRing O n→+*K₂)(hπ:Function.Injective π)
        (η:AddChar (ZMod (2^(n+1+d))) K₂)(ζ:AddChar (R (n+1+d)) K₂),
      η.IsPrimitive → ζ.IsPrimitive → Down d (n+1) u η (tested π hπ) →
      paired η ζ a G Z =
        (factor (pointTrace m r) (tested π hπ (shave (n+1) (ψ g)).toAdd))^2 *
          paired η ζ a G Y := by
  obtain ⟨G,hG⟩ := Tube.on_sample s ρ hδ hδ₁
  refine ⟨G,hG,?_⟩
  intro n d r hr g u Y Z h π hπ η ζ hη hζ he
  exact h.paired (by omega) hη hζ he G

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
