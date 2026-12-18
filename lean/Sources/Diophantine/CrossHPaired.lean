import DotsCrossHPack
import ReceiverSplitGauss

/-! Fourier observation and the product of opposite characters on
the very same geometric row. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair.Ray (factor backwards Down cross)
open G5.AstraOnePlace
namespace Ray
variable {F:Type} [Field F] {n d r:ℕ} {α β:ℚ} {χ:Quad ℚ}
    {W:Type} [Field W] [NumberField W]
    {a:ClassGroup (𝓞 W)→ℤ_[2]} {u:ℤ_[2]ˣ}
    {ψ:cutGroup χ→*G5.AstraOnePlace.Dyadic}

/-- Pair the actual tensor with a single additive readout of all geometric points. -/
def observe (G:Geom α β→+F) : (F ⊗[ℤ] Geom α β) →ₗ[F] F :=
  G.toIntLinearMap.liftBaseChange F

theorem gauss_read [CharZero F] {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (G:Geom α β→+F) (Y:CM.Disk (𝓞 W) n→Geom α β) :
    kernel η ζ 1 * orbital η ζ a (G ∘ Y) = observe G (sum η (coord a) Y) := by
  rw [global_fourier η ζ a hn hη hζ]
  simp only [observe,sum,map_sum,LinearMap.liftBaseChange_tmul,smul_eq_mul]
  rfl

theorem read_multiplier [CharZero F] {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (G:Geom α β→+F) {Y Z:CM.Disk (𝓞 W) n→Geom α β} {e:F}
    (h:sum η (coord a) Z=e • sum η (coord a) Y) :
    orbital η ζ a (G ∘ Z)= e * orbital η ζ a (G ∘ Y) := by
  apply mul_left_cancel₀ (gauss_ne η ζ hn hη hζ)
  rw [gauss_read hn hη hζ, h, map_smul, smul_eq_mul,
      mul_left_comm _ e, gauss_read hn hη hζ]

def paired [CharZero F] (η:AddChar (ZMod (2^n)) F) (ζ:AddChar (R n) F)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom α β→+F) (Y:CM.Disk (𝓞 W) n→Geom α β) : F :=
  orbital η ζ a (G ∘ Y) * orbital η⁻¹ ζ a (G ∘ Y)

theorem Compare.paired [Fact r.Prime] {g:cutGroup χ} {Y Z:CM.Disk (𝓞 W) (n+d)→Geom α β}
    (h:Compare n d u ψ r g a Y Z)
    [CharZero F] {θ:AddChar (ZMod (2^n)) F} {η:AddChar (ZMod (2^(n+d))) F}
    {ζ:AddChar (R (n+d)) F} (hn:0<n+d) (hη:η.IsPrimitive)
    (hζ:ζ.IsPrimitive) (he:Down d n u η θ) (G:Geom α β→+F) :
    Ray.paired η ζ a G Z=
      (factor (Series.pointTrace (E α β) r) (θ (shave n (ψ g)).toAdd))^2 * Ray.paired η ζ a G Y := by
  obtain ⟨hp,hm⟩ := h F θ η he
  rw [Ray.paired,Ray.paired,read_multiplier hn hη hζ G hp,
    read_multiplier hn (backwards hη) hζ G hm]
  ring

theorem spectral_pair {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    [CharZero F] (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom α β→+F) (Y:CM.Disk (𝓞 W) n→Geom α β) :
    (2:F)^(n+2) * paired η ζ a G Y = ∑t,η t * cross (coord a) (G ∘ Y) t := by
  rw [←gauss_pair hn hη hζ,paired,mul_mul_mul_comm,global_fourier η ζ a hn hη hζ,
      global_fourier η⁻¹ ζ a hn (backwards hη) hζ,CM.AxisPair.Ray.spectrum]
  rfl

end Ray
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Ray.gauss_read
#print axioms DotsLift.CrossPrime.Triad.Ray.read_multiplier
#print axioms DotsLift.CrossPrime.Triad.Ray.Compare.paired
#print axioms DotsLift.CrossPrime.Triad.Ray.spectral_pair
