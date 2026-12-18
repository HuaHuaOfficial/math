import DotsCTStation
import DotsCharacterUnit
import DotsPrimitiveDomain
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# One sufficiently high character detects the new residual order

The integer n is fixed *before* choosing the cofinal tail of primes.
This does not infer integrality of any measure from its values.
It keeps the actual O, the two opposite translations, and both copies
of their Hecke identity.  The equality may include a unit in O[[X]].
-/
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace DotsCT.Seed
open DotsCurve.Horizontal IsLocalRing PowerSeries Filter
open G5.AstraTate G5.AstraOnePlace DotsCT.Turn
open scoped Classical
local notation "Δ" => G5.AstraOnePlace.Dyadic

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] {d n : ℕ} {v : Δ}

theorem test_field (h₂ : Irreducible (2:O)) (n : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : CharZero F) (_ : IsAlgClosed F)
      (π : RootRing O n →+* F) (θ : AddChar (ZMod (2^(n+1))) F),
      Function.Injective π ∧ θ.IsPrimitive ∧ θ 1=π (character O n) := by
  let : IsDomain (RootRing O n) := character_domain h₂ n
  let D := FractionRing (RootRing O n)
  let F := AlgebraicClosure D
  let π : RootRing O n →+* F :=
    (algebraMap D F).comp (algebraMap (RootRing O n) D)
  have hi : Function.Injective π := (algebraMap D F).injective.comp
    (IsFractionRing.injective (RootRing O n) D)
  let : CharZero (RootRing O n) := charZero_of_injective_ringHom
    (AdjoinRoot.of.injective_of_monic_of_degree_pos (shift_monic O n) (shift_pos O n))
  let : CharZero F := charZero_of_injective_ringHom hi
  have hζ := (character_primitive O n).map_of_injective hi
  let θ := AddChar.zmodChar _ hζ.pow_eq_one
  refine ⟨F,inferInstance,inferInstance,inferInstance,π,θ,hi,
    AddChar.zmodChar_primitive_of_primitive_root _ hζ,?_⟩
  change AddChar.zmodChar _ hζ.pow_eq_one (1 : ZMod (2^(n+1)))=_
  simpa using AddChar.zmodChar_apply' hζ.pow_eq_one 1

section Mark
variable {k : Type} [Field k] [CharP k 2]

theorem fourth {e : ℕ} (h : e%8=4) :
    order (((1+X : PowerSeries k)^e)+1)=(↑(4:ℕ):ENat) := by
  let ι := ZMod.castHom (dvd_refl 2) k
  obtain ⟨f,hf,hg⟩ := Tip.transition h
  have hm : (1+X : PowerSeries k)^e+1 = X^4*PowerSeries.map ι f := by
    have h' := congrArg (PowerSeries.map ι) hf
    simpa only [AstraTame.twist,map_add,map_pow,map_mul,map_one,map_X] using h'
  have hu : IsUnit (PowerSeries.map ι f) := by
    rw [isUnit_iff_constantCoeff,constant_map,hg,map_one]
    exact isUnit_one
  rw [hm,order_mul,order_X_pow,order_zero_of_isUnit hu,add_zero]

theorem read_prefix {Y A B U W : PowerSeries k} {s : ℕ}
    (hh : d+16 < s) (hY : IsUnit Y)
    (ht : order (Y+1)=(↑(4:ℕ):ENat)) (ha : A=0)
    (hu : IsUnit U) (hb : order B=d)
    (hw : X^s ∣ Y^2*W - U*(A*Y-Y^2-1)^2*B) :
    order W=↑(d+16:ℕ) := by
  have h2 : (2 : PowerSeries k)=0 := by
    have he : (2:k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) he
  have hx : A*Y-Y^2-1 = -((Y+1)^2) := by
    rw [ha,zero_mul,zero_sub,add_sq,h2,zero_mul,zero_mul,add_zero,one_pow]
    ring
  have h₀ : order (U*(A*Y-Y^2-1)^2*B) = ↑(d+16:ℕ) := by
    rw [hx,neg_sq,order_mul,order_mul,order_zero_of_isUnit hu,zero_add,
      order_pow,order_pow,ht,hb, Nat.cast_add,add_comm (d:ENat)]
    norm_num
  have h₁ : order (Y^2*W)=order W := by
    rw [order_mul,order_zero_of_isUnit (hY.pow _),zero_add]
  rw [←h₁, order_eq_nat]
  rw [order_eq_nat] at h₀
  have hc (i : ℕ) (hi : i≤d+16) :
      coeff i (Y^2*W)=coeff i (U*(A*Y-Y^2-1)^2*B) := by
    rw [←sub_eq_zero,←map_sub]
    exact X_pow_dvd_iff.mp hw i (lt_of_le_of_lt hi hh)
  exact ⟨by rw [hc _ le_rfl]; exact h₀.1,fun i hi => (hc i hi.le).trans (h₀.2 i hi)⟩

end Mark

variable [IsAdicComplete (maximalIdeal O) O]
    {h₂ : (2:O)∈maximalIdeal O} {a : O} {B W U : PowerSeries O}

omit [CharZero O] in
theorem kernel (h₂ : (2:O)∈maximalIdeal O)
    {z : PowerSeries O} (hz : specialize h₂ n z = 0) :
    X^(2^n) ∣ PowerSeries.map (residue O) z := by
  obtain ⟨q,hq⟩ := (specialize_kernel h₂ n z).mp hz
  obtain ⟨u,hu⟩ := test_residue (dvd_refl (2 : PowerSeries O)) X n
  have hh : (2:ResidueField O) = 0 := by
    simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h₂
  have h2 : (2:PowerSeries (ResidueField O)) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=ResidueField O)) hh
  refine ⟨PowerSeries.map (residue O) q,?_⟩
  rw [hq,hu,map_mul,map_add,map_mul,map_pow,map_X,map_ofNat,h2,zero_mul,add_zero]

section
variable {F : Type} [Field F] {π : RootRing O n →+* F}
    {θ : AddChar (ZMod (2^(n+1))) F}

omit [CharZero O] in
theorem phase (h₂ : (2:O)∈maximalIdeal O) (he : θ 1=π (character O n)) (v : Δ) :
    π (specialize h₂ n ((1+X)^exponent (n+1) v))=θ (shave (n+1) v).toAdd := by
  rw [map_pow,specialize_generator,map_pow,←he,←AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,mul_one,exponent,ZMod.natCast_zmod_val]

omit [CharZero O] in
theorem detect (h₂ : (2:O)∈maximalIdeal O)
    (hi : Function.Injective π) (he : θ 1=π (character O n))
    (hn : 3≤n+1) (ht : d+16<2^n)
    (hv : shave 3 v=Multiplicative.ofAdd 4)
    (ha : residue O a=0) (hu : IsUnit U) (hb : edgeOrder B=d)
    (hw : π (specialize h₂ n W) = π (specialize h₂ n U) *
      (π (specialize h₂ n (C a)) - θ (shave (n+1) v).toAdd -
        (θ (shave (n+1) v).toAdd)⁻¹)^2 * π (specialize h₂ n B)) :
    edgeOrder W=↑(d+16:ℕ) := by
  let _ := residue_two h₂
  let e := exponent (n+1) v
  let Y := (1+X:PowerSeries O)^e
  have hY : IsUnit Y := by
    apply IsUnit.pow
    rw [isUnit_iff_constantCoeff,map_add,map_one,constantCoeff_X,add_zero]
    exact isUnit_one
  have hs : π (specialize h₂ n Y)=θ (shave (n+1) v).toAdd := phase h₂ he v
  have hz := ((hY.map (specialize h₂ n)).map π).ne_zero
  have hd : specialize h₂ n (Y^2*W - U*(C a*Y-Y^2-1)^2*B) = 0 := by
    apply hi
    rw [map_zero]
    simp only [map_sub,map_pow,map_mul,map_one]
    rw [hw,←hs]
    field_simp
    <;> ring
  have hh := kernel h₂ hd
  simp only [map_sub,map_pow,map_mul,map_one] at hh
  refine read_prefix ht (hY.map _) ?_ ?_ (hu.map _) hb hh
  · simp only [Y,map_pow,map_add,map_one,map_X]
    exact fourth (Tip.marked hn hv)
  rw [map_C,ha,map_zero]
end

def Witness (h₂ : (2:O)∈maximalIdeal O) (n : ℕ) (v : Δ) (a : O)
    (B W : PowerSeries O) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
      (π : RootRing O n →+* F), Function.Injective π →
    ∀ (θ : AddChar (ZMod (2^(n+1))) F), θ.IsPrimitive → θ 1=π (character O n) →
      ∃ U : PowerSeries O, IsUnit U ∧
      π (specialize h₂ n W) = π (specialize h₂ n U) *
        (π (specialize h₂ n (C a)) - θ (shave (n+1) v).toAdd -
          (θ (shave (n+1) v).toAdd)⁻¹)^2 * π (specialize h₂ n B)

theorem attained (hi : Irreducible (2:O)) (ht : d+16<2^n)
    (hv : shave 3 v=Multiplicative.ofAdd 4)
    (ha : residue O a=0) (hb : edgeOrder B=d)
    (hw : Witness (two_mem hi) n v a B W) :
    edgeOrder W=↑(d+16:ℕ) := by
  obtain ⟨F,hF,hc,hA,π,θ,hπ,hθ,he⟩ := test_field hi n
  obtain ⟨U,hu,hw⟩ := hw F π hπ θ hθ he
  have hn : 3≤n+1 := by
    by_contra! hh
    have he : 2^n ≤ (2:ℕ)^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact detect (two_mem hi) hπ he hn ht hv ha hu hb hw

end DotsCT.Seed
#print axioms DotsCT.Seed.test_field
#print axioms DotsCT.Seed.fourth
#print axioms DotsCT.Seed.read_prefix
#print axioms DotsCT.Seed.kernel
#print axioms DotsCT.Seed.phase
#print axioms DotsCT.Seed.detect
#print axioms DotsCT.Seed.attained
end