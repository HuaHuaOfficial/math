import ReciprocalSums.LocalFields.OneTower
import ReciprocalSums.LocalFields.OneInertia

/-! The single-place nonsquare yields a genuinely moved algebraic
integer inside the absolute field, for every open subgroup of the
quadratic stabilizer. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open Ideal NumberField ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders IntermediateField
open scoped Classical Pointwise Topology
variable {G N : Subgroup GI} {d : ℕ}

theorem finite_fixed (ho : IsOpen (N : Set GI)) : NumberField (fixedField N) := by
  obtain ⟨M,hM,_,hm⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA (N : Set GI)).mp
    (ho.mem_nhds N.one_mem)
  have hs : fixedField N ≤ M := by
    conv_rhs => rw [←InfiniteGalois.fixedField_fixingSubgroup M]
    intro x hx
    exact (mem_fixedField_iff _ _).mpr fun g hg =>
      (mem_fixedField_iff N _).mp hx g (hm hg)
  have : FiniteDimensional ℚ (fixedField N) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hs).toLinearMap
      (IntermediateField.inclusion hs).injective
  exact NumberField.of_module_finite ℚ _

theorem residue_unit {A : Type*} [CommRing A] (f : A →+* ZI) {θ v : A}
    (hu : IsUnit (Ideal.Quotient.mk (dyadic (1-v)) θ)) (Q : Ideal ZI)
    (hQ : Q.IsPrime) (h2 : (2:ZI) ∈ Q) (hv : 1-f v ∈ Q) : f θ ∉ Q := by
  let t := (Ideal.Quotient.mk Q).comp f
  have he : dyadic (1-v) ≤ RingHom.ker t := by
    rw [dyadic]
    apply sup_le <;> rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,
      show t = (Ideal.Quotient.mk Q).comp f from rfl,RingHom.comp_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    · rwa [map_ofNat]
    rwa [map_sub,map_one]
  let q := Ideal.Quotient.lift (dyadic (1-v)) t (fun x hx => he hx)
  have hs : IsUnit (Ideal.Quotient.mk Q (f θ)) := hu.map q
  exact fun h => hs.ne_zero (Ideal.Quotient.eq_zero_iff_mem.mpr h)

theorem moved {K : IntermediateField ℚ AA} [NumberField K] {δ ω : 𝓞 K}
    (hK : Module.finrank ℚ K=2) (hp : d.Prime) (hm : d%8=7)
    (hr : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ) (ho : IsOpen (N : Set GI))
    (hle : K ≤ fixedField N) :
    ∃ z : ZI, (∀ g ∈ N, g • z^2=z^2) ∧ (∃ g ∈ N, g • z≠z) ∧
      ∀ g ∈ N, Away (algebraMap (𝓞 K) ZI ω) g → g • z=z := by
  let L := fixedField N
  let : NumberField L := finite_fixed ho
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let v := algebraMap (𝓞 K) (𝓞 L) ω
  let f := algebraMap (𝓞 L) ZI
  have hf (x : 𝓞 L) (g : GI) (hg : g ∈ N) : g • f x=f x := by
    apply RingOfIntegers.ext
    exact (mem_fixedField_iff N _).mp (x:L).property g hg
  obtain ⟨θ,c,k,hθ,hd,hu,hc⟩ := tower_nonsquare (L:=L) hK hp hm hr hw
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (f θ)
  refine ⟨z,fun g hg => by rw [hz,hf _ g hg],?_,fun g hg ha => ?_⟩
  · by_contra! h
    have he : (z:AA) ∈ L := (mem_fixedField_iff N _).mpr fun g hg =>
      congrArg (fun y : ZI => (y:AA)) (h g hg)
    let y : L := ⟨z,he⟩
    apply hθ
    refine ⟨y,Subtype.ext ?_⟩
    rw [sq] at hz
    exact congrArg (fun x : ZI => (x:AA)) hz.symm
  have hh : f v=algebraMap (𝓞 K) ZI ω := rfl
  rw [←hh] at ha
  apply away_fixed (k:=k) ha (hf v g hg) (hf c g hg)
  · rw [hz,hf _ g hg]
  · rw [hz]
    simpa only [map_pow,map_ofNat] using map_dvd f hd
  · rw [hz]
    exact residue_unit f hu
  rw [hz]
  simpa only [map_pow,map_ofNat,map_mul,map_sub,v] using map_dvd f hc

end ReciprocalSums.OnePlace
