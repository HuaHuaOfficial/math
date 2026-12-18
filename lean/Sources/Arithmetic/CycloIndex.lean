import AstraCycloResidue

/-!
# Ramification of adjoining roots of unity to a number field

We compute the inertia group directly. At every prime not dividing the
order of a primitive root, reduction preserves its exact order.
-/
noncomputable section
namespace AstraTame
open Ideal NumberField AstraSelmer
open scoped Classical Pointwise
variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] {r : ℕ} [NeZero r] [IsCyclotomicExtension {r} L M]

omit [NumberField L] [NumberField M] in
theorem inertia_trivial {P : Ideal (𝓞 M)} [P.IsMaximal] (hr : (r:𝓞 M)∉P)
    {σ : Gal(M/L)} (hσ : σ ∈ P.inertia Gal(M/L)) : σ=1 := by
  let := Ideal.Quotient.field P
  let ρ := Ideal.Quotient.mk P
  have hρ : (r:(𝓞 M ⧸ P))≠0 := by
    rw [←map_natCast ρ]
    exact fun h => hr ((Ideal.Quotient.eq_zero_iff_mem).mp h)
  let ζ := IsCyclotomicExtension.zeta r L M
  have hζ : IsPrimitiveRoot ζ r := IsCyclotomicExtension.zeta_spec r L M
  let z : 𝓞 M := ⟨ζ,hζ.isIntegral (NeZero.pos r)⟩
  let j := algebraMap (𝓞 M) M
  have hj : j z=ζ := rfl
  have hz : IsPrimitiveRoot z r :=
    IsPrimitiveRoot.of_map_of_injective (f:=j) (by rw [hj]; exact hζ)
      RingOfIntegers.coe_injective
  have he : ρ (σ • z)=ρ z := Ideal.Quotient.eq.mpr (hσ z)
  have hs : z^((hζ.autToPow L σ:ZMod r).val)=σ • z := by
    apply RingOfIntegers.coe_injective
    change j _ = σ ζ
    rw [map_pow,hj,hζ.autToPow_spec L σ]
  apply hζ.autToPow_injective L
  rw [map_one]
  apply Units.ext
  apply ZMod.val_injective
  apply (reduce_primitive ρ hρ hz).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [←map_pow,hs,he,←map_pow]
  have h1 : z^((↑(1:(ZMod r)ˣ):ZMod r).val)=z := by
    apply RingOfIntegers.coe_injective
    change j _ = j z
    rw [map_pow,hj,←map_one (hζ.autToPow L),hζ.autToPow_spec L 1]
    rfl
  rw [h1]

theorem cyclo_index (v : Ideal (𝓞 L)) [v.IsMaximal] (hv : (r:𝓞 L)∉v)
    (P : Ideal (𝓞 M)) [P.IsMaximal] [P.LiesOver v] :
    P.ramificationIdx (𝓞 L)=1 := by
  let : IsGalois L M := IsCyclotomicExtension.isGalois {r} L M
  have hn : (r:𝓞 M)∉P := by
    rw [Ideal.mem_of_liesOver P v,map_natCast] at hv
    exact hv
  rw [←ramificationIdxIn_eq_ramificationIdx v P Gal(M/L),
    ←card_inertia_eq_ramificationIdxIn (G:=Gal(M/L)) v P]
  exact Nat.card_eq_one_iff_exists.mpr ⟨1,fun σ => Subtype.ext (inertia_trivial hn σ.property)⟩

end AstraTame
#print axioms AstraTame.inertia_trivial
#print axioms AstraTame.cyclo_index
