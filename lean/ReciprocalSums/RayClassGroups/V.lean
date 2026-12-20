import ReciprocalSums.RayClassGroups.Bits
import ReciprocalSums.LocalFields.OneUnits

/-!
# Cyclic coinvariants cannot account for all unit square classes
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open NumberField ReciprocalSums.OnePlace
open scoped Classical
variable {U : Type*} [CommGroup U]

abbrev V (U : Type*) [CommGroup U] := U ⧸ (powMonoidHom 2 : U →* U).range
abbrev red (U : Type*) [CommGroup U] := QuotientGroup.mk' (powMonoidHom 2 : U →* U).range

theorem red_surj (x : V U) : ∃ u, red U u=x := QuotientGroup.mk'_surjective _ x

theorem red_sq (x : V U) : x*x=1 := by
  obtain ⟨u,rfl⟩ := red_surj x
  rw [←map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨u,pow_two u⟩

def push (F : U →* U) : V U →* V U :=
  QuotientGroup.map _ _ F (by
    rintro _ ⟨u,rfl⟩
    exact ⟨F u,(map_pow _ _ (2:ℕ)).symm⟩)

theorem push_red (F : U →* U) (u : U) : push F (red U u)=red U (F u) := rfl

theorem push_norm (F : U →* U) {m : ℕ}
    (hn : ∀ x, (∏ i ∈ Finset.range m, F^[i] x)=1) (x : V U) :
    (∏ i ∈ Finset.range m, (push F)^[i] x)=1 := by
  obtain ⟨u,rfl⟩ := red_surj x
  have he (i : ℕ) : (push F)^[i] (red U u)=red U (F^[i] u) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,push_red,Function.iterate_succ_apply']
  simp_rw [he]
  rw [←map_prod,hn,map_one]

variable {L : Type*} [Field L] [NumberField L]

theorem bits_injective {t : NumberField.Units.torsion L}
    (ht : ∀ u : NumberField.Units.torsion L, t≠u*u) :
    Function.Injective (fun e => red (𝓞 L)ˣ (unitRep t e)) := by
  intro e f he
  change red (𝓞 L)ˣ (unitRep t e)=red (𝓞 L)ˣ (unitRep t f) at he
  have hf := red_sq (red (𝓞 L)ˣ (unitRep t f))
  rw [←he] at hf
  have hh : red (𝓞 L)ˣ (unitRep t e * unitRep t f)=1 := by
    rw [map_mul,←he,hf]
  have hmem : unitRep t e * unitRep t f ∈ (powMonoidHom 2 : (𝓞 L)ˣ →* (𝓞 L)ˣ).range :=
    (QuotientGroup.eq_one_iff _).mp hh
  obtain ⟨z,hz⟩ := hmem
  exact unit_separate ht e f z (hz.symm.trans (sq z))

theorem coinvariant_obstruction (F : (𝓞 L)ˣ →* (𝓞 L)ˣ) {k : ℕ}
    (hL : 2 * 2^k ≤ Module.finrank ℚ L)
    (hn : ∀ x, (∏ i ∈ Finset.range (2^k), F^[i] x)=1)
    (a : V (𝓞 L)ˣ)
    (ha : ∀ x, ∃ (e : Fin 2) (z : V (𝓞 L)ˣ), x=a^e.val*step (push F) z) :
    False := by
  obtain ⟨g,hg⟩ := step_bound (push F) red_sq k (push_norm F hn) a ha
  obtain ⟨t,ht⟩ := missing_torsion L
  have hs (v : V (𝓞 L)ˣ) : ∃ e, g e=v := hg v
  choose q hq using hs
  have hi : Function.Injective q := (show Function.LeftInverse g q from hq).injective
  have he := (card_bits hL).trans (Fintype.card_le_of_injective _ (hi.comp (bits_injective ht)))
  simp only [Fintype.card_fun,Fintype.card_fin] at he
  have hx : 2^(2^k-1)<(2:ℕ)^(2^k) :=
    Nat.pow_lt_pow_right (by decide) (Nat.sub_lt (by positivity) (by decide))
  exact hx.not_ge he

end ReciprocalSums.RayClassGroups
