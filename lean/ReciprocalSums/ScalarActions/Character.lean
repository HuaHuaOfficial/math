import ReciprocalSums.ScalarActions.Cut
import ReciprocalSums.Arithmetic.Restriction

/-!
# Localization of continuous quadratic characters

The global condition is Mathlib's dyadically supported squareclass
condition pulled back by the continuous Kummer isomorphism.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.EllipticCurves.Center (cutField)
open scoped Classical
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem restrict_class (f : K →+* L) (x : Classes K) :
    ReciprocalSums.Selmer.restrict f (squareEquiv K x)=squareEquiv L (classPush f x) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Squares K) x
  change ReciprocalSums.Selmer.restrict f (character u)=character (Units.map f.toMonoidHom u)
  apply (((cuts_character u).restrict f).eq_iff (cuts_character _)).mpr
  change IsSquare (f (u:K)/f (u:K))
  rw [div_self ((map_ne_zero_iff _ f.injective).mpr u.ne_zero)]
  exact IsSquare.one

def dyadicCharacters (A K : Type*) [CommRing A] [IsDedekindDomain A]
    [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K] : Subgroup (Quad K) :=
  (Dyadic A K).map (squareEquiv K).toMonoidHom

theorem character_unique {A : Type*} [CommRing A] [IsDedekindDomain A]
    [Algebra A K] [IsFractionRing A K] (f : K →+* ℚ_[2])
    (hf : Function.Bijective (localize A f)) (ψ : Quad ℚ_[2]) :
    ∃! χ : Quad K, χ ∈ dyadicCharacters A K ∧ ReciprocalSums.Selmer.restrict f χ=ψ := by
  obtain ⟨x,hx⟩ := hf.2 ((squareEquiv ℚ_[2]).symm ψ)
  have h : ReciprocalSums.Selmer.restrict f (squareEquiv K x.val)=ψ := by
    rw [restrict_class]
    change squareEquiv ℚ_[2] (localize A f x)=ψ
    rw [hx,MulEquiv.apply_symm_apply]
  refine ⟨squareEquiv K x.val,⟨⟨x.val,x.property,rfl⟩,h⟩,?_⟩
  rintro χ ⟨⟨y,hy,rfl⟩,he⟩
  change ReciprocalSums.Selmer.restrict f (squareEquiv K y)=ψ at he
  rw [restrict_class] at h he
  have hi : localize A f ⟨y,hy⟩=localize A f x :=
    (squareEquiv ℚ_[2]).injective (he.trans h.symm)
  exact congrArg (fun z : Dyadic A K => squareEquiv K z.val) (hf.1 hi)

theorem cut_character_unique {p : ℕ} {χ : Quad ℚ} (hp : p.Prime) (hm : p%16=7)
    (hp7 : 7<p) (hχ : Cuts (-(p:ℚ)) χ) :
    letI := cut_number_field hχ
    let K := cutField χ
    ∀ (f : K →+* ℚ_[2]) (ψ : Quad ℚ_[2]),
      ∃! η : Quad K, η ∈ dyadicCharacters (𝓞 K) K ∧ ReciprocalSums.Selmer.restrict f η=ψ := by
  let := cut_number_field hχ
  obtain ⟨_,_,_,_,hb⟩ := cut_localization hp hm hp7 hχ
  exact fun f => character_unique f (hb f)

end ReciprocalSums.Arithmetic.Scalar
