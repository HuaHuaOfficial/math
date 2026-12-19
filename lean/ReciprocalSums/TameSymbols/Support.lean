import ReciprocalSums.ScalarActions.Iso

/-!
# The strict subgroup after allowing two additional places

Only the two new valuation parities remain once localization is
injective on the old dyadic subgroup.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Arithmetic.Scalar IsDedekindDomain
open scoped Classical
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

abbrev V (P : HeightOneSpectrum A) : Classes K →* Multiplicative (ZMod 2) :=
  P.valuationOfNeZeroMod 2

def strict (P Q : HeightOneSpectrum A) (f : K →+* ℚ_[2]) : Subgroup (Classes K) :=
  supported K (insert P (insert Q (dyadicPlaces A))) ⊓ (classPush f).ker

variable {P Q : HeightOneSpectrum A} {f : K →+* ℚ_[2]} {x y z : Classes K}

theorem strict_ext (hf : Function.Injective (localize A f))
    (hx : x ∈ strict P Q f) (hy : y ∈ strict P Q f)
    (hP : V P x=V P y) (hQ : V Q x=V Q y) : x=y := by
  have hd := (strict P Q f).div_mem hx hy
  have h : x/y ∈ Dyadic A K := by
    intro v hv
    by_cases hp : v=P
    · subst v
      change V P (x/y)=1
      rw [map_div,hP]
      exact div_eq_one.mpr rfl
    by_cases hq : v=Q
    · subst v
      change V Q (x/y)=1
      rw [map_div,hQ]
      exact div_eq_one.mpr rfl
    exact hd.1 v (by simp [hp,hq,hv])
  have hh : localize A f ⟨x/y,h⟩=1 := hd.2
  have he : (⟨x/y,h⟩ : Dyadic A K)=1 := hf (hh.trans (map_one _).symm)
  exact div_eq_one.mp (congrArg Subtype.val he)

theorem bit_other {a b : Multiplicative (ZMod 2)} (ha : a≠1) : b=1 ∨ b=a := by
  revert a b
  decide

theorem strict_four (hf : Function.Injective (localize A f))
    (hx : x ∈ strict P Q f) (hy : y ∈ strict P Q f)
    (hpx : V P x≠1) (hqx : V Q x=1)
    (hpy : V P y=1) (hqy : V Q y≠1) (hz : z ∈ strict P Q f) :
    z=1 ∨ z=x ∨ z=y ∨ z=x*y := by
  rcases bit_other (b:=V P z) hpx with hp|hp <;>
    rcases bit_other (b:=V Q z) hqy with hq|hq
  · exact Or.inl (strict_ext hf hz (strict P Q f).one_mem
      (hp.trans (map_one _).symm) (hq.trans (map_one _).symm))
  · exact Or.inr (Or.inr (Or.inl (strict_ext hf hz hy (hp.trans hpy.symm) hq)))
  · exact Or.inr (Or.inl (strict_ext hf hz hx hp (hq.trans hqx.symm)))
  exact Or.inr (Or.inr (Or.inr (strict_ext hf hz ((strict P Q f).mul_mem hx hy)
    (by rw [map_mul,hpy,mul_one,hp]) (by rw [map_mul,hqx,one_mul,hq]))))

end ReciprocalSums.TameSymbols
