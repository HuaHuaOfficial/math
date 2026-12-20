import ReciprocalSums.TameSymbols.Support

/-!
# Counting strict classes by the parities at two tame places

The proof is a bijection of the actual subgroup with two valuation
coordinates. No choice of representatives enters the inverse map.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Arithmetic.Scalar IsDedekindDomain
variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {P Q : HeightOneSpectrum A} {f : K →+* ℚ_[2]} {x y : Classes K}

theorem strict_size (hf : Function.Injective (localize A f))
    (hx : x ∈ strict P Q f) (hy : y ∈ strict P Q f)
    (hpx : V P x≠1) (hqx : V Q x=1)
    (hpy : V P y=1) (hqy : V Q y≠1) :
    Nat.card (strict P Q f)=4 := by
  let u : strict P Q f → Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
    fun z => (V P z.val,V Q z.val)
  have hi : Function.Injective u := fun a b h => Subtype.ext
    (strict_ext hf a.property b.property (congrArg Prod.fst h) (congrArg Prod.snd h))
  have hs : Function.Surjective u := by
    rintro ⟨a,b⟩
    rcases bit_other (b:=a) hpx with rfl|rfl <;> rcases bit_other (b:=b) hqy with rfl|rfl
    · exact ⟨⟨1,(strict P Q f).one_mem⟩,Prod.ext (map_one _) (map_one _)⟩
    · exact ⟨⟨y,hy⟩,Prod.ext hpy rfl⟩
    · exact ⟨⟨x,hx⟩,Prod.ext rfl hqx⟩
    exact ⟨⟨x*y,(strict P Q f).mul_mem hx hy⟩,by simp only [u,map_mul,hpy,hqx,mul_one,one_mul]⟩
  rw [Nat.card_congr (Equiv.ofBijective u ⟨hi,hs⟩),Nat.card_eq_fintype_card]
  decide

end ReciprocalSums.TameSymbols
