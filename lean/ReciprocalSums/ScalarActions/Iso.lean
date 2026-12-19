import ReciprocalSums.ScalarActions.Witness
import ReciprocalSums.QuadraticOrders.OrderLocal

/-!
# Scalar localization is an isomorphism at a dyadic place

Both groups are the actual multiplicative squareclass quotients. The
domain is Mathlib's Selmer subgroup with support the primes over 2.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open ReciprocalSums.QuadraticOrders
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {p : ℕ} {r ω : A}
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

theorem bijective_at (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p)
    (hr : r^2=-(p:A)) (hw : 2*ω=1+r)
    {g : A →+* ℤ_[2]} (hw' : (2:ℤ_[2])∣g ω)
    (f : K →+* ℚ_[2]) (hf : ∀ x : A, f (algebraMap A K x)=(g x:ℚ_[2])) :
    Nat.card (Dyadic A K)=8 ∧ Function.Bijective (localize A f) := by
  obtain ⟨hfin,hbound⟩ := scalar_bound K hp (by omega) hr hw
  obtain ⟨x,y,_,hxy,h1,he⟩ := local_generator hp hm hp7 hr hw hw'
  rw [←hf] at h1 he
  have hd : y∣(2:A)^Fintype.card (ClassGroup A) := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
  have hs := global_surjective f hd h1 he
  have hc := Nat.le_antisymm (hbound.trans_eq slots_card.symm)
    (Nat.card_le_card_of_surjective _ hs)
  have hb := (Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc⟩
  refine ⟨hc.trans slots_card,?_,?_⟩
  · intro z w hz
    exact hb.1 (congrArg bitMap hz)
  intro u
  obtain ⟨z,hz⟩ := hs (bitMap u)
  exact ⟨z,bitMap_injective hz⟩

theorem scalar_iso (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p)
    (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    Nat.card (Dyadic A K)=8 ∧ ∃ f : K →+* ℚ_[2], Function.Bijective (localize A f) := by
  obtain ⟨g,hg,hd⟩ := even_embedding hp (by omega) hr hw
  let u := (algebraMap ℤ_[2] ℚ_[2]).comp g
  have hu : Function.Injective u := (IsFractionRing.injective ℤ_[2] ℚ_[2]).comp hg
  let f : K →+* ℚ_[2] := IsFractionRing.lift hu
  have hf (x : A) : f (algebraMap A K x)=(g x:ℚ_[2]) := IsFractionRing.lift_algebraMap hu x
  obtain ⟨hc,hb⟩ := bijective_at hp hm hp7 hr hw hd f hf
  exact ⟨hc,f,hb⟩

end ReciprocalSums.Arithmetic.Scalar
