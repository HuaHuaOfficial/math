import ReciprocalSums.QuadraticOrders.OrderSplit

/-!
# At most two places of the order lie above the rational prime 2
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open Ideal IsDedekindDomain HeightOneSpectrum ReciprocalSums.QuadraticOrders
open scoped Classical

def dyadicPlaces (A : Type*) [CommRing A] : Set (HeightOneSpectrum A) :=
  {v | (2:A) ∈ v.asIdeal}

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

theorem dyadic_factor (v : HeightOneSpectrum A) {I : Ideal A}
    (hI : absNorm I=2) (hd : v.asIdeal ∣ I) : v.asIdeal=I := by
  obtain ⟨J,hJ⟩ := hd
  rw [hJ,map_mul] at hI
  have hv : absNorm v.asIdeal≠1 :=
    fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hj : absNorm J=1 := by
    have h : absNorm J≠0 := by intro hz;rw [hz,mul_zero] at hI;contradiction
    have ht : absNorm v.asIdeal≠0 := by intro hz;rw [hz,zero_mul] at hI;contradiction
    nlinarith [show 2≤absNorm v.asIdeal by omega,Nat.pos_of_ne_zero h]
  rw [hJ,absNorm_eq_one_iff.mp hj,←Ideal.one_eq_top,mul_one]

variable [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p : ℕ} {r ω : A}

theorem places_two (hp : p.Prime) (hm : p%8=7) (hr : r^2=-(p:A))
    (hw : 2*ω=1+r) :
    Finite (dyadicPlaces A) ∧ Nat.card (dyadicPlaces A) ≤ 2 := by
  have hv (v : dyadicPlaces A) :
      v.val.asIdeal=dyadic ω ∨ v.val.asIdeal=dyadic (1-ω) := by
    have hd : v.val.asIdeal∣dyadic ω*dyadic (1-ω) := by
      rw [dyadic_mul (omega_even hm hr hw),Ideal.dvd_span_singleton]
      exact v.property
    obtain ⟨hn,hn'⟩ := dyadic_norm hp hm hr hw
    exact (v.val.prime.dvd_or_dvd hd).imp (dyadic_factor _ hn) (dyadic_factor _ hn')
  let f : dyadicPlaces A → Bool := fun v => decide (v.val.asIdeal=dyadic ω)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    by_cases hx : x.val.asIdeal=dyadic ω
    · have hy : y.val.asIdeal=dyadic ω := of_decide_eq_true (he.symm.trans (decide_eq_true hx))
      exact hx.trans hy.symm
    have hy : y.val.asIdeal≠dyadic ω := fun h => hx (of_decide_eq_true (he.trans (decide_eq_true h)))
    exact ((hv x).resolve_left hx).trans ((hv y).resolve_left hy).symm
  exact ⟨Finite.of_injective f hi,
    (Nat.card_le_card_of_injective f hi).trans_eq (show Nat.card Bool=2 by simp)⟩

end ReciprocalSums.Arithmetic.Scalar
