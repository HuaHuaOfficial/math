import AstraRamNumber

/-!
# A negative primary element cannot acquire a square root
# in an extension unramified over the rational prime 2

At a chosen prime P over 2, a square root t of −a would put 1+t in P.
Squaring and using a ≡ 1 mod 4 then puts 2 in P².
-/
noncomputable section
namespace AstraTame
open NumberField Ideal
open scoped Classical

theorem negative_primary {A : Type*} [CommRing A] {P : Ideal A} [hP : P.IsPrime]
    (h2 : (2:A) ∈ P) (hne : (2:A) ∉ P^2) {a t : A}
    (ha : (8:A)∣a-1) (ht : t^2= -a) : False := by
  obtain ⟨b,hb⟩ := ha
  have hp : (1+t)^2 ∈ P := by
    rw [show (1+t)^2=2*(t-4*b) by linear_combination ht - hb]
    exact Ideal.mul_mem_right _ _ h2
  have h : 1+t ∈ P := hP.mem_of_pow_mem _ hp
  have hq : (1+t)^2 ∈ P^2 := by rw [sq,sq];exact Ideal.mul_mem_mul h h
  have hu : 2*(1+t) ∈ P^2 := by rw [sq];exact Ideal.mul_mem_mul h2 h
  have hv : a-1 ∈ P^2 := by
    rw [hb,show (8:A)*b=2*(2*(2*b)) by ring,sq]
    exact Ideal.mul_mem_mul h2 (Ideal.mul_mem_right _ _ h2)
  apply hne
  rw [show (2:A)=2*(1+t)-(1+t)^2-(a-1) by linear_combination ht]
  exact (P^2).sub_mem ((P^2).sub_mem hu hq) hv

theorem prime_two_simple {L : Type} [Field L] [NumberField L]
    (hu : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)})) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ (2:𝓞 L) ∈ P ∧ (2:𝓞 L) ∉ P^2 := by
  let p := span {(2:ℤ)}
  have hp : p≠⊥ := mt span_singleton_eq_bot.mp (by norm_num)
  have hp' : p.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2:ℤ)≠0)).mpr (by norm_num)
  have : p.IsMaximal := hp'.isMaximal hp
  obtain ⟨P,hP,ho⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S:=𝓞 L) p
  have hl : p.map (algebraMap ℤ (𝓞 L))≤P :=
    map_le_iff_le_comap.mpr (Ideal.over_def P p).le
  have hm : p.map (algebraMap ℤ (𝓞 L))=span {(2:𝓞 L)} := by
    rw [show p=span {(2:ℤ)} from rfl,Ideal.map_span,Set.image_singleton,map_ofNat]
  refine ⟨P,hP.isPrime,by rw [←Ideal.span_singleton_le_iff_mem];exact hm.symm.trans_le hl,?_⟩
  intro h
  exact (ramificationIdx'_ne_one_iff hl).mpr
    (by rw [hm,Ideal.span_singleton_le_iff_mem];exact h)
    ((ramificationIdx'_eq_ramificationIdx p P hp).trans (hu.ramificationIdx_eq_one ho))

theorem no_negative {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (hu : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    {a : 𝓞 K} (ha : (8:𝓞 K)∣a-1) : ¬IsSquare (algebraMap K L (-(a:K))) := by
  intro h
  obtain ⟨P,hP,h2,hne⟩ := prime_two_simple hu
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp h
  let b := algebraMap (𝓞 K) (𝓞 L) a
  have ht' : t^2= -(b:L) := by rw [←ht,map_neg];rfl
  have htI : IsIntegral ℤ t := IsIntegral.of_pow (show 0<2 by decide) (ht'.symm ▸ b.property.neg)
  let u : 𝓞 L := ⟨t,htI⟩
  have hb : (8:𝓞 L)∣b-1 := by
    simpa only [map_sub,map_ofNat,map_one,b] using map_dvd (algebraMap (𝓞 K) (𝓞 L)) ha
  exact negative_primary h2 hne hb (show u^2= -b from RingOfIntegers.ext ht')

end AstraTame
#print axioms AstraTame.negative_primary
#print axioms AstraTame.prime_two_simple
#print axioms AstraTame.no_negative
