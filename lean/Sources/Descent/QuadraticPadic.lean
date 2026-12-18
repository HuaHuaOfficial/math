import ReceiverQuadraticValue
import ReceiverQuadraticFree

/-! Norm index two over any finite p-adic field, including wildly ramified
2-adic fields, without local class field theory or an invariant map. -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section
namespace DotsCurve.Tower.Binary.Branch
open AstraScalar Ideal IsLocalRing Module
open scoped Classical

variable {p d:ℕ} [Fact p.Prime]

theorem finite_base (x:ℤ_[p]) (hx:x≠0) : 0<Nat.card (Disc.modBy x) := by
  obtain ⟨n,u,h⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx
    PadicInt.irreducible_p
  let f:ℤ_[p]→+*ZMod (p^n):=PadicInt.toZModPow n
  have e:=RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  unfold Disc.modBy
  rw [h,Ideal.span_singleton_mul_left_unit u.isUnit,←PadicInt.ker_toZModPow,
    Nat.card_congr e.toEquiv,Nat.card_zmod]
  exact pow_pos (Fact.out : p.Prime).pos _

theorem upper {S:Type} [CommRing S] [IsDomain S] [CharZero S]
    [IsDedekindDomain S] [Algebra ℤ_[p] S] (b:Basis (Fin d) ℤ_[p] S) :
    IsDiscreteValuationRing S ∧ IsAdicComplete (Ideal.span {(p:S)}) S ∧
      ¬IsUnit (p:S) ∧ ∀n:ℕ,n≠0→Finite (Disc.modBy (n:S)) := by
  have hp0:(p:S)≠0:=by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : IsAdicComplete (Ideal.span {(p:ℤ_[p])}) ℤ_[p]:=by
    rw [←PadicInt.maximalIdeal_eq_span_p];infer_instance
  have : IsAdicComplete (Ideal.span {(p:S)}) S:=by
    simpa only [map_natCast] using free_complete b (p:ℤ_[p])
  have hfin (n:ℕ) (hn:n≠0) : Finite (Disc.modBy (n:S)):=by
    unfold Disc.modBy
    apply Nat.finite_of_card_ne_zero
    have hv:=quotient_size b (n:ℤ_[p])
    rw [map_natCast] at hv
    rw [hv]
    exact pow_ne_zero _ (finite_base _ (by exact_mod_cast hn : (n:ℤ_[p])≠0)).ne'
  have : Finite (S ⧸ Ideal.span {(p:S)}):=hfin _ (Fact.out : p.Prime).ne_zero
  letI : IsLocalRing S:=local_domain (Ideal.span {(p:S)})
  have hJ:Ideal.span {(p:S)} ≤ maximalIdeal S:=by
    rw [←IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact HenselianRing.jac
  have hp:(p:S)∈maximalIdeal S:=hJ (Ideal.subset_span rfl)
  have hn:¬IsField S:=by
    intro h
    rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp h,Ideal.mem_bot] at hp
    exact hp0 hp
  letI : IsDiscreteValuationRing S:=
    ((IsDiscreteValuationRing.TFAE S hn).out 3 1).mp (inferInstance : IsDedekindDomain S)
  exact ⟨inferInstance,inferInstance,hp,hfin⟩

theorem count_integral {S:Type} [CommRing S] [IsDomain S] [CharZero S]
    [IsDedekindDomain S] [Algebra ℤ_[p] S] (L:Type) [Field L]
    [Algebra S L] [IsFractionRing S L] (b:Basis (Fin d) ℤ_[p] S) :
    Nat.card (Classes L)=4*Nat.card (Disc.modBy (2:ℤ_[p]))^d := by
  have hp0:(p:S)≠0:=by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨hd,hc,hp,hfin⟩:=upper b
  have : Finite (Disc.modBy (4*(p:S))):=by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      hfin (4*p) (mul_ne_zero (by decide) (Fact.out : p.Prime).ne_zero)
  rw [Disc.size L hp0 hp]
  have hf:=quotient_size b (2:ℤ_[p])
  rw [map_ofNat] at hf
  exact congrArg (4*·) hf

theorem count (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    Nat.card (Classes K)=4*Nat.card (Disc.modBy (2:ℤ_[p]))^(Module.finrank ℚ_[p] K) := by
  have : CharZero K:=charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  letI : Algebra ℤ_[p] K:=
    ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] K:=IsScalarTower.of_algebraMap_eq' rfl
  have : Module.IsTorsionFree ℤ_[p] K:=.trans_faithfulSMul ℤ_[p] ℚ_[p] K
  let S:=integralClosure ℤ_[p] K
  have : IsFractionRing S K:=IsIntegralClosure.isFractionRing_of_finite_extension
    ℤ_[p] ℚ_[p] K S
  have : IsDedekindDomain S:=IsIntegralClosure.isDedekindDomain ℤ_[p] ℚ_[p] K S
  have : Module.Finite ℤ_[p] S:=IsIntegralClosure.finite ℤ_[p] ℚ_[p] K S
  have : Module.Free ℤ_[p] S:=IsIntegralClosure.module_free ℤ_[p] ℚ_[p] K S
  exact count_integral K (Module.finBasisOfFinrankEq ℤ_[p] S
    (IsIntegralClosure.rank ℤ_[p] ℚ_[p] K S))

theorem odd_count (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (ho:p≠2) :
    Nat.card (Classes K)=4 := by
  have hc:p.Coprime 2:=(Nat.coprime_primes (Fact.out : p.Prime) Nat.prime_two).mpr ho
  have hu:IsUnit (2:ℤ_[p]):=by
    simpa using PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hc)
  have : Subsingleton (Disc.modBy (2:ℤ_[p])):=
    Ideal.Quotient.subsingleton_iff.mpr (Ideal.span_singleton_eq_top.mpr hu)
  rw [count p K,Nat.card_unique,one_pow,mul_one]

theorem local_index (p:ℕ) [Fact p.Prime] (K:Type) [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : IndexTwo K := by
  have : CharZero K:=charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  intro a _ ha
  have : Fact (¬IsSquare a):=⟨ha⟩
  let L:=QuadraticAlgebra K a 0
  let x:L:=QuadraticAlgebra.omega
  have hx:x^2=algebraMap K L a:=by
    dsimp only [x,L]
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have : Module.Finite ℚ_[p] L:=Module.Finite.trans K L
  apply index_of_counts ha hx
  · rw [count p K,count p L,←Module.finrank_mul_finrank ℚ_[p] K L,
      Algebra.IsQuadraticExtension.finrank_eq_two K L,pow_mul]
    ring
  rw [count p K]
  exact mul_pos (by decide) (pow_pos (finite_base _ two_ne_zero) _)

#print axioms finite_base
#print axioms upper
#print axioms count_integral
#print axioms count
#print axioms odd_count
#print axioms local_index
end DotsCurve.Tower.Binary.Branch
