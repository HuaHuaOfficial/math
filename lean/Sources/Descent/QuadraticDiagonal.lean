import ReceiverQuadraticOrbit

/-! A diagonal divisor test. If p*y is an algebraic integer and every
p-adic embedding of y is integral, then so is y. The trace dual bounds
all powers at once; no identification of primes with orbits is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraSelmer NumberField Algebra Module
open scoped Classical

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]
local notation "L" => ℚ_[p]
local notation "C" => Ω ℚ_[p]

theorem scalar {n:ℕ} {q:ℚ} (h:IsIntegral ℤ ((p:ℚ)^n*q))
    (hu:IsIntegral ℤ_[p] (algebraMap ℚ L q)) : IsIntegral ℤ q := by
  obtain ⟨a,ha⟩:=IsIntegrallyClosed.isIntegral_iff.mp h
  obtain ⟨r,hr⟩:=IsIntegrallyClosed.isIntegral_iff.mp hu
  have he:(a:ℤ_[p])=(p:ℤ_[p])^n*r:=by
    apply IsFractionRing.injective ℤ_[p] L
    rw [map_intCast,map_mul,map_pow,map_natCast,hr]
    change (a:ℚ)=(p:ℚ)^n*q at ha
    simpa only [map_mul,map_pow,map_natCast,map_intCast] using congrArg (algebraMap ℚ L) ha
  have hd:(a:ZMod (p^n))=0:=by
    let f:ℤ_[p]→+*ZMod (p^n):=PadicInt.toZModPow n
    have hf:f ((p:ℤ_[p])^n)=0:=by
      change (p:ℤ_[p])^n∈RingHom.ker (PadicInt.toZModPow n)
      rw [PadicInt.ker_toZModPow]
      exact Ideal.subset_span rfl
    rw [←map_intCast f a,he,map_mul,hf,zero_mul]
  obtain ⟨b,hb⟩:=(ZMod.intCast_zmod_eq_zero_iff_dvd a (p^n)).mp hd
  rw [hb,map_mul,map_natCast,Nat.cast_pow] at ha
  have h0:(p:ℚ)≠0:=by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact IsIntegrallyClosed.isIntegral_iff.mpr
    ⟨b,mul_left_cancel₀ (pow_ne_zero n h0) ha⟩

scoped instance absolute : Algebra (ℤ_[p]) (Ω ℚ_[p]):=
  ((algebraMap (ℚ_[p]) (Ω ℚ_[p])).comp (algebraMap (ℤ_[p]) (ℚ_[p]))).toAlgebra
def absolute_tower :=
  IsScalarTower.of_algebraMap_eq' (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=Ω ℚ_[p]) rfl
attribute [scoped instance] absolute_tower

theorem moved (x:View L K) {y:K} (hy:IsIntegral ℤ y) :
    IsIntegral ℤ_[p] (x y) :=
  (show IsIntegral ℤ (x y) from hy.map (x.restrictScalars ℤ)).tower_top

theorem trace_test {n:ℕ} {y:K} (hy:IsIntegral ℤ ((p:K)^n*y))
    (he:∀x:View L K,IsIntegral ℤ_[p] (x y)) : IsIntegral ℤ (trace ℚ K y) := by
  apply scalar (p:=p) (n:=n)
  · have h:IsIntegral ℤ (trace ℚ K ((p:K)^n*y)):=Algebra.isIntegral_trace hy
    rw [←show algebraMap ℚ K ((p:ℚ)^n)=(p:K)^n by rw [map_pow,map_natCast],
      ←Algebra.smul_def,map_smul,smul_eq_mul] at h
    exact h
  let f:L→ₐ[ℤ_[p]] C:=
    { toRingHom:=algebraMap L C
      commutes':=fun _=>rfl }
  apply (isIntegral_algHom_iff f f.injective).mp
  change IsIntegral ℤ_[p] (algebraMap L C (algebraMap ℚ L (trace ℚ K y)))
  rw [←IsScalarTower.algebraMap_apply ℚ ℚ_[p] C,
    trace_eq_sum_embeddings]
  exact IsIntegral.sum _ (fun x _=>he x)

theorem integral_test {y:K} (hy:IsIntegral ℤ ((p:K)*y))
    (he:∀x:View L K,IsIntegral ℤ_[p] (x y)) : IsIntegral ℤ y := by
  let b:=integralBasis K
  let b':=(traceForm ℚ K).dualBasis (traceForm_nondegenerate ℚ K) b
  have h:(Algebra.adjoin ℤ {y}).toSubmodule ≤ Submodule.span ℤ (Set.range b'):=by
    unfold b'
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis,
      ← LinearMap.BilinForm.le_flip_dualSubmodule, Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [Algebra.adjoin_eq_span]
    intro z hz
    have hbi:IsIntegral ℤ (b i):=by
      dsimp only [b]
      rw [integralBasis_apply]
      exact RingOfIntegers.isIntegral_coe _
    refine Submodule.mem_one.mpr (IsIntegrallyClosed.isIntegral_iff.mp ?_)
    rw [LinearMap.BilinForm.flip_apply,traceForm_apply]
    induction hz using Submodule.span_induction with
    | mem z hz=>
      obtain ⟨n,rfl⟩:=Submonoid.mem_closure_singleton.mp hz
      apply trace_test (p:=p) (n:=n)
      · simpa only [mul_pow,mul_assoc] using (hy.pow n).mul hbi
      intro x
      rw [map_mul,map_pow]
      exact ((he x).pow n).mul (moved x hbi)
    | zero=>rw [zero_mul,map_zero];exact isIntegral_zero
    | add x z _ _ hx hz=>rw [add_mul,map_add];exact hx.add hz
    | smul c z _ hz=>
      rw [smul_mul_assoc,map_zsmul]
      exact hz.zsmul c
  have := isNoetherian_span_of_finite ℤ (Set.finite_range b')
  exact isIntegral_of_submodule_noetherian (Algebra.adjoin ℤ {y})
    (isNoetherian_of_ker_bot (Submodule.inclusion h) (Submodule.ker_inclusion _ _ h))
    _ (Algebra.subset_adjoin rfl)

#print axioms scalar
#print axioms trace_test
#print axioms integral_test
end DotsCurve.Tower.Binary.Fibre
