import ReciprocalSums.Descent.QuadraticForms.Index
import ReciprocalSums.Descent.QuadraticForms.Disc

/-! The exact squareclass size of the fraction field of a complete
mixed-characteristic DVR, derived directly from integral reduction.
No ramification index, residual embedding or local symbol is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Disc
open ReciprocalSums.Arithmetic.Scalar Ideal IsLocalRing IsDiscreteValuationRing
open scoped Classical

variable {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {t x:R}
local notation "ι" => algebraMap R K

theorem square_closed (K:Type) [Field K] [Algebra R K] [IsFractionRing R K] (x:R) :
    IsSquare (algebraMap R K x) ↔ IsSquare x := by
  refine ⟨?_,fun h=>h.map _⟩
  rintro ⟨y,hy⟩
  rcases ValuationRing.isInteger_or_isInteger R y with ⟨a,ha⟩|⟨a,ha⟩
  · exact ⟨a,IsFractionRing.injective R K (by rw [map_mul,ha,hy])⟩
  · refine ⟨x*a,IsFractionRing.injective R K ?_⟩
    rw [map_mul,map_mul,ha,hy]
    by_cases hz:y=0
    · simp [hz]
    rw [mul_assoc y y y⁻¹,mul_inv_cancel₀ hz,mul_one]

def unitsToSquare (R K:Type) [CommRing R] [Field K] [Algebra R K] :
    Rˣ →* Classes K := (classMap K).comp (Units.map (algebraMap R K).toMonoidHom)

theorem units_kernel : (unitsToSquare R K).ker=(powMonoidHom 2:Rˣ→*Rˣ).range := by
  ext u
  rw [MonoidHom.mem_ker,unitsToSquare,MonoidHom.comp_apply,cls_one,square_of_unit]
  exact square_closed K (u:R)

private theorem witness {C:Type} [Group C] (A:Subgroup C) {d v:C}
    (he:d*d=1) (hv:v∈A) (n:ℤ) : v*d^n*d∈A ∨ v*d^n∈A := by
  have hev (k:ℤ) : d ^ (2*k)=1:=by
    rw [zpow_mul,show d^(2:ℤ)=1 by simpa only [zpow_ofNat,sq] using he,one_zpow]
  rcases Int.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · right
    rw [hk,←two_mul,hev,mul_one]
    exact hv
  · left
    rw [hk,zpow_add,hev,one_mul,zpow_one,mul_assoc,he,mul_one]
    exact hv

theorem valuation_index (R K:Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] :
    (unitsToSquare R K).range.index=2 := by
  obtain ⟨p,hp⟩:=exists_irreducible R
  let d:=Units.mk0 (algebraMap R K p) (show algebraMap R K p≠0 by simpa using hp.ne_zero)
  have he:classMap K d*classMap K d=1:=by
    rw [←map_mul,cls_one]
    exact ⟨(d:K),rfl⟩
  apply (Subgroup.index_eq_two_iff_exists_notMem_and).mpr
  refine ⟨classMap K d,?_,?_⟩
  · rintro ⟨u,hu⟩
    have hh:classMap K (Units.map (algebraMap R K).toMonoidHom u)=classMap K d:=hu
    have hs:IsSquare (algebraMap R K (u:R)*algebraMap R K p):=(cls_eq _ d).mp hh
    rw [←map_mul,square_closed K] at hs
    have hirr:Irreducible ((u:R)*p):=(irreducible_isUnit_mul u.isUnit).mpr hp
    obtain ⟨a,ha⟩:=hs
    have hup:IsUnit a:=hirr.isUnit_of_mul_self_dvd ⟨1,by rw [ha,mul_one]⟩
    exact hirr.not_isUnit (ha.symm ▸ hup.mul hup)
  intro z
  obtain ⟨w,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) z
  obtain ⟨n,u,h⟩:=exists_units_eq_smul_zpow_of_irreducible hp w.ne_zero
  let v:=Units.map (algebraMap R K).toMonoidHom u
  have hw:w=v*d^n:=by
    apply Units.ext
    rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
    change (w:K)=algebraMap R K (u:R)*(algebraMap R K p)^n
    rw [h,Units.smul_def,Algebra.smul_def]
  change (classMap K w*classMap K d∈_) ∨ (classMap K w∈_)
  rw [hw,map_mul,map_zpow]
  exact witness (unitsToSquare R K).range he (show classMap K v∈_ from ⟨u,rfl⟩) n

theorem size (K:Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [CharZero R] [HenselianRing R (Ideal.span {t})]
    (ht:t≠0) (hu:¬IsUnit t) [Finite (modBy (4*t))] :
    Nat.card (Classes K)=4*Nat.card (modBy (2:R)) := by
  have h:=(unitsToSquare R K).range.index_mul_card
  rw [valuation_index,←Subgroup.index_ker,units_kernel,unit_size ht hu] at h
  rw [←h]
  ring

end ReciprocalSums.EllipticCurves.Tower.Binary.Disc
