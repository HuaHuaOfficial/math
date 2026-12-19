import ReciprocalSums.TraceDivisibility.Correction

/-! The chosen imaginary quadratic field admits an actual dyadic
embedding. No density input and no choice of an auxiliary rank test. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

open Polynomial

theorem dyadic_embedding (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Nonempty (cutField χ →ₐ[ℚ] ℚ_[2]) := by
  let a := -(p:ℚ)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (ι ℚ a) (show 0<2 by decide)
  have he := cut_adjoin χ hd ht
  have hi : IsIntegral ℚ t := IsIntegral.of_pow (n:=2) (by decide) (ht.symm ▸ isIntegral_algebraMap : IsIntegral ℚ (t^2))
  have hm : minpoly ℚ t = X^2-C a := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
      (monic_X_pow_sub_C a (by decide : (2:ℕ)≠0))
    · apply minpoly.dvd
      simpa [sub_eq_zero] using ht
    rw [← IntermediateField.adjoin.finrank hi, ← he, companion_degree hd]
    simp
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp
    ((h.2.2.2.2.2.2 2 h.1.symm).resolve_right (fun hh => hh.1 rfl))
  have hr' : aeval r (minpoly ℚ t)=0 := by
    rw [hm]
    simp [a, ←hr]
  rw [he]
  exact ⟨(AdjoinRoot.liftAlgHom _ _ r hr').comp
    (IntermediateField.adjoinRootEquivAdjoin ℚ hi).symm.toAlgHom⟩

end ReciprocalSums.TraceDivisibility
