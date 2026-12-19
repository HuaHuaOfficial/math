import ReciprocalSums.TateRepresentations.TateCyclo

/-! Inertness in the given quadratic cut is also a concrete
non-square condition in the prime field. The cut, sign, and prime
above each rational prime are the same ones used in the test. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center ReciprocalSums.Frobenius NumberField
open scoped Classical
variable {χ : Quad ℚ} {σ : Γ ℚ} {p ℓ : ℕ} [Fact ℓ.Prime]

theorem inert_residue (hp : 0<p) (hl : 2<ℓ) (hb : p<ℓ)
    (hχ : Cuts (-(p:ℚ)) χ) (hσ : AbsoluteFrob ℓ σ) (hs : χ σ= -1) :
    ¬ IsSquare (-(p:ZMod ℓ)) := by
  obtain ⟨r,_,hr,ha⟩ := hχ
  have hr' : r^2 = -(p:Ω ℚ) := by simpa using hr
  have hi : IsIntegral ℤ r := IsIntegral.of_pow (by decide : 0<2)
    (by rw [hr']; exact (isIntegral_natCast (R:=ℤ) p).neg)
  let x : ZI := ⟨r,hi⟩
  have hx : x^2 = -(p:ZI) := by
    apply RingOfIntegers.ext
    change (algebraMap ZI AA) (x^2) = (algebraMap ZI AA) (-(p:ZI))
    rw [map_pow,map_neg,map_natCast]
    exact hr'
  have he : σ • x = -x := by
    apply RingOfIntegers.ext
    change σ r = -r
    rw [ha,hs,ReciprocalSums.Selmer.sign_neg_one,neg_one_mul]
  obtain ⟨Q,hQ,hchar,hQσ⟩ := hσ
  let _ : Q.IsPrime := hQ
  let _ : CharP (ZI ⧸ Q) ℓ := hchar
  let ρ := Ideal.Quotient.mk Q
  have hpow : (ρ x)^ℓ = -(ρ x) := by rw [←hQσ,he,map_neg]
  have hx' : (ρ x)^2 = -(p : ZI ⧸ Q) := by rw [←map_pow,hx,map_neg,map_natCast]
  have hn : ρ x ≠ 0 := by
    intro h
    have h0 : (p:ZI ⧸ Q)=0 := by simpa [h] using hx'.symm
    exact hb.not_ge (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff _ ℓ p).mp h0))
  intro hsq
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hsq
  let f := ZMod.castHom (dvd_refl ℓ) (ZI ⧸ Q)
  have ht' : (ρ x)^2 = (f t)^2 := by rw [hx',←map_pow,←ht,map_neg,map_natCast]
  have hf : f t ^ ℓ = f t := by rw [←map_pow,ZMod.pow_card]
  have hfix : (ρ x)^ℓ = ρ x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with h|h
    · rw [h,hf]
    · rw [h,←frobenius_def,map_neg,frobenius_def,hf]
  apply minus_ne_one (A:=ZI ⧸ Q) hl
  apply mul_right_cancel₀ hn
  rw [neg_one_mul,one_mul,←hpow,hfix]

end ReciprocalSums.EllipticCurves.TateImage
