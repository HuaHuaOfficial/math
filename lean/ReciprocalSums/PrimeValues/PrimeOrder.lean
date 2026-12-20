import ReciprocalSums.Diophantine.RedTangent

/-! Fixed torsion preserves its exact order under the selected
prime-field reduction, uniformly over all choices above any sufficiently
large rational prime. No assertion about the whole Tate lattice is used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.Shear WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {σ : Γ ℚ} {m : ℚ} {u : ZMod ℓ} [Fact ℓ.Prime]

def chainBound : ℕ → Geom m → ℕ
  | 0,P => pointBound P
  | n+1,P => max (pointBound P) (chainBound n (P+P))

theorem point_le_chain (n : ℕ) (P : Geom m) : pointBound P≤chainBound n P := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem Carried.order {P : Geom m} {Q : Points u} (hc : Carried ρ P Q)
    (h : Residual ℓ σ ρ) (hr : Red ρ (ι ℚ m) u) (hf : act m σ P=P)
    {n : ℕ} (hb : chainBound n P<ℓ)
    (hn : (2^n:ℕ) • P≠0) (hz : (2^(n+1):ℕ) • P=0) :
    addOrderOf Q=2^(n+1) := by
  suffices (2^n:ℕ) • Q≠0 ∧ (2^(n+1):ℕ) • Q=0 from
    addOrderOf_eq_prime_pow this.1 this.2
  induction n generalizing P Q with
  | zero =>
    rw [pow_zero,one_smul] at hn
    rw [Nat.zero_add,pow_one,two_smul] at hz
    rw [pow_zero,one_smul,Nat.zero_add,pow_one,two_smul]
    exact ⟨mt hc.zero_iff.mpr hn,(hc.double h hr hf hb).zero_iff.mp hz⟩
  | succ n ih =>
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
    have hf' : act m σ (P+P)=P+P := by
      change rho m σ (P+P)=P+P
      rw [map_add]
      exact congrArg₂ (· + ·) hf hf
    rw [pow_succ,←smul_smul,two_smul] at hn hz
    constructor
    · rw [pow_succ,←smul_smul,two_smul]
      exact (ih (hc.double h hr hf h₀) hf' h₁ hn hz).1
    · rw [pow_succ,←smul_smul,two_smul]
      exact (ih (hc.double h hr hf h₀) hf' h₁ hn hz).2

end ReciprocalSums.EllipticCurves.TateImage
