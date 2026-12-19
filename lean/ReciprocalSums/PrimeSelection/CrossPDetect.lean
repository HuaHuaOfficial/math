import ReciprocalSums.PrimeSelection.CrossPGovern
import ReciprocalSums.WeilPairing.Full
import ReciprocalSums.Frobenius.FrobOver
import ReciprocalSums.RayClassGroups.Move

/-! Realize the prescribed absolute Frobenius on the actual completion
map (no independent choice of local and global marks). -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.DescentCohomology.Tame ReciprocalSums.WeilPairing.FixedOdd
open MulAction Ideal
open scoped Classical Topology Pointwise
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {a c : Mark} {h : G → Scalar}

theorem Governs.detect {p:ℕ} [hp:Fact p.Prime] {g:G}
    (hh : Governs a c h) (hf : AbsoluteFrob p g)
    (ha : code a g=0) (hc : code c g=0) (he : h g=1)
    (t : G) : ∃ f:Γ ℚ_[p], h (atVertex p t f)=1 := by
  obtain ⟨P,hP,h₁,hF⟩ := hf
  obtain ⟨Q,hQ,h₂,i,hb⟩ := branch (r:=p) t
  have hs : g∈stabilizer GI P := by
    apply mem_stabilizer_iff.mpr
    have e (x:ZI) : g • x∈P ↔ x∈P := by
      rw [←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,hF]
      exact pow_eq_zero_iff hp.out.ne_zero
    ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem]
    simpa only [smul_inv_smul] using (e (g⁻¹ • x)).symm
  obtain ⟨u,hu⟩ := ReciprocalSums.RayClassGroups.conjugate_prime (P:=P) (Q:=Q) (p:=p)
  have hu' : u*g*u⁻¹∈stabilizer GI Q := by
    apply mem_stabilizer_iff.mpr
    rw [←hu,mul_smul,inv_smul_smul,mul_smul,mem_stabilizer_iff.mp hs]
  rw [hb.full] at hu'
  obtain ⟨f,hf⟩ := hu'
  refine ⟨f,?_⟩
  change atVertex p t f=u*g*u⁻¹ at hf
  rw [hf,hh.conj ha hc,he]

end ReciprocalSums.CrossPrime.Govern
