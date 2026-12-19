import ReciprocalSums.Frobenius.InertiaAdjust
import ReciprocalSums.Frobenius.InertiaResidue

/-! An actual inertia automorphism negating the square root of p. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise Topology
variable {p : ℕ} {r : ZI}

def AtInertia (p : ℕ) (σ : GI) : Prop :=
  ∃ Q : Ideal ZI, Q.IsPrime ∧ CharP (ZI ⧸ Q) p ∧
    ∀ x : ZI, Ideal.Quotient.mk Q (σ • x)=Ideal.Quotient.mk Q x

theorem prime_above (hp : p.Prime) :
    ∃ Q : Ideal ZI, Q.IsPrime ∧ CharP (ZI ⧸ Q) p := by
  have : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have hk : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hs : Ideal.under ℤ (⊥ : Ideal ZI) ≤ RingHom.ker f := by
    intro x hx
    have hx' : algebraMap ℤ ZI x=0 := hx
    have he : x=0 := (FaithfulSMul.algebraMap_injective ℤ ZI)
      (hx'.trans (map_zero _).symm)
    rw [he]
    exact Ideal.zero_mem _
  obtain ⟨Q,_,hQ,hker⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) ⊥ hs
  refine ⟨Q,hQ,⟨fun n => ?_⟩⟩
  rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem,←map_natCast (algebraMap ℤ ZI)]
  change (n:ℤ) ∈ Q.under ℤ ↔ _
  rw [hker,RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ p]

theorem inertia_flip (hp : p.Prime) (hr : r^2=(p:ZI)) :
    ∃ σ : GI, AtInertia p σ ∧ σ • r= -r := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  have hH : IsOpen (stabilizer GI r : Set GI) := stabilizer_isOpen GI r
  have : CompactSpace (stabilizer GI r) :=
    isCompact_iff_compactSpace.mp ((stabilizer GI r).isClosed_of_isOpen hH).isCompact
  obtain ⟨τ,ht⟩ := root_flip hp hr
  obtain ⟨Q,hQ,hpQ⟩ := prime_above hp
  obtain ⟨u,hu⟩ := inertia_adjust (stabilizer GI r) Q τ
    (fun _ hx => residue_sign hp hr ht hx Q)
  refine ⟨τ*u.val,⟨Q,hQ,hpQ,hu⟩,?_⟩
  rw [mul_smul,show u.val • r = r from u.property,ht]

end ReciprocalSums.Frobenius
