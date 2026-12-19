import ReciprocalSums.RayClassGroups.Sign

/-!
# Transporting absolute inertia between primes over a rational prime
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField Ideal MulAction
open scoped Classical Pointwise Topology
variable {Q P : Ideal ZI} {p : ℕ} {g : GI}

def InQ (Q : Ideal ZI) (g : GI) : Prop :=
  ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t

theorem InQ.conj (h : InQ Q g) (u : GI) : InQ (u • Q) (u*g*u⁻¹) := by
  intro x
  rw [Ideal.Quotient.eq,mem_pointwise_smul_iff_inv_smul_mem,smul_sub,
    mul_smul,mul_smul,inv_smul_smul]
  exact Ideal.Quotient.eq.mp (h _)

theorem InQ.inv (h : InQ Q g) : InQ Q g⁻¹ := by
  intro x
  simpa only [smul_inv_smul] using (h (g⁻¹ • x)).symm

theorem InQ.mul {u : GI} (h : InQ Q g) (hu : InQ Q u) : InQ Q (g*u) :=
  atInertia_mul Q h hu

theorem conjugate_prime [P.IsPrime] [Q.IsPrime] [CharP (ZI ⧸ P) p]
    [CharP (ZI ⧸ Q) p] : ∃ u : GI, u • P=Q := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  let : Algebra.IsInvariant ℤ ZI GI := integer_invariant
  have hh : P.under ℤ=Q.under ℤ := by
    ext x
    rw [mem_under,mem_under,←Ideal.Quotient.eq_zero_iff_mem,
      ←Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk P (x:ZI)=0 ↔ Ideal.Quotient.mk Q (x:ZI)=0
    rw [map_intCast,map_intCast,CharP.intCast_eq_zero_iff _ p,CharP.intCast_eq_zero_iff _ p]
  obtain ⟨u,hu⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G:=GI) P Q hh
  exact ⟨u,hu.symm⟩

theorem at_conj (hg : AtInertia p g) (u : GI) : AtInertia p (u*g*u⁻¹) := by
  obtain ⟨Q,hQ,hc,he⟩ := hg
  refine ⟨u • Q,inferInstance,⟨fun m => ?_⟩,InQ.conj he u⟩
  rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
    mem_pointwise_smul_iff_inv_smul_mem,i_nat,
    ←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ p]

theorem move_inertia [Q.IsPrime] [CharP (ZI ⧸ Q) p] (hg : AtInertia p g) :
    ∃ u : GI, InQ Q (u*g*u⁻¹) := by
  obtain ⟨P,hP,hc,he⟩ := hg
  obtain ⟨u,hu⟩ := conjugate_prime (P:=P) (Q:=Q) (p:=p)
  exact ⟨u,hu ▸ InQ.conj he u⟩

theorem character_conj {G B : Type*} [Group G] [CommGroup B] (χ : G →* B)
    (u x : G) : χ (u*x*u⁻¹)=χ x := by
  rw [map_mul,map_mul,map_inv,mul_comm (χ u),mul_assoc,mul_inv_cancel,mul_one]

theorem fixed_conj {i : ZI} (hi : i^2= -1) (hg : g • i=i) (u : GI) :
    (u*g*u⁻¹) • i=i := by
  have h : (u⁻¹ • i)^2=i^2 := by rw [←i_pow,hi,smul_neg,smul_one]
  have hh : g • (u⁻¹ • i)=u⁻¹ • i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> rw [h] <;> simp only [smul_neg,hg]
  rw [mul_smul,mul_smul,hh,smul_inv_smul]

end ReciprocalSums.RayClassGroups
