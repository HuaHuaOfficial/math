import ReciprocalSums.RayClassGroups.Reduced
import ReciprocalSums.RayClassGroups.RootLift

/-!
# Galois-invariant residues in the split base are idempotent

Every absolute Frobenius at two fixes the split quadratic base, since
the residue of its integral generator is either zero or one.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField IntermediateField
open scoped Classical Pointwise
variable {δ ω : ZI} {d : ℕ}

theorem char_two (Q : Ideal ZI) [Q.IsPrime] (h2 : (2:ZI)∈Q) : CharP (ZI ⧸ Q) 2 := by
  have h : (2:ZI ⧸ Q)=0 := by
    rw [←map_ofNat (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  apply CharP.mk
  intro n
  have hh : (n:ZI ⧸ Q)=(n%2:ℕ) := by
    nth_rw 1 [←Nat.mod_add_div n 2]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,h,zero_mul,add_zero]
  rw [hh]
  rcases Nat.mod_two_eq_zero_or_one n with he|he
  · rw [he,Nat.cast_zero];exact iff_of_true rfl (Nat.dvd_of_mod_eq_zero he)
  rw [he,Nat.cast_one]
  exact iff_of_false one_ne_zero (by omega)

theorem split_frob (hδ : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (ha : (2:ZI)∣ω*(1-ω))
    (Q : Ideal ZI) [hQ : Q.IsPrime] (h2 : (2:ZI)∈Q) :
    ∃ g : GI, g∈base δ ∧
      ∀ x : ZI, Ideal.Quotient.mk Q (g • x)=(Ideal.Quotient.mk Q x)^2 := by
  let : CharP (ZI ⧸ Q) 2 := char_two Q h2
  obtain ⟨g,hg⟩ := abs_frob_at (p:=2) Q
  refine ⟨g,?_,hg⟩
  by_contra hn
  have h := hg ω
  rw [omega_other hδ hw hn,←map_pow,Ideal.Quotient.eq] at h
  have h₁ := Q.mem_of_dvd ha h2
  apply hQ.ne_top
  apply (Ideal.eq_top_iff_one _).mpr
  rw [show (1:ZI)=1-ω-ω^2-ω*(1-ω)+2*ω by ring]
  exact Q.add_mem (Q.sub_mem h h₁) (Q.mul_mem_right _ h2)

theorem dyadic_idempotent {L : IntermediateField ℚ AA} [NumberField L]
    (hun : Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}))
    (hδ : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (ha : (2:ZI)∣ω*(1-ω))
    {a : 𝓞 L} (hg : ∀ g∈base δ,
      (2:ZI)∣g • algebraMap (𝓞 L) ZI a-algebraMap (𝓞 L) ZI a) :
    (2:𝓞 L)∣a*(1-a) := by
  refine dyadic_detect hun ?_
  intro P hP hp
  obtain ⟨Q,hQ,he⟩ := P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=ZI) (by simp)
  have h₂ : (2:ZI)∈Q := by
    rw [←map_ofNat (algebraMap (𝓞 L) ZI),←mem_under,he]
    exact hp
  obtain ⟨g,hg',ht⟩ := split_frob hδ hw ha Q h₂
  let x := algebraMap (𝓞 L) ZI a
  have hh := Ideal.Quotient.eq.mp (ht x |>.trans (map_pow _ x 2).symm)
  have hi : g • x-x∈Q := Q.mem_of_dvd (hg _ hg') h₂
  rw [←he,mem_under,map_mul,map_sub,map_one]
  change x*(1-x)∈Q
  rw [show x*(1-x)=g • x-x^2-(g • x-x) by ring]
  exact Q.sub_mem hh hi

end ReciprocalSums.RayClassGroups
