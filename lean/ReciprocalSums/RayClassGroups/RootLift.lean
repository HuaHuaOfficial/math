import ReciprocalSums.RayClassGroups.Turn

/-!
# The actual root defines the new cyclic character
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField MulAction
open scoped Classical Pointwise Topology
variable {H : Subgroup GI} {n : ℕ} {s : H} {φ : H →* Digit n} {u z : ZI}

theorem conj_root {x g : GI} (hu : u≠0)
    (he : u^2*(g • z^2)=z^2) (hx : x • u=u) (hz : x • z=z) :
    (g⁻¹*x*g) • z=z := by
  have h : (u*(g • z))^2=z^2 := by rw [mul_pow,←i_pow,he]
  have hh : x • (u*(g • z))=u*(g • z) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> simp only [h,hz,smul_neg]
  rw [i_mul,hx] at hh
  rw [mul_smul,mul_smul,mul_left_cancel₀ hu hh,inv_smul_smul]

theorem root_digit (hc : Continuous φ) (hs : φ s=Multiplicative.ofAdd 1)
    (hz : z≠0) (hu : u≠0) (he : u^2*(s.val • z^2)=z^2)
    (hf : ∀ x : H, φ x=1 → x.val • z^2=z^2 ∧ x.val • u=u)
    (hm : s.val^(2^n:ℕ) • z= -z) :
    ∃ ψ : H →* Digit (n+1), Continuous ψ ∧ ψ s=Multiplicative.ofAdd 1 ∧
      ∀ x : H, ψ x=1 ↔ φ x=1 ∧ x.val • z=z := by
  let M := φ.ker ⊓ (stabilizer GI z).comap H.subtype
  have mem (x : H) : x∈M ↔ φ x=1 ∧ x.val • z=z := Iff.rfl
  have h₀ := digit_full hs
  have hh : ∀ x : H, φ x=1 → x∈M ∨ (s^(2^n:ℕ))⁻¹*x∈M := by
    intro x hx
    have h := (hf x hx).1
    rw [i_pow] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
    · exact Or.inl ⟨hx,h⟩
    right
    rw [mem,map_mul,map_inv,h₀,hx,inv_one,mul_one,Subgroup.coe_mul,Subgroup.coe_inv,
      Subgroup.coe_pow,mul_smul,h,←hm,inv_smul_smul]
    exact ⟨rfl,rfl⟩

  have hadj (x : H) (hx : x∈M) : s⁻¹*x*s∈M := by
    obtain ⟨h₁,h₂⟩ := (mem x).mp hx
    rw [mem]
    exact ⟨by rw [map_mul,map_mul,map_inv,h₁,mul_one,inv_mul_cancel],
      conj_root hu he (hf x h₁).2 h₂⟩
  have ho : IsOpen (M:Set H) := by
    let : TopologicalSpace ZI := ⊥
    let : DiscreteTopology ZI := ⟨rfl⟩
    let : ContinuousSMul GI ZI := integer_continuous
    have hk : IsOpen (φ.ker:Set H) := (isOpen_discrete ({1} : Set (Digit n))).preimage hc
    exact hk.inter ((stabilizer_isOpen GI z).preimage continuous_subtype_val)
  have ht : s^(2^(n+1):ℕ)∈M := by
    rw [mem,pow_succ,pow_mul,sq,map_mul,h₀,mul_one,Subgroup.coe_mul,Subgroup.coe_pow,
      mul_smul,hm,smul_neg,hm,neg_neg]
    exact ⟨rfl,rfl⟩
  have hn : s^(2^n:ℕ)∉M := by
    rw [mem,Subgroup.coe_pow,hm]
    intro h
    exact (mul_ne_zero (by norm_num : (2:ZI)≠0) hz) (by linear_combination -h.2)
  exact doubled_digit hs hh hadj ho ht hn

end ReciprocalSums.RayClassGroups
