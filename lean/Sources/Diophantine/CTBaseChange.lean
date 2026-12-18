import DotsCTRaw
import Mathlib.RingTheory.Localization.BaseChange

/-! # Fractional images of actual integral classes
Every equality here can be read back after multiplying by a single
fixed power of two.  The exponent is independent of the precision and
of the auxiliary-prime index.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace DotsCT.Bank
open scoped Classical TensorProduct nonZeroDivisors
open TensorProduct
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]

theorem binary : IsLocalization (Submonoid.powers (2:O)) k := by
  have h₁ : Submonoid.powers (2:O) ≤ nonZeroDivisors O := by
    rintro _ ⟨a,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero a (by norm_num))
  have h₂ : ∀b∈nonZeroDivisors O,∃u∈Submonoid.powers (2:O), b∣u := by
    intro b hb
    have hn:b≠0:=nonZeroDivisors.ne_zero hb
    have h:b=(PadicInt.unitCoeff hn:O)*2^b.valuation := by
      simpa only [Nat.cast_ofNat] using PadicInt.unitCoeff_spec hn
    refine ⟨(2:O)^b.valuation,⟨_,rfl⟩,(↑((PadicInt.unitCoeff hn)⁻¹):O),?_⟩
    conv => rhs; arg 1; rw [h]
    rw [mul_right_comm,Units.mul_inv,one_mul]
  exact (IsLocalization.iff_of_le_of_exists_dvd (M:=Submonoid.powers (2:O))
    (S:=k) (nonZeroDivisors O) h₁ h₂).mpr (inferInstance:IsFractionRing O k)

theorem denominator (r:k) : ∃a:ℕ,∃z:O,r*(2:k)^a=algebraMap O k z := by
  letI:=binary
  obtain ⟨⟨z,u⟩,h⟩:=IsLocalization.surj (Submonoid.powers (2:O)) r
  obtain ⟨a,ha⟩:=u.property
  change r*algebraMap O k u.val=algebraMap O k z at h
  rw [←ha,map_pow,map_ofNat] at h
  exact ⟨a,z,h⟩

variable {A B:Type} [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]
abbrev Space (A:Type) [AddCommGroup A] [Module O A] := k ⊗[O] A

def send (A:Type) [AddCommGroup A] [Module O A] : A→ₗ[O] Space A :=
  TensorProduct.mk O k A 1

theorem send_zero (x:A) : send A x=0 ↔ ∃a:ℕ, (2:ℕ)^a • x=0 := by
  letI:=binary
  rw [send,IsLocalizedModule.eq_zero_iff (Submonoid.powers (2:O))]
  constructor
  · rintro ⟨⟨_,a,rfl⟩,h⟩
    refine ⟨a,?_⟩
    change (2:O)^a • x=0 at h
    rwa [←Nat.cast_smul_eq_nsmul (R:=O),Nat.cast_pow,Nat.cast_ofNat]
  rintro ⟨a,h⟩
  refine ⟨⟨(2:O)^a,a,rfl⟩,?_⟩
  change (2:O)^a • x=0
  rwa [←Nat.cast_smul_eq_nsmul (R:=O),Nat.cast_pow,Nat.cast_ofNat] at h

theorem fill_space (x:Space A) : ∃a:ℕ, ∃y:A,(2:ℕ)^a • x=send A y := by
  letI:=binary
  obtain ⟨⟨y,u⟩,h⟩:=IsLocalizedModule.surj (Submonoid.powers (2:O)) (TensorProduct.mk O k A 1) x
  obtain ⟨a,ha⟩:=u.property
  change u.val • x=send A y at h
  rw [←ha] at h
  refine ⟨a,y,?_⟩
  rwa [←Nat.cast_smul_eq_nsmul (R:=O),Nat.cast_pow,Nat.cast_ofNat]

def wide (g:A→ₗ[O]Space B) (P:Submodule O A) : Submodule k (Space B) where
  carrier:={x|∃a:ℕ,∃y∈P,(2:ℕ)^a • x=g y}
  zero_mem':=⟨0,0,P.zero_mem,by simp⟩
  add_mem':=by
    rintro x y ⟨a,u,hu,hx⟩ ⟨b,v,hv,hy⟩
    refine ⟨a+b,(2:ℕ)^b • u+(2:ℕ)^a • v,P.add_mem (P.toAddSubgroup.nsmul_mem hu _)
      (P.toAddSubgroup.nsmul_mem hv _),?_⟩
    rw [pow_add,smul_add,map_add,map_nsmul,map_nsmul,←hx,←hy,mul_smul,mul_smul,smul_comm ((2:ℕ)^a) ((2:ℕ)^b) x]
  smul_mem':=by
    rintro r x ⟨a,u,hu,hx⟩
    obtain ⟨b,z,hz⟩:=denominator r
    refine ⟨b+a,z • u,P.smul_mem _ hu,?_⟩
    rw [pow_add,mul_smul,smul_comm ((2:ℕ)^a) r,hx,smul_comm ((2:ℕ)^b) r,map_smul,
      ←Nat.cast_smul_eq_nsmul (R:=k),Nat.cast_pow,Nat.cast_ofNat,←mul_smul,hz,
      IsScalarTower.algebraMap_smul]

theorem wide_in {g:A→ₗ[O]Space B} {P:Submodule O A} {x:A} (hx:x∈P) :
    g x∈wide g P := ⟨0,x,hx,by simp⟩

theorem wide_clear {g:A→ₗ[O]Space B} {P:Submodule O A} {x:Space B} (hx:x∈wide g P) :
    ∃a:ℕ,∃y∈P,(2:ℕ)^a • x=g y := hx

theorem wide_mono {g:A→ₗ[O]Space B} {P Q:Submodule O A}
    (h:∀x∈P,∃b:ℕ,(2:ℕ)^b • x∈Q) : wide g P≤wide g Q := by
  rintro x ⟨a,y,hy,he⟩
  obtain ⟨b,hb⟩:=h y hy
  exact ⟨b+a,_,hb,by rw [pow_add,mul_smul,he,map_nsmul]⟩

#print axioms binary
#print axioms denominator
#print axioms send_zero
#print axioms fill_space
#print axioms wide_in
#print axioms wide_clear
#print axioms wide_mono
end DotsCT.Bank
end
