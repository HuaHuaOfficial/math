import ReciprocalSums.Descent.ComplexMultiplication.CMIntegral
import ReciprocalSums.CMForms.CMHecke

/-! The true prime-level branches in the weight-twelve norm.
Every branch is literally the chosen point in the upper half-plane. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Wheel
open Matrix UpperHalfPlane SlashInvariantForm ModularForm
open scoped Classical MatrixGroups
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
variable {r : ℕ} [Fact r.Prime]

def tile (r : ℕ) [Fact r.Prime] (i : Option (ZMod r)) (z : ℍ) : ℍ :=
  newZ r z (Option.map (fun x : ZMod r => (⟨x.val,x.val_lt⟩:Fin r)) i)

theorem south (z : ℍ) : (tile r none z : ℂ)=r*(z:ℂ) := rfl
theorem north (i : ZMod r) (z : ℍ) : (tile r (some i) z : ℂ)=((z:ℂ)+i.val)/r := rfl

def invert : Option (ZMod r) → Option (ZMod r)
  | none => some 0
  | some i => if i=0 then none else some (-(i⁻¹))

theorem inverse_involutive : Function.Involutive (invert (r:=r)) := by
  rintro (_|i)
  · simp [invert]
  by_cases hi : i=0
  · simp [invert,hi]
  simp [invert,hi,inv_neg]

def sp : Equiv.Perm (Option (ZMod r)) := (inverse_involutive (r:=r)).toPerm invert
def tp : Equiv.Perm (Option (ZMod r)) := Equiv.optionCongr (Equiv.addRight (1:ZMod r))

theorem act (f : ModularForm 𝒮ℒ 12) (γ : SL(2,ℤ)) (z : ℍ) :
    f (γ • z) = ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^12 * f z := by
  have h := SlashInvariantForm.slash_action_eqn' (k:=12) f
    (show SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ from ⟨γ,rfl⟩) z
  change f (γ • z) =
    ((algebraMap ℤ ℝ (γ 1 0) : ℂ)*(z:ℂ)+(algebraMap ℤ ℝ (γ 1 1) : ℂ))^(12:ℤ) * f z at h
  have hpow (b : ℂ) : b^(12:ℤ) = b^(12:ℕ) := zpow_natCast b 12
  rw [hpow] at h
  simpa using h

theorem moved (f : ModularForm 𝒮ℒ 12) (z w : ℍ) (k : ℤ) (h : (w:ℂ)=(z:ℂ)+k) :
    f w=f z := by
  let γ : SL(2,ℤ) := ⟨!![1,k;0,1],by simp [Matrix.det_fin_two_of]⟩
  have hw : w=γ • z := by
    apply UpperHalfPlane.ext
    rw [h,coe_specialLinearGroup_apply]
    change (z:ℂ)+k =
      ((algebraMap ℤ ℝ 1:ℂ)*z+(algebraMap ℤ ℝ k:ℂ)) /
      ((algebraMap ℤ ℝ 0:ℂ)*z+(algebraMap ℤ ℝ 1:ℂ))
    simp
  rw [hw,act]
  change ((↑(0:ℤ):ℂ)*(z:ℂ)+(↑(1:ℤ):ℂ))^12*f z = f z
  simp

def strand (f : ModularForm 𝒮ℒ 12) (i : Option (ZMod r)) (z : ℍ) :=
  (if i=none then (r:ℂ)^12 else 1)*f (tile r i z)

theorem strandT (f : ModularForm 𝒮ℒ 12) (z : ℍ) (i : Option (ZMod r)) :
    strand f i (ModularGroup.T • z) = strand f (tp i) z := by
  have ht : (↑(ModularGroup.T • z):ℂ)=(z:ℂ)+1 := by rw [modular_T_smul];simp [add_comm]
  have hr : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  cases i with
  | none =>
    change strand f (none:Option (ZMod r)) _ = strand f (none:Option (ZMod r)) _
    unfold strand
    congr 1
    apply moved f _ _ (r:ℤ)
    rw [south,south,ht,Int.cast_natCast]
    ring
  | some i =>
    let j := i+1
    have hd : (r:ℤ) ∣ (i.val:ℤ)+1-j.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp [j]
    obtain ⟨d,he⟩ := hd
    have hc : (i.val:ℂ)+1-j.val=r*(d:ℂ) := by exact_mod_cast he
    change strand f (some i) _ = strand f (some j) _
    simp only [strand,ite_eq_right (Option.some_ne_none _),one_mul]
    apply moved f _ _ d
    rw [north,north,ht]
    field_simp
    linear_combination hc

theorem movedS (f : ModularForm 𝒮ℒ 12) {w z : ℍ} (h : (w:ℂ)= -(z:ℂ)⁻¹) :
    f w = (z:ℂ)^12 * f z := by
  have hw : w = ModularGroup.S • z := by
    apply UpperHalfPlane.ext
    rw [h,modular_S_smul];simp
  rw [hw,act]
  simp

theorem generalS (f : ModularForm 𝒮ℒ 12) (z : ℍ) {i j : ZMod r} (h : i*j = -1) :
    f (tile r (some i) (ModularGroup.S • z)) =
      (z:ℂ)^12*f (tile r (some j) z) := by
  have hd : (r:ℤ) ∣ -1 - (i.val:ℤ)*j.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [h]
  obtain ⟨a,ha⟩ := hd
  let γ : SL(2,ℤ) := ⟨!![(i.val:ℤ),a;(r:ℤ),-(j.val:ℤ)],by
    rw [Matrix.det_fin_two_of]
    linear_combination ha⟩
  have hr : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  have hz := UpperHalfPlane.ne_zero z
  have he : (-1:ℂ)-i.val*j.val=r*(a:ℂ) := by exact_mod_cast ha
  have hw : tile r (some i) (ModularGroup.S • z) = γ • tile r (some j) z := by
    apply UpperHalfPlane.ext
    rw [north,modular_S_smul,coe_specialLinearGroup_apply]
    change ((-(z:ℂ))⁻¹ + i.val)/r =
      ((algebraMap ℤ ℝ (i.val:ℤ):ℂ)*(((z:ℂ)+j.val)/r)+(algebraMap ℤ ℝ a:ℂ)) /
      ((algebraMap ℤ ℝ (r:ℤ):ℂ)*(((z:ℂ)+j.val)/r)+(algebraMap ℤ ℝ (-(j.val:ℤ)):ℂ))
    push_cast
    rw [inv_neg]
    rw [show (r:ℂ)*(((z:ℂ)+j.val)/r)+ -(j.val:ℂ) = z by field_simp;ring]
    field_simp
    linear_combination he
  rw [hw,act]
  change ((↑(r:ℤ):ℂ)*(((z:ℂ)+j.val)/r)+(↑(-(j.val:ℤ)):ℂ))^12*_ = _
  push_cast
  congr 2
  field_simp
  ring

theorem strand_some (f : ModularForm 𝒮ℒ 12) (i : ZMod r) (z : ℍ) :
    strand f (some i) z = f (tile r (some i) z) := by
  unfold strand
  rw [if_neg (Option.some_ne_none i),one_mul]

theorem strandS (f : ModularForm 𝒮ℒ 12) (z : ℍ) (i : Option (ZMod r)) :
    strand f i (ModularGroup.S • z) = (z:ℂ)^12*strand f (sp i) z := by
  change _ = (z:ℂ)^12*strand f (invert i) z
  have hr : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  cases i with
  | none =>
    have h : (tile r none (ModularGroup.S • z):ℂ)= -(tile r (some 0) z:ℂ)⁻¹ := by
      rw [south,north,modular_S_smul,ZMod.val_zero,Nat.cast_zero,add_zero]
      change (r:ℂ)*(-(z:ℂ))⁻¹= -((z:ℂ)/r)⁻¹
      rw [inv_neg,inv_div,div_eq_mul_inv]
      ring
    rw [invert,strand_some]
    rw [strand,if_pos rfl,movedS f h,north,ZMod.val_zero,Nat.cast_zero,add_zero]
    field_simp
  | some i =>
    by_cases hi : i=0
    · subst i
      have h : (tile r (some 0) (ModularGroup.S • z):ℂ)= -(tile r none z:ℂ)⁻¹ := by
        rw [south,north,modular_S_smul,ZMod.val_zero,Nat.cast_zero,add_zero]
        change (-(z:ℂ))⁻¹/r = -((r:ℂ)*z)⁻¹
        rw [inv_neg,mul_inv,div_eq_mul_inv]
        ring
      simp only [strand,invert,ite_true,movedS f h,ite_eq_right (Option.some_ne_none (0:ZMod r)),
        south,one_mul]
      ring
    rw [invert,ite_eq_right hi]
    simp only [strand,ite_eq_right (Option.some_ne_none _),one_mul]
    exact generalS f z (by rw [mul_neg,mul_inv_cancel₀ hi])

def orbit (r : ℕ) [Fact r.Prime] (f : ModularForm 𝒮ℒ 12) (z : ℍ) :=
  ∏ i : Option (ZMod r), strand f i z

theorem orbitS (f : ModularForm 𝒮ℒ 12) (z : ℍ) :
    orbit r f (ModularGroup.S • z) = (z:ℂ)^(12*(r+1))*orbit r f z := by
  simp only [orbit,strandS,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_option,ZMod.card,←pow_mul]
  exact congrArg ((z:ℂ)^(12*(r+1))*·) (Equiv.prod_comp sp (fun i => strand f i z))

theorem orbitT (f : ModularForm 𝒮ℒ 12) (z : ℍ) :
    orbit r f (ModularGroup.T • z) = orbit r f z := by
  simp only [orbit,strandT]
  exact Equiv.prod_comp tp (fun i => strand f i z)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Wheel
