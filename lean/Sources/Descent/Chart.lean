import ReceiverCycleProduct
import Mathlib.NumberTheory.ModularForms.Discriminant

/-! The analytic discriminant of a lattice.  Chart independence uses
the SL₂(ℤ) law of the actual modular discriminant, not an abstract
CM transformation axiom. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open scoped Classical MatrixGroups ComplexConjugate
open Matrix UpperHalfPlane

structure Chart (L : AddSubgroup ℂ) where
  w : ℂ
  z : ℍ
  nw : w ≠ 0
  mem : ∀ x : ℂ, x ∈ L ↔ ∃ a b : ℤ, x = w * (a*(z:ℂ)+b)

namespace Chart
variable {L : AddSubgroup ℂ} (C D : Chart L)

def area : ℝ := Complex.normSq C.w * C.z.im
theorem pos : 0 < C.area := mul_pos (Complex.normSq_pos.mpr C.nw) C.z.im_pos

def data (a b c d : ℤ) : Prop :=
  D.w*(D.z:ℂ) = C.w*(a*(C.z:ℂ)+b) ∧ D.w = C.w*(c*(C.z:ℂ)+d)

theorem transition : ∃ a b c d : ℤ, C.data D a b c d := by
  obtain ⟨a,b,h⟩ := (C.mem _).mp ((D.mem (D.w*(D.z:ℂ))).mpr ⟨1,0,by simp⟩)
  obtain ⟨c,d,h'⟩ := (C.mem _).mp ((D.mem D.w).mpr ⟨0,1,by simp⟩)
  exact ⟨a,b,c,d,h,h'⟩

variable {a b c d : ℤ}
theorem det_area (h : C.data D a b c d) :
    D.area = ((a*d-b*c : ℤ) : ℝ) * C.area := by
  calc
    _ = (D.w*(D.z:ℂ)*conj D.w).im := by
      simp [area,Complex.normSq_apply];ring
    _ = _ := by
      rw [h.1,h.2]
      simp [area,Complex.normSq_apply];ring

theorem unimodular (h : C.data D a b c d) : a*d-b*c = 1 := by
  have hd := C.det_area D h
  have hp : 0 < ((a*d-b*c : ℤ) : ℝ) :=
    pos_of_mul_pos_left (hd ▸ D.pos) C.pos.le
  have hl : 1 ≤ a*d-b*c := Int.add_one_le_of_lt (by exact_mod_cast hp)
  have hi : C.area ≤ D.area := by
    rw [hd];exact le_mul_of_one_le_left C.pos.le (by exact_mod_cast hl)
  obtain ⟨e,g,k,l,h'⟩ := D.transition C
  have hr := D.det_area C h'
  have hq : 0 < ((e*l-g*k : ℤ) : ℝ) :=
    pos_of_mul_pos_left (hr ▸ C.pos) D.pos.le
  have hu : 1 ≤ e*l-g*k := Int.add_one_le_of_lt (by exact_mod_cast hq)
  have hj : D.area ≤ C.area := by
    rw [hr];exact le_mul_of_one_le_left D.pos.le (by exact_mod_cast hu)
  have hm : ((a*d-b*c : ℤ) : ℝ) = 1 := mul_right_cancel₀ (ne_of_gt C.pos)
    (hd.symm.trans ((le_antisymm hj hi).trans (one_mul C.area).symm))
  exact_mod_cast hm

def value := ModularForm.discriminant C.z / C.w^12

theorem value_ne : C.value ≠ 0 :=
  div_ne_zero (ModularForm.discriminant_ne_zero _) (pow_ne_zero _ C.nw)

set_option maxHeartbeats 480000 in
theorem sl2_discriminant (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.discriminant (γ • z) =
      ((γ 1 0:ℂ)*(z:ℂ)+(γ 1 1:ℂ))^12 * ModularForm.discriminant z := by
  have hs := SlashInvariantForm.slash_action_eqn' (k:=12) CuspForm.discriminant
    (show SpecialLinearGroup.mapGL ℝ γ ∈ 𝒮ℒ from ⟨γ,rfl⟩) z
  change ModularForm.discriminant (γ • z) =
    ((algebraMap ℤ ℝ (γ 1 0) : ℂ)*(z:ℂ)+(algebraMap ℤ ℝ (γ 1 1) : ℂ))^(12:ℤ) *
      ModularForm.discriminant z at hs
  rw [show (12:ℤ) = ((12:ℕ):ℤ) from rfl,zpow_natCast] at hs
  simpa using hs

set_option maxHeartbeats 480000 in
theorem value_eq : D.value = C.value := by
  obtain ⟨a,b,c,d,h⟩ := C.transition D
  let γ : SL(2, ℤ) := ⟨!![a,b;c,d],by
    simp only [Matrix.det_fin_two_of];exact C.unimodular D h⟩
  have hd : (c:ℂ)*(C.z:ℂ)+d ≠ 0 := right_ne_zero_of_mul (h.2 ▸ D.nw)
  have hz : D.z = γ • C.z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    change (D.z:ℂ) = (((algebraMap ℤ ℝ a : ℂ) * (C.z:ℂ) + (algebraMap ℤ ℝ b : ℂ)) /
      ((algebraMap ℤ ℝ c : ℂ) * (C.z:ℂ) + (algebraMap ℤ ℝ d : ℂ)))
    simp
    apply (eq_div_iff hd).mpr
    apply mul_left_cancel₀ C.nw
    rw [← h.1,h.2];ring
  have hs : ModularForm.discriminant (γ • C.z) =
      ((c:ℂ)*(C.z:ℂ)+d)^12 * ModularForm.discriminant C.z := sl2_discriminant γ C.z
  unfold value
  rw [hz,hs,h.2,mul_pow]
  field_simp

end Chart
end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.Chart.unimodular
#print axioms DotsCurve.Center.Receiver.CM.Chart.value_eq