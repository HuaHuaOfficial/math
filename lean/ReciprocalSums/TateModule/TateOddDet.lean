import ReciprocalSums.TateModule.TateOrbit

/-! Preservation of the first nonzero digit of det(A-1) for all odd
    powers, with no restriction on det A. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix
variable (A : Mat)

theorem doubled_zero (B : Two (ZMod 2)) : B+B=0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply,Matrix.zero_apply,← two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem odd_factor (ha : digitMat 1 A^2=1) (j : ℕ) :
    ∃ B : Mat, A^(2*j+1)-1=(A-1)*B ∧
      (digitMat 1 B=1 ∨ digitMat 1 B=digitMat 1 A) := by
  induction j with
  | zero => exact ⟨1,by simp,.inl (map_one _)⟩
  | succ j ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨B*A^2+(A+1),?_,?_⟩
    · rw [show 2*(j+1)+1=2*j+1+2 by omega,pow_add,mul_add,← mul_assoc,← hB]
      noncomm_ring
    rw [map_add,map_mul,map_pow,ha,mul_one,map_add,map_one]
    rcases hb with hb | hb
    · right
      rw [hb,add_comm (digitMat 1 A),← add_assoc,doubled_zero,zero_add]
    left
    rw [hb,←add_assoc,doubled_zero,zero_add]

theorem digit_det (k : ℕ) : digits k A.det=(digitMat k A).det := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two,map_sub,map_mul,map_mul]
  rfl

theorem neg_one_mod_two : (-1:ZMod 2)=1 := by decide

theorem unit_odd_factor (ha : digitMat 1 A^2=1) (j : ℕ) :
    ∃ v : ℤ_[2], IsUnit v ∧ (A^(2*j+1)-1).det=(A-1).det*v := by
  obtain ⟨B,hB,hb⟩ := odd_factor A ha j
  refine ⟨B.det,unit_digit ?_,by rw [hB,Matrix.det_mul]⟩
  have he : digitMat 1 B ^ 2=1 := by
    rcases hb with hb|hb
    · rw [hb,one_pow]
    rwa [hb]
  rw [digit_det]
  have hh := congrArg Matrix.det he
  rw [Matrix.det_pow,Matrix.det_one] at hh
  have : Fact ((2^1:ℕ).Prime) := ⟨by norm_num⟩
  rcases sq_eq_one_iff.mp hh with h|h
  · exact h
  rw [h]
  exact neg_one_mod_two

theorem odd_separation (ha : digitMat 1 A^2=1) (hd : (A-1).det≠0) :
    ∃ k : ℕ, ∀ j : ℕ, digits k (A^(2*j+1)-1).det≠0 := by
  obtain ⟨k,hk⟩ : ∃ k, digits k (A-1).det≠0 := by
    by_contra! h
    apply hd
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_zero]
    exact h i
  refine ⟨k,fun j hj => ?_⟩
  obtain ⟨v,hv,he⟩ := unit_odd_factor A ha j
  rw [he,map_mul] at hj
  exact hk ((hv.map (digits k)).mul_right_cancel (hj.trans (zero_mul _).symm))

end ReciprocalSums.TateModule
