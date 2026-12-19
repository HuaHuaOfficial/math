import ReciprocalSums.TateModule.TateMatrix

/-! Read the determinant modulo four off the two half-point actions. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix
variable {M : Type*} [AddCommGroup M] (U : Axes M)

theorem coefficient_pair {x : ℕ → M} {a b : ℤ_[2]} (h : Rep U x a b)
    {i j : ℤ} {n : ℕ} (he : combine U n i j=x n) :
    digits n a=(i:ZMod (2^n)) ∧ digits n b=(j:ZMod (2^n)) := by
  obtain ⟨r,s,hr,hs,hx⟩ := h n
  have ht := (coordinates_iff U n).mp (he.trans hx.symm)
  rw [hr,hs,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa using ht

theorem shear_digit {f : M →+ M} {A : Mat} (h : Describes U f A)
    (hp : f (U.P.point 2)=U.P.point 2 ∨ f (U.P.point 2)=U.P.point 2+U.Q.point 1)
    (hq : f (U.Q.point 2)=U.Q.point 2 ∨ f (U.Q.point 2)=U.Q.point 2+U.P.point 1) :
    digits 2 A.det=1 := by
  obtain ⟨i,hi,hP⟩ : ∃ i : ℤ, (i=0 ∨ i=2) ∧
      combine U 2 1 i=f (U.P.point 2) := by
    rcases hp with h'|h'
    · exact ⟨0,.inl rfl,by simp [combine,h']⟩
    exact ⟨2,.inr rfl,by rw [combine,one_zsmul,two_zsmul,U.Q.step 1,h']⟩
  obtain ⟨j,hj,hQ⟩ : ∃ j : ℤ, (j=0 ∨ j=2) ∧
      combine U 2 j 1=f (U.Q.point 2) := by
    rcases hq with h'|h'
    · exact ⟨0,.inl rfl,by simp [combine,h']⟩
    exact ⟨2,.inr rfl,by rw [combine,one_zsmul,two_zsmul,U.P.step 1,h',add_comm]⟩
  have he := coefficient_pair U h.1 hP
  have hf := coefficient_pair U h.2 hQ
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,he.1,he.2,hf.1,hf.2]
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> decide

end ReciprocalSums.TateModule
