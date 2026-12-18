import AstraTateAxes

/-! Integer coordinates on every level. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
variable {M : Type*} [AddCommGroup M] {x : M} {a b c d : ℤ} (U : Axes M)

theorem even_smul (hx : x+x=0) (ha : Even a) : a • x=0 := by
  obtain ⟨k,rfl⟩ := ha
  rw [← mul_two,← smul_smul,two_zsmul,hx,smul_zero]

theorem odd_smul (hx : x+x=0) (ha : Odd a) : a • x=x := by
  obtain ⟨k,rfl⟩ := ha
  rw [add_smul,mul_comm 2 k,← smul_smul,two_zsmul,hx,smul_zero,one_smul,zero_add]

theorem bottom_kernel (h : combine U 1 a b=0) : 2∣a ∧ 2∣b := by
  unfold combine at h
  rcases Int.even_or_odd a with ha|ha <;> rcases Int.even_or_odd b with hb|hb
  · exact ⟨even_iff_two_dvd.mp ha,even_iff_two_dvd.mp hb⟩
  · rw [even_smul U.span.p2 ha,odd_smul U.span.q2 hb,zero_add] at h
    exact (U.span.qn h).elim
  · rw [odd_smul U.span.p2 ha,even_smul U.span.q2 hb,add_zero] at h
    exact (U.span.pn h).elim
  · rw [odd_smul U.span.p2 ha,odd_smul U.span.q2 hb] at h
    exact (U.span.ne (add_left_cancel (U.span.p2.trans h.symm))).elim

theorem kernel (n : ℕ) (h : combine U n a b=0) : (2:ℤ)^n ∣ a ∧ (2:ℤ)^n ∣ b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have hb := combine_top U n a b
    rw [h,smul_zero] at hb
    obtain ⟨⟨c,rfl⟩,⟨d,rfl⟩⟩ := bottom_kernel U hb.symm
    rw [combine_mul,combine_step] at h
    obtain ⟨hc,hd⟩ := ih h
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 hc,mul_dvd_mul_left 2 hd⟩

theorem coordinates_iff (n : ℕ) :
    combine U n a b=combine U n c d ↔ (2:ℤ)^n ∣ a-c ∧ (2:ℤ)^n ∣ b-d := by
  have he : combine U n (a-c) (b-d) = combine U n a b - combine U n c d := by
    unfold combine
    rw [sub_smul,sub_smul,sub_add_sub_comm]
  rw [← sub_eq_zero,← he]
  refine ⟨kernel U n,?_⟩
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  rw [hi,hj,combine_mul,combine,smul_add,smul_comm (2^n:ℤ) i,smul_comm (2^n:ℤ) j,
    kill,kill,smul_zero,smul_zero,zero_add]

theorem left_over (h : x+x=0) : ∃ a b : ℤ, combine U 1 a b=x := by
  rcases U.span.all x h with rfl|rfl|rfl|rfl
  · exact ⟨0,0,by simp [combine]⟩
  · exact ⟨1,0,by simp [combine]⟩
  · exact ⟨0,1,by simp [combine]⟩
  · exact ⟨1,1,by simp [combine]⟩

theorem coordinates (n : ℕ) (h : (2^n:ℤ) • x=0) : ∃ a b : ℤ, combine U n a b=x := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at h
    exact ⟨0,0,by simp [h,combine]⟩
  | succ n ih =>
    rw [pow_succ,← smul_smul] at h
    obtain ⟨a,b,hab⟩ := ih h
    have he : (x-combine U (n+1) a b)+(x-combine U (n+1) a b)=0 := by
      rw [← two_zsmul,smul_sub,combine_step,hab,sub_self]
    obtain ⟨c,d,hcd⟩ := left_over U he
    exact ⟨a+2^n*c,b+2^n*d,by rw [combine_add,combine_mul,combine_top,hcd,add_sub_cancel]⟩

end G5.AstraTate
#print axioms G5.AstraTate.coordinates_iff
#print axioms G5.AstraTate.coordinates

