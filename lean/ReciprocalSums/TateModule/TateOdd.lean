import ReciprocalSums.TateModule.TateDigits

/-! At determinant one, the first nonzero binary digit of trace minus
    two survives *every* odd power. This is the weak prime selector's
    exact requirement, without choosing a generator of the given orbit. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix
variable (A : Mat)

theorem trace_recurrence (ha : A.det=1) (n : ℕ) :
    (A^(n+2)).trace + (A^n).trace=A.trace*(A^(n+1)).trace := by
  have hk : A + A.adjugate = A.trace • (1 : Mat) := by
    rw [Matrix.adjugate_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace,Fin.sum_univ_two] <;> ring
  have hk' := congrArg (fun B => A^(n+1)*B) hk
  change A^(n+1)*(A+A.adjugate)=A^(n+1)*(A.trace • (1:Mat)) at hk'
  have he : A^(n+1)*A.adjugate=A^n := by
    rw [pow_succ,mul_assoc,Matrix.mul_adjugate,ha,one_smul,mul_one]
  rw [mul_add,he,← pow_succ,mul_smul_comm,mul_one] at hk'
  rw [← Matrix.trace_add,hk',Matrix.trace_smul,smul_eq_mul]

theorem trace_pair (ha : A.det=1) (ht : digits 1 A.trace=0) (n : ℕ) :
    ∃ u v : ℤ_[2], digits 1 u=0 ∧ digits 1 v=1 ∧
      (A^(2*n)).trace-2=(A.trace-2)*u ∧
      (A^(2*n+1)).trace-2=(A.trace-2)*v := by
  induction n with
  | zero =>
    refine ⟨0,1,map_zero _,map_one _,?_,?_⟩
    · simp [Matrix.trace,Fin.sum_univ_two]
      <;> ring
    simp
  | succ n ih =>
    obtain ⟨u,v,hu,hv,he,ho⟩ := ih
    let r := A.trace*v-u+2
    let s := A.trace*r-v+2
    have h₀ : digits 1 r=0 := by
      unfold r
      rw [map_add,map_sub,map_mul,ht,hu,map_ofNat,zero_mul,sub_zero,zero_add]
      decide
    have h₁ : digits 1 s=1 := by
      unfold s
      rw [map_add,map_sub,map_mul,ht,hv,map_ofNat,zero_mul]
      ring
    have hr : (A^(2*n+2)).trace-2=(A.trace-2)*r := by
      unfold r
      linear_combination trace_recurrence A ha (2*n) - he + A.trace*ho
    rw [Nat.mul_succ]
    refine ⟨r,s,h₀,h₁,hr,?_⟩
    unfold s
    linear_combination trace_recurrence A ha (2*n+1) - ho + A.trace*hr

theorem unit_digit {v : ℤ_[2]} (hv : digits 1 v=1) : IsUnit v := by
  by_contra h
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  rw [hw,map_mul,map_natCast,show (↑(2:ℕ):ZMod (2^1))=0 by decide,zero_mul] at hv
  exact zero_ne_one hv

theorem trace_digit (ha : A.det=1) (ht : digits 1 A.trace=0)
    (k : ℕ) (hk : digits k A.trace≠2) (j : ℕ) :
    digits k (A^(2*j+1)).trace ≠ 2 := by
  obtain ⟨_,v,_,hv,_,he⟩ := trace_pair A ha ht j
  have hu := (unit_digit hv).map (digits k)
  intro hn
  have e := congrArg (digits k) he
  rw [map_sub,hn,map_ofNat,sub_self,map_mul,map_sub,map_ofNat] at e
  exact hk (sub_eq_zero.mp (hu.mul_right_cancel (e.symm.trans (zero_mul _).symm)))

end ReciprocalSums.TateModule
