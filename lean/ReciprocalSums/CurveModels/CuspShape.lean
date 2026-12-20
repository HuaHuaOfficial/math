import ReciprocalSums.CurveModels.CuspColumn

/-! Cusp transfer of the actual Hecke branches.  Do not assume
the representatives give the same point downstairs; keep the level
matrix, the inverse map, and the true horizontal displacement. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace ReciprocalSums.ModularForms.Cusp
open UpperHalfPlane ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open scoped MatrixGroups Classical

variable {N q : ℕ}

def shift (n : ℕ) (z : ℍ) : ℍ := ⟨(z:ℂ)+n,by simpa using z.im_pos⟩

theorem coe_shift (n : ℕ) (z : ℍ) : ((shift n z):ℂ) = (z:ℂ)+n := rfl

theorem shift_add (n k : ℕ) (z : ℍ) : shift (n+k) z = shift k (shift n z) := by
  apply UpperHalfPlane.ext
  rw [coe_shift,coe_shift,coe_shift,Nat.cast_add,add_assoc]

theorem mob (γ : SL(2,ℤ)) (z : ℍ) : ((γ • z : ℍ):ℂ) =
    ((γ 0 0:ℂ)*z + (γ 0 1:ℂ)) / ((γ 1 0:ℂ)*z + (γ 1 1:ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

theorem mob_make (a b c d : ℤ) (h : a*d-b*c=1) (z : ℍ) :
    ((make a b c d h • z : ℍ):ℂ) = ((a:ℂ)*z+b)/((c:ℂ)*z+d) := mob _ _

private theorem shape_raw (γ : SL(2,ℤ)) (r s k : ℤ) (z : ℍ) :
    ((r:ℂ)*((γ • z:ℍ):ℂ) + k)/s =
      (((r * γ 0 0 + k * γ 1 0:ℤ):ℂ)*z + ((r * γ 0 1 + k * γ 1 1:ℤ):ℂ)) /
      (((s * γ 1 0:ℤ):ℂ)*z + ((s * γ 1 1:ℤ):ℂ)) := by
  have hδ : (γ 1 0:ℂ)*z + (γ 1 1:ℂ) ≠ 0 := by
    intro he
    exact (γ • z : ℍ).ne_zero (by rw [mob,he,div_zero])
  rw [mob,← mul_div_assoc,div_add' _ _ _ hδ,div_div]
  push_cast
  congr 1 <;> ring

variable [Fact q.Prime]

private theorem shape_affine (hq : (N:ℤ) ∣ (q:ℤ)-1)
    (γ : SL(2,ℤ)) (r s k : ℤ) (hrs : r*s=q) :
    ∃ (κ : SL(2,ℤ)) (J : ℍ → ℍ), (N:ℤ) ∣ (κ*γ⁻¹) 1 0 ∧
      (∀ z : ℍ, ((r:ℂ)*((γ • z:ℍ):ℂ)+k)/s = ((κ • J z:ℍ):ℂ)) ∧
      ∀ z, J (shift (q*N) z) =
        shift ((big q (r*γ 0 0+k*γ 1 0) (s*γ 1 0))^2*N) (J z) := by
  let a := r*γ 0 0+k*γ 1 0
  let b := r*γ 0 1+k*γ 1 1
  let c := s*γ 1 0
  let d := s*γ 1 1
  have ha : a*d-b*c=q := by
    dsimp only [a,b,c,d]
    linear_combination (r*s)*(det γ) + hrs
  obtain ⟨u,v,w,x,j,e,hκ,he,hqe,hu,hw,hv,hx,hc,hd⟩ := split_column hq a b c d ha
  let m := big q a c
  have hm : 0 < (m:ℤ) := pos_of_mul_pos_left
    (show 0 < (m:ℤ)*e by rw [show (m:ℤ)*e=q from hqe];exact_mod_cast (Fact.out:q.Prime).pos) he.le
  have hr : 0 < (m:ℝ)/e := div_pos (by exact_mod_cast hm) (by exact_mod_cast he)
  let J := move ((m:ℝ)/e) ((j:ℝ)/e) hr
  have hj (z : ℍ) : (J z : ℂ) = ((m:ℂ)*z+j)/e := by
    change (((m:ℝ)/e:ℝ):ℂ)*z+(((j:ℝ)/e:ℝ):ℂ)=_
    push_cast
    ring
  have hey : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  refine ⟨make u v w x hκ,J,stays (by dsimp only [c,d];ring) hc hd,?_,?_⟩
  · intro z
    rw [shape_raw,mob_make,hj]
    have h₀ : (u:ℂ)*(((m:ℂ)*z+j)/e)+v = ((a:ℂ)*z+b)/e := by
      have h₁ : (u:ℂ)*m=a := by exact_mod_cast hu
      have h₂ : (u:ℂ)*j+v*(e:ℂ)=b := by exact_mod_cast hv
      field_simp
      linear_combination z*h₁+h₂
    have h₁ : (w:ℂ)*(((m:ℂ)*z+j)/e)+x = ((c:ℂ)*z+d)/e := by
      have h₁ : (w:ℂ)*m=c := by exact_mod_cast hw
      have h₂ : (w:ℂ)*j+x*(e:ℂ)=d := by exact_mod_cast hx
      field_simp
      linear_combination z*h₁+h₂
    rw [h₀,h₁,div_div_div_cancel_right₀ hey]
  · intro z
    apply UpperHalfPlane.ext
    change (J (shift (q*N) z):ℂ) = (shift (m^2*N) (J z):ℂ)
    have h₀ : (m:ℂ)*e=q := by exact_mod_cast hqe
    rw [hj,coe_shift,coe_shift,hj]
    push_cast
    rw [← h₀]
    field_simp
    ring

theorem shape (hq : (N:ℤ) ∣ (q:ℤ)-1) (γ : SL(2,ℤ)) (i : Option (Fin q)) :
    ∃ (κ : SL(2,ℤ)) (J : ℍ → ℍ), (N:ℤ) ∣ (κ*γ⁻¹) 1 0 ∧
      (∀ z : ℍ, branch q ↑(γ • z) i = ((κ • J z : ℍ):ℂ)) ∧
      ∀ z, J (shift (q*N) z) = shift ((mult q γ i)^2*N) (J z) := by
  cases i with
  | none => simpa [branch,mult] using shape_affine hq γ q 1 0 (mul_one _)
  | some i => simpa [branch,mult] using shape_affine hq γ 1 q i.val (one_mul _)

end ReciprocalSums.ModularForms.Cusp
