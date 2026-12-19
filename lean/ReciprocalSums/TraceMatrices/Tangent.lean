import ReciprocalSums.TraceMatrices.Cert

/-! Tangent interpolation; a converse at degree two if the three branch obstructions are absent. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial
open scoped Classical
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

def Nonbranch (m : k) : Prop := ¬IsSquare m ∧ ¬IsSquare (1-m) ∧ ¬IsSquare (m*(m-1))

def line (x y t : k) : k[X] := C y + C t*(X-C x)

lemma tangent_div {x y t : k} (hy : y^2=x*(x-1)*(x-m))
    (ht : 2*y*t=3*x^2-2*(1+m)*x+m) :
    (X-C x)^2 ∣ line x y t ^ 2 - cubic m := by
  refine ⟨C (t^2 + 1 + m - 2*x) - X,?_⟩
  have h₁ := congrArg (C : k →+* k[X]) hy
  have h₂ := congrArg (C : k →+* k[X]) ht
  unfold line cubic
  simp only [map_pow,map_mul,map_sub,map_add,map_one,map_ofNat] at h₁ h₂ ⊢
  linear_combination h₁ + (X - C x) * h₂

lemma tangent_cert {x y t : k} (hn : Nonbranch m) (hy' : y≠0)
    (hy : y^2=x*(x-1)*(x-m)) (ht : 2*y*t=3*x^2-2*(1+m)*x+m) :
    Cert m 0 ((X-C x)^2) (line x y t) := by
  have hxr : x*(x-1)*(x-m) ≠ 0 := hy.symm.trans_ne (pow_ne_zero _ hy')
  have hx0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxr)
  have hx1 := right_ne_zero_of_mul (left_ne_zero_of_mul hxr)
  have hxm := right_ne_zero_of_mul hxr
  have hd : (line x y t).natDegree ≤ 1 := by
    unfold line
    compute_degree!
  refine cert_zero hd ?_ ?_ ?_ (tangent_div hy ht)
  · intro h
    simp [line] at h
    apply hn.1
    refine ⟨x,mul_left_cancel₀ hx0 ?_⟩
    linear_combination -2 * hy + x * ht + 2*y * h
  · intro h
    simp [line] at h
    apply hn.2.1
    refine ⟨x-1,mul_left_cancel₀ hx1 ?_⟩
    linear_combination -2 * hy + (x-1) * ht + 2*y * h
  intro h
  simp [line] at h
  apply hn.2.2
  refine ⟨x-m,mul_left_cancel₀ hxm ?_⟩
  linear_combination -2 * hy + (x-m) * ht + 2*y * h

def Detect (m : k) : Prop := ∃ (r : ℕ) (f B : k[X]), Cert m r f B

theorem detect_iff [CharZero k] (hn : Nonbranch m) : Detect m ↔ Ordinary m := by
  constructor
  · rintro ⟨_,_,_,h⟩
    exact h.ordinary
  rintro ⟨x,y,hy',hy⟩
  let t := (3*x^2-2*(1+m)*x+m)/(2*y)
  have ht : 2*y*t=3*x^2-2*(1+m)*x+m := mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hy')
  exact ⟨0,_,_,tangent_cert hn hy' hy ht⟩

end ReciprocalSums.TraceMatrices
