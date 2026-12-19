import ReciprocalSums.Arithmetic.TwistedNorm
import ReciprocalSums.Arithmetic.Steinberg

/-!
# A rational quadratic symbol for the companion twist

For b = u+vt and X its norm class the local test is the sum of three
Hilbert symbols. Explicit norm identities prove invariance under
multiplication by squares, including the split quadratic algebra.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.HilbertSymbols
variable {p : ℕ} [Fact p.Prime] {l u v U V X x D : ℚ_[p]}

def test (l X u v : ℚ_[p]) : ZMod 2 :=
  H l X + H (l*X) u + H X (-2*v)

theorem swap_norm (hl : l≠0) (hx : x≠0) (hX : X≠0) (h : IsSquare (X/x))
    (u v : ℚ_[p]) : test l X u v=test l x u v := by
  rw [test,test,class_right _ hX hx h,mul_left hl hX,mul_left hl hx,
    class_left hX hx h u,class_left hX hx h (-2*v)]

theorem test_scaled (hl : l≠0) (hX : quadNorm l u v≠0)
    (hu : u≠0) (hv : v≠0) (hU : U≠0) (hV : V≠0) (g : Scaled l u v U V) :
    test l (quadNorm l u v) u v=test l (quadNorm l u v) U V := by
  have h₁ : H (l*quadNorm l u v) (U*u)=0 := by
    obtain ⟨a,c,he,_⟩ := g
    have hz := mul_ne_zero hU hu
    rw [he,sqU_norm] at hz ⊢
    exact norm_zero (mul_ne_zero hl hX) hz
  have h₂ : H (quadNorm l u v) (V*v)=0 := by
    obtain ⟨a,c,_,he⟩ := g
    have hz := mul_ne_zero hV hv
    rw [he,sqV_norm] at hz ⊢
    exact norm_zero hX hz
  rw [mul_right _ hU hu] at h₁
  rw [mul_right _ hV hv] at h₂
  have e₁ := (eq_neg_of_add_eq_zero_left h₁).trans (bit_neg _)
  have e₂ := (eq_neg_of_add_eq_zero_left h₂).trans (bit_neg _)
  have h₂' : (-2:ℚ_[p])≠0 := by norm_num
  rw [test,test,mul_right _ h₂' hv,mul_right _ h₂' hV,e₁,e₂]

theorem steinberg_point (hl : l≠0) (hx : x≠0) (hu : x-l≠0) :
    H l x + H (l*x) (x-l) + H x (-1)=0 := by
  have he : 1-l/x=(x-l)/x := by field_simp
  have hs := steinberg (div_ne_zero hl hx) (he.trans_ne (div_ne_zero hu hx))
  rw [he,div_right _ hu hx,div_left hl hx,div_left hl hx,ReciprocalSums.HilbertSymbols.self] at hs
  rw [mul_left hl hx]
  exact (show H l x + (H l (x-l)+H x (x-l)) + H x (-1) =
      H l (x-l)+H x (x-l)+(H l x+H x (-1)) by ring).trans hs

theorem test_reduced (l x : ℚ_[p]) (hd : D≠0) :
    test l x (x+D*l) (-2*D) = H l x + H (l*x) (x+D*l) + H x D := by
  rw [test,show -2*(-2*D)=(2:ℚ_[p])^2*D by ring,
    mul_right _ (by norm_num : (2:ℚ_[p])^2≠0) hd,
    square_right _ (by norm_num : (2:ℚ_[p])^2≠0) (IsSquare.sq _),zero_add]

theorem old_test (hl : l≠0) (hx : x≠0) (hd : D≠0) (hu : x+D*l≠0)
    (hs : IsSquare (-D)) : test l x (x+D*l) (-2*D)=0 := by
  have hD := neg_ne_zero.mpr hd
  have he : x-(-D*l)=x+D*l := by ring
  have h₁ := steinberg_point (mul_ne_zero hD hl) hx (he.trans_ne hu)
  rw [he,mul_left hD hl,square_left hD hs,zero_add,mul_assoc,
    mul_left hD (mul_ne_zero hl hx),square_left hD hs,zero_add] at h₁
  have h₂ : H x D=H x (-1) :=
    class_right x hd (neg_ne_zero.mpr one_ne_zero) (by rw [div_neg_eq_neg_div,div_one];exact hs)
  rw [test_reduced l x hd,h₂]
  exact h₁

theorem twist_test (hl : l≠0) (hx : x≠0) (hd : D≠0) (hu : x+D*l≠0)
    (hs : IsSquare l) : test l x (x+D*l) (-2*D)=H x (x/D+l) := by
  rw [test_reduced l x hd,square_left hl hs,mul_left hl hx,square_left hl hs,
    zero_add,zero_add,show x/D+l=(x+D*l)/D by field_simp,div_right _ hu hd]

end ReciprocalSums.Arithmetic.Twisted
