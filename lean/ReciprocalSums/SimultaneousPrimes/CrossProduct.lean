import ReciprocalSums.SimultaneousPrimes.CrossChart

/-!
Direct multiplicative closure of the four-branch affine chart. The
crossed products require no division by a coordinate at a root. When
the two affine coordinates agree, two out of three nonzero factors
already show that the product is the infinity class.
-/
namespace ReciprocalSums.CrossPrime.SplitChart
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {k : Type*} [Field k]
variable {α β x y X Y z Z i j l I J L : k}

theorem scale (h : SplitChart α β x y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hs : IsSquare X) (ht : IsSquare Y) :
    SplitChart α β (x*X) (y*Y) := by
  rcases h with ⟨hx,hy⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact Or.inl ⟨hx.mul hs,hy.mul ht⟩
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp hs
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp ht
  have hv0 : v ≠ 0 := fun h0 => hX (by simp [hv,h0])
  have hw0 : w ≠ 0 := fun h0 => hY (by simp [hw,h0])
  refine Or.inr ⟨z,i/v,j/w,l/(v*w),?_,?_,?_⟩
  · rw [hi,hv]; field_simp
  · rw [hj,hw]; field_simp
  · rw [hl,hv,hw]; field_simp

theorem pair_square (hz : z ≠ 0) (hi : z = x*i^2) (hI : z = X*I^2) :
    IsSquare (x*X) := by
  have hi0 : i ≠ 0 := fun h0 => hz (by simp [hi,h0])
  have hI0 : I ≠ 0 := fun h0 => hz (by simp [hI,h0])
  refine (isSquare_iff_exists_sq _).mpr ⟨z/(i*I),?_⟩
  rw [div_pow,mul_pow]
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hi0) (pow_ne_zero 2 hI0))).mpr
  calc
    x*X * (i^2*I^2) = (x*i^2) * (X*I^2) := by ring
    _ = z^2 := by rw [← hi,← hI,sq]

theorem same (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (hx : x ≠ 0) (hy : y ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (hi : z = x*i^2) (hj : z-α = y*j^2) (hl : z-β = x*y*l^2)
    (hI : z = X*I^2) (hJ : z-α = Y*J^2) (hL : z-β = X*Y*L^2) :
    IsSquare (x*X) ∧ IsSquare (y*Y) := by
  have third (h : z-β ≠ 0) : IsSquare ((x*X)*(y*Y)) := by
    rw [show x*X*(y*Y) = x*y*(X*Y) by ring]
    exact pair_square h hl hL
  by_cases h0 : z = 0
  · have h1 := pair_square (show z-α ≠ 0 by simp [h0,ha]) hj hJ
    have h2 := third (by simp [h0,hb])
    exact ⟨by simpa only [mul_div_cancel_right₀ _ (mul_ne_zero hy hY)] using h2.div h1,h1⟩
  have h1 := pair_square h0 hi hI
  refine ⟨h1,?_⟩
  by_cases ha' : z = α
  · have h2 := third (by rw [ha']; exact sub_ne_zero.mpr hab)
    simpa only [mul_div_cancel_left₀ _ (mul_ne_zero hx hX)] using h2.div h1
  exact pair_square (sub_ne_zero.mpr ha') hj hJ

/-- The same common mixed monomial occurs in all three squares. -/
theorem crossed
    (hi : z = x*i^2) (hj : z-α = y*j^2) (hl : z-β = x*y*l^2)
    (hI : Z = X*I^2) (hJ : Z-α = Y*J^2) (hL : Z-β = X*Y*L^2) :
    x*X*(Y*i*J*L-y*I*j*l)^2 - y*Y*(X*j*I*L-x*J*i*l)^2 = α*(z-Z)^2 ∧
    x*X*(Y*i*J*L-y*I*j*l)^2 - (x*X)*(y*Y)*(l*I*J-L*i*j)^2 = β*(z-Z)^2 := by
  constructor
  · calc
      x*X*(Y*i*J*L-y*I*j*l)^2 - y*Y*(X*j*I*L-x*J*i*l)^2 =
        (x*i^2)*(Y*J^2)*(X*Y*L^2)+(X*I^2)*(y*j^2)*(x*y*l^2)
        -(y*j^2)*(X*I^2)*(X*Y*L^2)-(Y*J^2)*(x*i^2)*(x*y*l^2) := by ring
      _ = α*(z-Z)^2 := by rw [← hl,← hL,← hi,← hI,← hj,← hJ]; ring
  · calc
      x*X*(Y*i*J*L-y*I*j*l)^2 - (x*X)*(y*Y)*(l*I*J-L*i*j)^2 =
        (x*i^2)*(Y*J^2)*(X*Y*L^2)+(X*I^2)*(y*j^2)*(x*y*l^2)
        -(x*y*l^2)*(X*I^2)*(Y*J^2)-(X*Y*L^2)*(x*i^2)*(y*j^2) := by ring
      _ = β*(z-Z)^2 := by rw [← hl,← hL,← hi,← hI,← hj,← hJ]; ring

theorem mul (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β)
    (hx : x ≠ 0) (hy : y ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0)
    (h : SplitChart α β x y) (h' : SplitChart α β X Y) :
    SplitChart α β (x*X) (y*Y) := by
  rcases h with ⟨hs,ht⟩|⟨z,i,j,l,hi,hj,hl⟩
  · rw [mul_comm x X,mul_comm y Y]
    exact h'.scale hx hy hs ht
  rcases h' with ⟨hs,ht⟩|⟨Z,I,J,L,hI,hJ,hL⟩
  · exact scale (Or.inr ⟨z,i,j,l,hi,hj,hl⟩) hX hY hs ht
  by_cases hz : z = Z
  · rw [← hz] at hI hJ hL
    exact Or.inl (same ha hb hab hx hy hX hY hi hj hl hI hJ hL)
  obtain ⟨h₁,h₂⟩ := crossed hi hj hl hI hJ hL
  have h0 := pow_ne_zero 2 (sub_ne_zero.mpr hz)
  refine Or.inr ⟨x*X*((Y*i*J*L-y*I*j*l)/(z-Z))^2,
    (Y*i*J*L-y*I*j*l)/(z-Z),(X*j*I*L-x*J*i*l)/(z-Z),(l*I*J-L*i*j)/(z-Z),rfl,?_,?_⟩
  · rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
      sub_eq_iff_eq_add,div_eq_iff h0,add_mul,div_mul_cancel₀ _ h0]
    exact (sub_eq_iff_eq_add.mp h₁).trans (add_comm _ _)
  · rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
      sub_eq_iff_eq_add,div_eq_iff h0,add_mul,div_mul_cancel₀ _ h0]
    exact (sub_eq_iff_eq_add.mp h₂).trans (add_comm _ _)

end ReciprocalSums.CrossPrime.SplitChart
