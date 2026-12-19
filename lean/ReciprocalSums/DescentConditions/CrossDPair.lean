import ReciprocalSums.DescentConditions.CrossDAnnulus

/-! Nodal separation by the difference of the two chord abscissae. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

private theorem split_x (hx:x≠t) :
    let xp := (E m).addX x t ((E m).slope x t y z)
    let xn := (E m).addX x t ((E m).slope x t y ((E m).negY t z))
    (X xp-X xn)*(x-t)^2= -(y*z) := by
  intro xp xn
  have h := sub_ne_zero.mpr hx
  have h' := sub_ne_zero.mpr (Ne.symm hx)
  unfold xp xn X
  rw [Affine.slope_of_X_ne hx,Affine.slope_of_X_ne hx,neg_y]
  simp only [Affine.addX,ReciprocalSums.EllipticCurves.E]
  field_simp
  <;> ring

theorem collide (P Q : Points m) (hp : deep m P) (hq : deep m Q)
    (he : radius m P=radius m Q) (ha : deep m (P+Q)) (hb : deep m (P-Q)) :
    False := by
  cases P with
  | zero => exact hp
  | some x y h =>
    cases Q with
    | zero => exact hq
    | some t z h' =>
      obtain ⟨hy,_⟩ := inside h hp
      obtain ⟨hz,hv⟩ := inside h' hq
      change ‖X x‖=‖X t‖ at he
      by_cases hx : x=t
      · subst t
        have heq := (equation.mp h.1).trans (equation.mp h'.1).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hh|hh
        · subst z
          rw [sub_self] at hb
          exact hb
        rw [Affine.Point.add_of_Y_eq rfl (by rw [neg_y]; exact hh)] at ha
        exact ha
      have ht : ‖x-1‖=‖t-1‖ := by
        rw [X,X,norm_div,norm_div,nfour] at he
        linarith
      have hd : ‖x-t‖ ≤ ‖t-1‖ := by
        rw [show x-t=x-1-(t-1) by ring]
        exact sub_norm_le ht.le le_rfl
      rw [Affine.Point.add_of_X_ne hx] at ha
      rw [sub_eq_add_neg,Affine.Point.neg_some,Affine.Point.add_of_X_ne hx] at hb
      let xp := (E m).addX x t ((E m).slope x t y z)
      let xn := (E m).addX x t ((E m).slope x t y ((E m).negY t z))
      have h₁ : ‖X xp‖<1 := ha.2
      have h₂ : ‖X xn‖<1 := hb.2
      have hl : ‖X xp-X xn‖<1 := by
        rw [sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans_lt (max_lt h₁ (by rwa [norm_neg]))
      have hlt := mul_lt_of_lt_one_left (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) 2) hl
      have hh : ‖X xp-X xn‖ * ‖x-t‖^2 = ‖t-1‖^2 := by
        rw [←norm_pow,←norm_mul,split_x hx,norm_neg,norm_mul,hy,hz,ht,sq]
      rw [hh] at hlt
      nlinarith [norm_nonneg (x-t)]

end ReciprocalSums.CrossDyad.Node
