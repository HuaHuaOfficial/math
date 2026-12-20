import ReciprocalSums.DescentConditions.CrossDNode
import ReciprocalSums.DescentConditions.CrossDPrice

/-! The genuine local multiplier 2-F.  Its coefficient does not include
an F² term.  The odd part depends on g alone. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

theorem high_twice (P:(E m).Nonsingular x y)
    (hm:Sat (U m) 0) (hx:2≤‖X x‖) :
    Tube.ball 1 ((.some x y P:Points m)+.some x y P) := by
  by_cases hn:y=(E m).negY x y
  · rw [Affine.Point.add_self_of_Y_eq hn]
    exact Tube.zero_in (by norm_num)
  have hh: 0<‖(2*Y x y+X x)^2‖ := by
    have h0 : 2*Y x y+X x≠0 := by
      intro he
      apply hn
      rw [neg_y]
      unfold X Y at he
      linear_combination 8*he
    exact norm_pos_iff.mpr (pow_ne_zero _ h0)
  rw [Affine.Point.add_self_of_Y_ne hn]
  apply node_large_in hm
  apply le_of_mul_le_mul_right _ hh
  rw [←norm_mul,twice_eq P hn,norm_pow ((X x)^2-U m)]
  have hd : (2*Y x y+X x)^2=(1+4*X x)*X x*(X x+4*U m) := by
    linear_combination 4*scale P
  rw [hd,norm_mul,norm_mul]
  · have h₁ : ‖1+4*X x‖≤‖X x‖^2/4 := by
      apply add_norm_le
      · rw [norm_one];nlinarith
      rw [norm_mul,nfour]
      nlinarith
    have h₂ : ‖X x+4*U m‖≤‖X x‖ :=
      add_norm_le le_rfl ((Tube.mul_unit nfour.le hm.bound).trans (by linarith))
    have h₃ : ‖(X x)^2-U m‖=‖X x‖^2 := by
      rw [sub_eq_add_neg,norm_dominates,norm_pow]
      rw [norm_neg,norm_pow];nlinarith [hm.bound]
    rw [h₃]
    calc
      _ ≤ 4*(‖X x‖^2/4*‖X x‖*‖X x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) h₂
            (norm_nonneg _) (by positivity)) (by norm_num)
      _ = _ := by ring

variable {g:ℕ} {F:Type*} [Field F] {κ:F→+*C} {f:F→+*F} {d:F}

theorem Depth.high_poly (hm:Depth m g) (hf:Lift κ f) (hd:κ d=m)
    (he:f d=d) (P:Points d) (hi:high m (pointHom κ hd P)) :
    let φ:=pointHom f he
    Tube.ball 1 (pointHom κ hd ((2:ℕ) • (P+P-φ P))) := by
  intro φ
  cases P with
  | zero =>
    simp only [show (Affine.Point.zero:Points d)=0 from rfl,map_zero,zero_add,sub_zero,smul_zero]
    exact Tube.zero_in (by norm_num)
  | some u v h =>
    have P := (nonsingular_map κ hd _ _).mpr h
    have h₁ := (nonsingular_map f he _ _).mpr h
    have Q := (nonsingular_map κ hd _ _).mpr h₁
    rw [map_nsmul,map_sub,map_add]
    change Tube.ball 1 ((2:ℕ) •
      ((.some _ _ P:Points m)+.some _ _ P-.some _ _ Q))
    have hm' := node_sample_bound hm.mark
    by_cases hu:‖X (κ u)‖=1
    · obtain ⟨a,ha⟩:=Sat.exists_of hu.le
      obtain ⟨b,hb⟩:=Sat.exists_of (y_bdd P hm.mark.bound hu.le)
      obtain ⟨ht,hz,_⟩:=hf.steps u v ha hb
      have hq := node_unit_case hm.mark P Q hu ha hb ht hz
      rw [two_smul]
      exact (Tube.sum hm' le_rfl hq hq).1
    change 1≤‖X (κ u)‖ at hi
    have hx : ‖X (κ u)‖≤1/2 ∨ 2≤‖X (κ u)‖ := by
      simpa only [X,map_div₀,map_sub,map_one,map_ofNat] using
        hf.gap ((u-1)/4) (by simpa only [X,map_div₀,map_sub,map_one,map_ofNat] using hu)
    have hh := hx.resolve_left (by linarith)
    have hp:=high_twice P hm.mark hh
    have hq:=high_twice Q hm.mark (by rw [hf.iso_x];exact hh)
    rw [smul_sub,smul_add,two_smul,two_smul,sub_eq_add_neg]
    exact (Tube.sum hm' le_rfl (Tube.sum hm' le_rfl hp hp).1 (Tube.neg le_rfl hq)).1

theorem Depth.uniform [CharZero F] (hm:Depth m g) (hf:Lift κ f) (hd:κ d=m)
    (he:f d=d) (P:Points d) :
    let φ:=pointHom f he
    Tube.ball (1/2) (pointHom κ hd (((16:ℕ)*price g) • (P+P-φ P))) := by
  intro φ
  obtain ⟨k,hk,h⟩ := hm.reach hf hd P
  have hh := hm.high_poly hf hd he _ h
  dsimp only at hh
  have ht : Tube.ball 1 (pointHom κ hd (((8:ℕ)*k) • (P+P-φ P))) := by
    rw [show (8:ℕ)*k=2*(4*k) by ring, mul_smul,mul_smul,
      smul_sub k,smul_add k,smul_sub (4:ℕ),smul_add (4:ℕ)]
    simpa only [φ,map_nsmul] using hh
  have hq := node_sample_bound hm.mark
  obtain ⟨w,hw⟩ := hk
  have hu : Tube.ball 1 (w • (pointHom κ hd (((8:ℕ)*k) • (P+P-φ P)))) :=
    (Tube.bounded hq).nsmul_mem ht w
  rw [←map_nsmul,←mul_smul] at hu
  rw [hw,show (16:ℕ)*(k*w)=2*(w*(8*k)) by ring,mul_smul,two_smul,map_add]
  exact Tube.shrink hq le_rfl hu

end ReciprocalSums.CrossDyad.Node
