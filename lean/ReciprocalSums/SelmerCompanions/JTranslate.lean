import ReciprocalSums.SelmerCompanions.JTorsion
import ReciprocalSums.SelmerCompanions.JWitness

/-!
# Translation by geometric two-torsion on a Kummer witness

Translation by the point at the chosen root fixes the witness.
Translation by the point at zero reverses its sign.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
open ReciprocalSums.Selmer (radial radial_same radial_flip sign)
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] {m D r : k}
  (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2=m)

include hr in
theorem translate_zero (P : Points m D) (hn : P+P≠0) :
    witness r (P+T₀ hm hl hd)= -witness r P := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := (split_eq hr).mp h.1
    have hx : x≠0 := fun e => pow_ne_zero 2 hy (by rw [he,e]; ring)
    have hX : (J m D).addX x 0 ((J m D).slope x 0 y 0)=root D r*root D (-r)/x := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,J,zero_mul,sub_zero,add_zero]
      field_simp
      linear_combination he-x^2*(sum_roots D hr)
    have hY : (J m D).addY x 0 y ((J m D).slope x 0 y 0)=
        -(root D r*root D (-r))*y/x^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [T₀,Affine.Point.add_of_X_ne hx,witness_some,witness_some,hX,hY]
    have hh : distance D r-(-root D r)^2= -(root D r*root D (-r)) := by
      unfold distance;ring
    have hh' := hh.trans_ne (neg_ne_zero.mpr
      (mul_ne_zero (root_ne hd hl hr) (root_ne hd hl ((neg_sq r).trans hr))))
    have hx' : x-root D r-(-root D r)≠0 := by simpa using hx
    have ht := radial_flip hh' hx' hy
    rw [hh,show x-root D r-(-root D r)=x by ring,
      show (-root D r*(x-root D r)-distance D r)/x=root D r*root D (-r)/x-root D r by
        unfold distance;field_simp;ring] at ht
    exact ht

theorem translate_same (P : Points m D) (hn : P+P≠0) :
    witness r (P+T hm hl hd hr)=witness r P := by
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y≠0 := fun e => hn (Affine.Point.add_self_of_Y_eq (by rw [neg_y,e,neg_zero]))
    have he := (split_eq hr).mp h.1
    have hx : x≠root D r := fun e => pow_ne_zero 2 hy (by rw [he,e]; ring)
    have hd' : distance D r≠0 :=
      mul_ne_zero (root_ne hd hl hr) (sub_ne_zero.mpr (root_diff hm hd hr))
    have hX : (J m D).addX x (root D r) ((J m D).slope x (root D r) y 0)=
        distance D r/(x-root D r)+root D r := by
      rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX,J,zero_mul,sub_zero,add_zero,distance]
      field_simp
      linear_combination he-(x-root D r)^2*(sum_roots D hr)
    have hY : (J m D).addY x (root D r) y ((J m D).slope x (root D r) y 0)=
        -distance D r*y/(x-root D r)^2 := by
      rw [Affine.addY,neg_y,Affine.negAddY,hX,Affine.slope_of_X_ne hx]
      field_simp
      ring
    rw [T,Affine.Point.add_of_X_ne hx,witness_some,witness_some,hX,hY,add_sub_cancel_right]
    exact radial_same hd' (sub_ne_zero.mpr hx) hy

include hm hl hd hr in
theorem translate_two (P Q : Points m D) (hn : P+P≠0) (hQ : Q+Q=0) :
    witness r (P+Q)=sign k (mark (root D r) Q)*witness r P := by
  rcases two_cases hm hl hd hr Q hQ with rfl|rfl|rfl|rfl
  · simp
  · rw [translate_zero hm hl hd hr P hn,mark_T₀ hm hl hd (root_ne hd hl hr),
      ReciprocalSums.Selmer.sign_neg_one,neg_one_mul]
  · rw [translate_same hm hl hd hr P hn,mark_T_self,ReciprocalSums.Selmer.sign_one,one_mul]
  have hn' : P+T₀ hm hl hd+(P+T₀ hm hl hd)≠0 := by
    rw [add_add_add_comm,double_T₀,add_zero];exact hn
  rw [mark_T_other hm hl hd hr,←add_T₀_T hm hl hd hr,←add_assoc,
    translate_same hm hl hd hr _ hn',translate_zero hm hl hd hr P hn,
    ReciprocalSums.Selmer.sign_neg_one,neg_one_mul]

end ReciprocalSums.SelmerCompanions
