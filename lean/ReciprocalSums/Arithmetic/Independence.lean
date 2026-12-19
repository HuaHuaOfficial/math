import ReciprocalSums.Arithmetic.Ordinary

/-! Independence of m and 1-m, and the actual odd valuation at W. -/
set_option autoImplicit false
namespace ReciprocalSums.Ordinary
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Scaled
variable {K d X Y T U V W : ℕ} {ε m : ℚ}

theorem at_numerator (h : Frame d X Y T U V m) (hp : W.Prime) (ht : W∣T) :
    padicValRat W m=1 ∧ padicValRat W (1-m)=0 ∧ padicValRat W (m*(1-m))=1 := by
  let _ : Fact W.Prime := ⟨hp⟩
  have hz := h.zsq.ne_zero
  have hd := coprime_free hp h.cpt ht
  have hn : ¬ W∣16*d^2*X*Y := by
    intro he
    apply hd
    rw [frame_eq h,show 16*(d^2*X*Y)=16*d^2*X*Y by ring]
    exact dvd_add ht he
  have hn' : 16*d^2*X*Y≠0 := fun he => hn (he ▸ dvd_zero _)
  have ht' := h.tsq.ne_zero
  have hm : padicValRat W m=1 := by
    rw [h.mval,padicValRat.div (by positivity) (by positivity),
      vp_one hp h.tsq ht,vp_zero hp hd,sub_zero]
  have hl : padicValRat W (1-m)=0 := by
    rw [h.lval,padicValRat.div (by positivity) (by positivity),
      vp_zero hp hn,vp_zero hp hd,sub_zero]
  exact ⟨hm,hl,by rw [padicValRat.mul h.positive.1.ne'
    (sub_ne_zero.mpr h.positive.2.ne'),hm,hl,add_zero]⟩

theorem sample_independent (s : Sample K ε m) :
    ¬ IsSquare m ∧ ¬ IsSquare (1-m) ∧ ¬ IsSquare (m*(1-m)) := by
  obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,sel,hy,hm,rfl⟩ := s
  have h := (sel.input plan hy hm).f
  refine ⟨h.nonsquare.1,h.nonsquare.2,fun hs => ?_⟩
  have he := ReciprocalSums.Diophantine.Parity.E.square sel.wp hs
  rw [ReciprocalSums.Diophantine.Parity.E,(at_numerator h sel.wp (dvd_mul_left W Q)).2.2,Int.even_iff] at he
  exact (by decide : ¬ (1:ℤ)%2=0) he

end ReciprocalSums.Ordinary
