import ReciprocalSums.SimultaneousPrimes.CrossMove
import ReciprocalSums.SimultaneousPrimes.CrossWindow
import Mathlib.Tactic.Positivity

/-! The six linear labels have distinct directions; all seven original
    numerators are positive already at (1,4). -/
namespace ReciprocalSums.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem pairs {U V J I L : ℤ} (hU : 0 < U) (hV : U < V)
    (hJ : 0 < J) (hIJ : J < I) (hL : 0 < L) (hLZ : L < U*J)
    (hTP : I*L < J*(U*J)) (i j : Fin 6) (h : i < j) :
    ![1,0,-1,-U,-I,-U*J] i * ![0,1,1,V,J,L] j ≠
    ![1,0,-1,-U,-I,-U*J] j * ![0,1,1,V,J,L] i := by
  have hI := hJ.trans hIJ
  have hZ := hL.trans hLZ
  have hNT : U*J < I*V := by
    linarith only [mul_lt_mul_of_pos_right hV hJ,mul_lt_mul_of_pos_left hIJ (hU.trans hV)]
  have hNP : U*L < U*J*V := by
    linarith only [mul_lt_mul_of_pos_right hV hZ,mul_lt_mul_of_pos_left hLZ hU]
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
  all_goals intro he
  · change (1:ℤ)*1=0*0 at he
    linarith only [he]
  · change (1:ℤ)*1=(-1)*0 at he
    linarith only [he]
  · change (1:ℤ)*V=(-U)*0 at he
    linarith only [hU,hV,he]
  · change (1:ℤ)*J=(-I)*0 at he
    linarith only [hJ,he]
  · change (1:ℤ)*L=(-U)*J*0 at he
    linarith only [hL,he]
  · change (0:ℤ)*1=(-1)*1 at he
    linarith only [he]
  · change (0:ℤ)*V=(-U)*1 at he
    linarith only [hU,he]
  · change (0:ℤ)*J=(-I)*1 at he
    linarith only [hI,he]
  · change (0:ℤ)*L=(-U)*J*1 at he
    linarith only [hZ,he]
  · change ((-1):ℤ)*V=(-U)*1 at he
    linarith only [hV,he]
  · change ((-1):ℤ)*J=(-I)*1 at he
    linarith only [hIJ,he]
  · change ((-1):ℤ)*L=(-U)*J*1 at he
    linarith only [hLZ,he]
  · change ((-U):ℤ)*J=(-I)*V at he
    linarith only [hNT,he]
  · change ((-U):ℤ)*L=(-U)*J*V at he
    linarith only [hNP,he]
  · change ((-I):ℤ)*L=(-U)*J*J at he
    linarith only [hTP,he]

private theorem rows {F : Forms 6}
    (hd : ∀ i j, i ≠ j → F.left i * F.right j ≠ F.left j * F.right i)
    (i : Fin 6) : F.left i ≠ 0 ∨ F.right i ≠ 0 := by
  obtain ⟨j,hj⟩ : ∃ j, i ≠ j := by
    by_cases hi : i=0
    · exact ⟨1,by rw [hi]; decide⟩
    · exact ⟨0,hi⟩
  by_cases hi : F.left i = 0
  · right
    intro he
    exact hd i j hj (by rw [hi,he,mul_zero,zero_mul])
  exact Or.inl hi

theorem positive_labels {A D a b : ℤ} (hD : 0 < D) (hK : 25*D < A)
    (ha : 0 < a) (hab : a < b) (hq : 0 < mQ A D a b 1 4)
    (hn : ¬ ∃ z : ℤ, disc (moving A D a b) = z^2) :
    mGuard A D a b ≠ 0 ∧ Nondegenerate (moving A D a b) ∧
    ∀ j, 0 < V (moving A D a b) (1:ℤ) 4 j := by
  have hA : 0 < A := by omega
  have hb := ha.trans hab
  have ha₂ : 0 < a^2 := by positivity
  have hb₂ : a^2 < b^2 := by nlinarith
  have hB : 0 < mB a b := sub_pos.mpr hb₂
  have hC : 0 < mC a b := by unfold mC; positivity
  have hN : 0 < mN a b 1 4 := by unfold mN; linarith
  have hP : 0 < mP A D a b 1 4 := by
    unfold mQ at hq
    linarith only [hq,show 0 < D*(mB a b)^2*(4-1)*mN a b 1 4 by positivity]
  have hT : 0 < mT A D a b 1 4 := by
    unfold mP at hP
    have ht : 0 < a^2*mT A D a b 1 4 := by
      linarith only [hP,show 0 < D*mB a b*mC a b*mN a b 1 4 by positivity]
    exact pos_of_mul_pos_right ht ha₂.le
  have hIJ : mJ A D a b < mI A D a b := by
    apply sub_pos.mp
    rw [show mI A D a b - mJ A D a b = mB a b*mC a b*D by unfold mI mJ mB; ring]
    positivity
  have hJ : 0 < mJ A D a b := by
    have := hT
    unfold mT at this
    linarith only [this,hIJ]
  have hI := hJ.trans hIJ
  have hH : 0 < mH A D a b := by
    have ht : 0 < a^2*mH A D a b := by
      rw [show a^2*mH A D a b = mJ A D a b + (mB a b)^2*D by
        unfold mH mJ mB mC
        ring]
      positivity
    exact pos_of_mul_pos_right ht ha₂.le
  let L := a^2*mJ A D a b-D*mB a b*mC a b*b^2
  have hL : 0 < L := by
    have he : 4*L=mP A D a b 1 4+a^2*mJ A D a b := by
      dsimp [L,mP,mT,mN,mJ,mI,mB,mC]
      ring
    linarith only [he,hP,mul_pos ha₂ hJ]
  have hLZ : L < a^2*mJ A D a b := by
    exact sub_lt_self _ (by positivity)
  have hTP : mI A D a b*L < mJ A D a b*(a^2*mJ A D a b) := by
    apply sub_pos.mp
    rw [show mJ A D a b*(a^2*mJ A D a b)-mI A D a b*L =
        D*mB a b*mC a b*(A*a^2*(mB a b)^2) by
      dsimp [L,mJ,mI,mB,mC]
      ring]
    positivity
  let F := moving A D a b
  have hdet : ∀ i j, i ≠ j → F.left i * F.right j ≠ F.left j * F.right i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact pairs ha₂ hb₂ hJ hIJ hL hLZ hTP i j h
    · exact (pairs ha₂ hb₂ hJ hIJ hL hLZ hTP j i h).symm
  have hv : ∀ j, 0 < V F (1:ℤ) 4 j := by
    dsimp only [F]
    rw [moving_value]
    rintro (_|i)
    · exact hq
    fin_cases i
    · exact one_pos
    · change (0:ℤ)<4; norm_num
    · change (0:ℤ)<4-1; norm_num
    · exact hN
    · exact hT
    · exact hP
  have hc : F.c < 0 := by
    change -D*mB a b^2*b^2 < 0
    rw [neg_mul,neg_mul]
    exact neg_neg_of_pos (by positivity)
  exact ⟨(show 0 < mGuard A D a b by unfold mGuard; positivity).ne',
    ⟨rows (F:=F) hdet,hdet,positive_discriminant (F:=F) (hv none) hc,hn⟩,hv⟩

end ReciprocalSums.CrossPrime.Prepare
