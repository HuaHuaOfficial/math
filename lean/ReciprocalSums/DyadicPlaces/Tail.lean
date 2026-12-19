import ReciprocalSums.DyadicPlaces.Radius

/-! The same global cost controls each spectator. A hypothetical
counterexample must carry a different dyadic size, so it becomes the
third coordinate of another tagged triple. No parameter decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
variable {H S T a b c d e : ℚ}

lemma FiveMark.swap (m : FiveMark H a b c d e) : FiveMark H a b c e d :=
  ⟨m.tag,m.he,m.hd,by linarith [m.hs],by linarith [m.hi]⟩

lemma FiveMark.tail (m : FiveMark H a b c d e) : ((d:ℝ)-b)^2 ≤ cost H c := by
  have hp := m.pair
  obtain ⟨ha,hb,hc,he,hn,hd⟩ := m.tag
  by_contra! bad
  have hdb : d≠b := by
    intro eq
    rw [eq,sub_self] at bad
    linarith [sq_nonneg ((a:ℝ)-b)]
  have hbd : d₂ b ≠ d₂ d := by
    intro e'
    apply bad.not_ge
    exact FiveMark.pair (H:=H) (a:=d) (b:=b) (c:=c) (d:=a) (e:=e)
      ⟨⟨m.hd,hb,hc,e'.symm,hn,hdb⟩,ha,m.he,by linarith [m.hs],by linarith [m.hi]⟩
  let S := a+b+d
  let T := 1/a+1/b+1/d
  have h : Shape S T a b d := ⟨rfl,rfl⟩
  have t : Tags a b d := ⟨ha,hb,m.hd,he,hbd,hd⟩
  let P := {z : ℝ | ((S:ℝ)-z)*disc (S:ℝ) T z ≤ ((T:ℝ)*z-1)*cost H c}
  have hP : IsClosed P := by
    unfold P disc
    exact isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨_,_,hlt,hgt⟩ := h.rotate.positive hb m.hd ha
  have hD := h.rotate.disc_pos hb m.hd ha hdb.symm
  have htest : (a:ℝ) ∈ P := by
    apply closed_transfer hP h t (by unfold S;linarith [m.hs,m.he]) hgt hlt hD
    intro p q z h' t' hq
    have m' : FiveMark H p q c z e :=
      ⟨⟨t'.ha,t'.hb,hc,t'.he,by rwa [hq],t'.hd⟩,t'.hc,m.he,
        by linarith [h.hs,h'.hs,m.hs],by linarith [h.hi,h'.hi,m.hi]⟩
    have hpos : 1 < (T:ℝ)*z := by exact_mod_cast (h'.positive t'.ha t'.hb t'.hc).2.2.2
    have eq : ((S:ℝ)-z)*disc (S:ℝ) T z=((T:ℝ)*z-1)*((p:ℝ)-q)^2 := by
      have hh := disc_pair t'.ha t'.hb t'.hc h'
      unfold disc at *
      exact_mod_cast hh
    change ((S:ℝ)-z)*disc (S:ℝ) T z ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left m'.pair (sub_nonneg.mpr hpos.le)
  have eq : ((S:ℝ)-a)*disc (S:ℝ) T a=((T:ℝ)*a-1)*((b:ℝ)-d)^2 := by
    have hh := disc_pair hb m.hd ha h.rotate
    unfold disc at *
    exact_mod_cast hh
  have hpos : 1 < (T:ℝ)*a := by exact_mod_cast hgt
  change ((S:ℝ)-a)*disc (S:ℝ) T a ≤ ((T:ℝ)*a-1)*cost H c at htest
  rw [eq,sub_sq_comm] at htest
  exact bad.not_ge ((mul_le_mul_iff_right₀ (sub_pos.mpr hpos)).mp htest)

end ReciprocalSums.Diophantine.Dyadic
