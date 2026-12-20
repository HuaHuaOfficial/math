import ReciprocalSums.SimultaneousPrimes.CrossOrbit

/-! Good odd places: a direct proof of all four unit pairs. -/
namespace ReciprocalSums.CrossPrime.Residue
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {p : ℕ} [Fact p.Prime] {α β x y : ℚ_[p]}

theorem from_product {z : ℚ_[p]} (hz : z ≠ 0) (ha : z-α ≠ 0)
    (hs : IsSquare (z*(z-α)*(z-β))) : SplitChart α β z (z-α) := by
  apply SplitChart.at_point (z:=z) hz ha (by rw [div_self hz]; exact IsSquare.one)
    (by rw [div_self ha]; exact IsSquare.one)
  convert hs.div (IsSquare.sq (z*(z-α))) using 1
  field_simp

theorem lift_non (h2 : p ≠ 2) (a b : ℤ_[p])
    (ha : IsSquare (PadicInt.toZMod a)) (hb : IsSquare (PadicInt.toZMod b))
    (hd : PadicInt.toZMod a ≠ PadicInt.toZMod b) :
    Witness (a:ℚ_[p]) (b:ℚ_[p]) := by
  obtain ⟨t,ht⟩ := FiniteField.exists_nonsquare
    (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact h2)
  obtain ⟨z,hz,hza,hzb,hr⟩ := mobius ha hb hd ht
  let w := (z.val:ℤ_[p])
  have hw : PadicInt.toZMod w = z := by
    unfold w
    rw [map_natCast,ZMod.natCast_zmod_val]
  have h₀ := (unit_iff w).mpr (by rw [hw]; exact nz hz)
  have h₁ := (unit_iff (w-a)).mpr (by rw [map_sub,hw]; exact sub_ne_zero.mpr hza)
  have h₂ := (unit_iff (w-b)).mpr (by rw [map_sub,hw]; exact sub_ne_zero.mpr hzb)
  have he : IsSquare (z*(z-PadicInt.toZMod a)*(z-PadicInt.toZMod b)) := by
    have hi := sub_ne_zero.mpr hzb
    convert (two_neg hz hr).mul (IsSquare.sq (z-PadicInt.toZMod b)) using 1
    field_simp
  have hu : ‖((w*(w-a)*(w-b):ℤ_[p]):ℚ_[p])‖ = 1 := by
    rw [PadicInt.coe_mul,PadicInt.coe_mul,norm_mul,norm_mul,h₀,h₁,h₂,one_mul,one_mul]
  have hs := (square_iff (u:=w*(w-a)*(w-b)) h2 hu).mpr (by
    rw [map_mul,map_mul,map_sub,map_sub,hw]
    exact he)
  rw [PadicInt.coe_mul,PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_sub] at hs
  rw [PadicInt.coe_sub] at h₁
  refine ⟨_,_,h₀,h₁,from_product (nonzero h₀) (nonzero h₁) hs,?_⟩
  intro hm
  exact hz (hw ▸ (square_iff (u:=w) h2 h₀).mp hm)

theorem witness (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (hc : ‖α-β‖ = 1) : Witness α β := by
  have hna := nonzero ha
  have hnb := nonzero hb
  have hne := sub_ne_zero.mp (nonzero hc)
  by_cases hs : IsSquare α
  · by_cases ht : IsSquare β
    · let a : ℤ_[p] := ⟨α,ha.le⟩
      let b : ℤ_[p] := ⟨β,hb.le⟩
      have he := (unit_iff (a-b)).mp (by rw [PadicInt.coe_sub]; exact hc)
      rw [map_sub] at he
      exact lift_non h2 a b ((square_iff (u:=a) h2 ha).mp hs)
        ((square_iff (u:=b) h2 hb).mp ht) (sub_ne_zero.mp he)
    exact ⟨_,_,hb,by rw [norm_neg,hc],SplitChart.torsionB hna hnb hne,ht⟩
  exact ⟨_,_,ha,by rw [norm_mul,ha,hc,one_mul],SplitChart.torsionA hna hnb hne,hs⟩

theorem good_first (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (hc : ‖α-β‖ = 1) (hx : ‖x‖ = 1) : SplitChart α β x 1 := by
  apply line h2 (nonzero ha) (nonzero hb) (sub_ne_zero.mp (nonzero hc))
    (witness h2 ha hb hc) _ hx
  apply witness h2 (by rw [norm_neg,hb]) hc
  rw [show -β-(α-β) = -α by ring,norm_neg,ha]

theorem good (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (hc : ‖α-β‖ = 1) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    SplitChart α β x y := by
  have h₁ := good_first h2 ha hb hc hx
  have h₂ := (good_first (α:= -α) (β:=β-α) h2 (by rw [norm_neg,ha])
    (by rw [norm_sub_rev,hc]) (by rw [show -α-(β-α) = -β by ring,norm_neg,hb]) hy).shift
  rw [neg_neg,sub_neg_eq_add,sub_add_cancel] at h₂
  simpa only [one_mul,mul_one] using
    SplitChart.mul (nonzero ha) (nonzero hb) (sub_ne_zero.mp (nonzero hc))
      (nonzero hx) one_ne_zero one_ne_zero (nonzero hy) h₁ h₂

end ReciprocalSums.CrossPrime.Residue
