import DotsCrossOrbit

/-! Direct horizontal lifts on a simple root or a nonsplit double root. -/
namespace DotsLift.CrossPrime.Residue
set_option autoImplicit false
set_option maxHeartbeats 440000

variable {p : ℕ} [Fact p.Prime] {α β x y : ℚ_[p]}

theorem stripe (h2 : p ≠ 2) (ha : ‖α‖ < 1) (hb : ‖β‖ = 1)
    (hx : ‖x‖ = 1) : SplitChart α β x x := by
  by_cases hs : IsSquare x
  · exact Or.inl ⟨hs,hs⟩
  let b : ℤ_[p] := ⟨β,hb.le⟩
  let X : ℤ_[p] := ⟨x,hx.le⟩
  have hn : ¬ IsSquare (PadicInt.toZMod X) := fun h => hs ((square_iff (u:=X) h2 hx).mpr h)
  obtain ⟨z,hz,hb'⟩ := shift ((unit_iff b).mp hb) hn
  obtain ⟨j,hj⟩ := (isSquare_iff_exists_sq _).mp hb'
  let J := (j.val:ℤ_[p])
  let w := J^2+b
  have he : PadicInt.toZMod w = z := by
    unfold w J
    rw [map_add,map_pow,map_natCast,ZMod.natCast_zmod_val,← hj,sub_add_cancel]
  have hw := (unit_iff w).mpr (by rw [he]; exact nz hz)
  have hws : ¬ IsSquare (w:ℚ_[p]) :=
    fun h => hz (he ▸ (square_iff (u:=w) h2 hw).mp h)
  have hq := pair h2 hw hx hws hs
  apply SplitChart.at_point (z:=(w:ℚ_[p])) (nonzero hx) (nonzero hx) hq
  · have h₀ : ‖((w:ℚ_[p])-α)-(w:ℚ_[p])‖ < ‖(w:ℚ_[p])‖ := by
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,hw]
      exact ha
    have h := (Ball.odd_near h2 h₀).2.2.mul hq
    rwa [div_mul_div_cancel₀ (nonzero hw)] at h
  · have hh : (w:ℚ_[p])-β = (J:ℚ_[p])^2 := by
      change (J:ℚ_[p])^2 + β - β = (J:ℚ_[p])^2
      ring
    rw [hh,← sq]
    exact (IsSquare.sq _).div (IsSquare.sq _)

theorem stripe_other (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ < 1)
    (hx : ‖x‖ = 1) (hy : y ≠ 0) (hs : IsSquare y) : SplitChart α β x y := by
  have hz := nonzero hx
  have g := (stripe h2 hb ha hx).exchange hz
  apply g.retag hz (mul_ne_zero hz hz) hz hy
  · rw [div_self hz]; exact IsSquare.one
  · rw [← sq]; exact hs.div (IsSquare.sq _)

theorem quiet_second (h2 : p ≠ 2) (ha : ‖α‖ = 1)
    (hd : ‖α-β‖ < 1) (hn : ¬ IsSquare α) (hy : ‖y‖ = 1) :
    SplitChart α β 1 y := by
  by_cases hs : IsSquare y
  · exact Or.inl ⟨IsSquare.one,hs⟩
  let a : ℤ_[p] := ⟨α,ha.le⟩
  have hn' : ¬IsSquare (PadicInt.toZMod a) := fun h => hn ((square_iff (u:=a) h2 ha).mpr h)
  obtain ⟨t,ht,s₁,s₂⟩ := shift_right hn'
  let z := (t.val:ℤ_[p])
  have he : PadicInt.toZMod z = t := by
    unfold z
    rw [map_natCast,ZMod.natCast_zmod_val]
  have hz := (unit_iff z).mpr (by rwa [he])
  have h₁ := (square_iff (u:=z) h2 hz).mpr (he.symm ▸ s₁)
  have hq : ¬IsSquare (PadicInt.toZMod (z-a)) := by rw [map_sub,he]; exact s₂
  have hu := (unit_iff (z-a)).mpr (nz hq)
  have h₂ : ¬IsSquare ((z-a:ℤ_[p]):ℚ_[p]) := fun h => hq ((square_iff (u:=z-a) h2 hu).mp h)
  rw [PadicInt.coe_sub] at h₂ hu
  change ‖(z:ℚ_[p])-α‖ = 1 at hu
  have ht' := pair h2 hu hy h₂ hs
  apply SplitChart.at_point (z:=(z:ℚ_[p])) one_ne_zero (nonzero hy) (by rwa [div_one]) ht'
  have hg : ‖((z:ℚ_[p])-β)-((z:ℚ_[p])-α)‖ < ‖(z:ℚ_[p])-α‖ := by
    rw [sub_sub_sub_cancel_left,hu]
    exact hd
  have hw := (Ball.odd_near h2 hg).2.2.mul ht'
  rw [one_mul]
  rwa [div_mul_div_cancel₀ (nonzero hu)] at hw

theorem nonsplit (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (hd : ‖α-β‖ < 1) (hn : ¬IsSquare α) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {g : ℚ_[p]} (hg : g ≠ 0) (he : ‖α-β‖ = ‖g‖^2) : SplitChart α β x y := by
  have hz := nonzero hx
  have ht := nonzero hy
  have h1 := nonzero ha
  have h2' := nonzero hb
  have hne : α-β ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))
  by_cases hs : IsSquare x
  · simpa using (quiet_second h2 ha hd hn hy).scale hz one_ne_zero hs IsSquare.one
  let c := α*(α-β)/g^2
  have hc : ‖c‖ = 1 := by
    unfold c
    rw [norm_div,norm_mul,norm_pow,ha,one_mul,he,div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]
  have hu := nonzero hc
  have hp := mul_ne_zero h1 hne
  have h : SplitChart α β x c := by
    apply (SplitChart.torsionA h1 h2' (sub_ne_zero.mp hne)).retag h1 hp hz hu
      (pair h2 hx ha hs hn)
    change IsSquare ((α*(α-β)/g^2)/(α*(α-β)))
    rw [div_right_comm,div_self hp]
    exact IsSquare.one.div (IsSquare.sq _)
  have hq : ‖y/c‖ = 1 := by rw [norm_div,hy,hc,div_one]
  have h' := quiet_second h2 ha hd hn hq
  have hw := SplitChart.mul h1 h2' (sub_ne_zero.mp hne) hz hu one_ne_zero
    (div_ne_zero ht hu) h h'
  rwa [mul_one,mul_div_cancel₀ _ hu] at hw

#print axioms stripe
#print axioms stripe_other
#print axioms nonsplit
end DotsLift.CrossPrime.Residue