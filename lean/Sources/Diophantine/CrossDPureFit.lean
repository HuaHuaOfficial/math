import DotsCrossDAtPlace

/-! Good reduction after removing an even square weight. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsLift.CrossPrime.Triad.Clean
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime] {α β:ℚ}

private theorem norm_num_den (p:ℕ) [Fact p.Prime] (z : ℚ) :
    ‖(z.num:ℚ_[p])‖ = ‖algebraMap ℚ ℚ_[p] z‖ * ‖(z.den:ℚ_[p])‖ := by
  have e := congrArg (algebraMap ℚ ℚ_[p]) z.mul_den_eq_num
  rw [map_mul,map_natCast,map_intCast] at e
  rw [←e,norm_mul]

private theorem clean_den {z:ℚ} (hz : ‖algebraMap ℚ ℚ_[p] z‖≤1) : ¬p∣z.den := by
  intro he
  have hn : (p:ℤ)∣z.num := by
    apply Padic.norm_intCast_lt_one_iff.mp
    rw [norm_num_den]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt
      (Padic.norm_natCast_lt_one_iff.mpr he)
  have h := Nat.dvd_gcd (show p∣z.num.natAbs from Int.natAbs_dvd_natAbs.mpr hn) he
  rw [z.reduced.gcd_eq_one] at h
  exact hp.out.not_dvd_one h

private theorem clean_num {z:ℚ} (hz : ‖algebraMap ℚ ℚ_[p] z‖=1) : ¬p∣z.num.natAbs := by
  intro he
  have hn : (p:ℤ)∣z.num := Int.natAbs_dvd_natAbs.mp he
  have hl : ‖(z.num:ℚ_[p])‖<1 := Padic.norm_intCast_lt_one_iff.mpr hn
  rw [norm_num_den,hz,Padic.norm_natCast_eq_one_iff.mpr
      (hp.out.coprime_iff_not_dvd.mpr (clean_den hz.le)),one_mul] at hl
  exact lt_irrefl _ hl


theorem cover_fit (ho:p≠2) (hx:‖(α:ℚ_[p])‖=1) (hy:‖(β:ℚ_[p])‖=1)
    (hz:‖(α:ℚ_[p])-(β:ℚ_[p])‖=1) : ¬p∣Series.cover α β := by
  have h₂:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have ht:‖(2:ℚ_[p])‖=1:=by
    simpa using Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr h₂)
  have h₁:‖(16:ℚ_[p])‖=1:=by rw [show (16:ℚ_[p])=2^4 by norm_num,norm_pow,ht,one_pow]
  have hg (a:ℚ):algebraMap ℚ ℚ_[p] a=(a:ℚ_[p]):=by simp
  have hd:‖algebraMap ℚ ℚ_[p] (E α β).Δ‖=1:=by
    rw [discriminant]
    simp only [map_mul,map_sub,map_pow,map_ofNat,hg α,hg β,norm_mul,norm_pow,
      hx,hy,hz,h₁,one_pow,one_mul]
  have hu:‖algebraMap ℚ ℚ_[p] α‖=1:=by rw [hg,hx]
  have hv:‖algebraMap ℚ ℚ_[p] β‖=1:=by rw [hg,hy]
  simp only [Series.cover,hp.out.dvd_mul,not_or]
  exact ⟨⟨⟨⟨h₂,clean_den hu.le⟩,clean_den hv.le⟩,clean_den hd.le⟩,clean_num hd⟩

theorem cannot_be_even (s:RadicalFrame α β) (ho:p≠2) (hd:p∣Geometry.bad α β)
    {m:ℚ_[p]} (hm:(α:ℚ_[p])*m=(β:ℚ_[p])) (h₀:‖m‖=1) (h₁:‖1-m‖=1) :
    Odd (α:ℚ_[p]).valuation:=by
  have ha:α≠0:=(s.pos.trans s.lt).ne'
  have hb:β≠0:=s.pos.ne'
  have hab:α≠β:=s.lt.ne'
  have hn:(α:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr ha
  apply Int.not_even_iff_odd.mp
  rintro ⟨n,hn'⟩
  let r:ℚ:=(p:ℚ)^(-n)
  have hr:r≠0:=zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hr':(r:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr hr
  have he:(r:ℚ_[p]).valuation= -n:=by
    unfold r
    push_cast
    rw [Padic.valuation_zpow,Padic.valuation_p,mul_one]
  have hx:‖((r^2*α:ℚ):ℚ_[p])‖=1:=by
    push_cast
    rw [norm_mul,norm_pow,Padic.norm_eq_zpow_neg_valuation hr',
      Padic.norm_eq_zpow_neg_valuation hn,hn',he,neg_neg,sq,
      ←zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ)≠0),
      ←zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ)≠0),add_neg_cancel,zpow_zero]
  have hxy:((r^2*β:ℚ):ℚ_[p])=((r^2*α:ℚ):ℚ_[p])*m:=by
    push_cast
    rw [mul_assoc,hm]
  have hy:‖((r^2*β:ℚ):ℚ_[p])‖=1:=by rw [hxy,norm_mul,hx,h₀,one_mul]
  have hz:‖((r^2*α:ℚ):ℚ_[p])-((r^2*β:ℚ):ℚ_[p])‖=1:=by
    rw [hxy,←mul_one_sub,norm_mul,hx,h₁,one_mul]
  have hh:r^2≠0:=pow_ne_zero 2 hr
  have hdiff:r^2*α≠r^2*β:=fun h=>hab (mul_left_cancel₀ hh h)
  have hbad:=((Series.supports ha hb hab).2 p ho).mpr hd
  rw [same_pair ha hb hab hr p,(Series.away (mul_ne_zero hh ha) (mul_ne_zero hh hb)
    hdiff (cover_fit ho hx hy hz)).2] at hbad
  exact Nat.cast_ne_zero.mpr hp.out.ne_zero (show (p:ℤ)=0 from hbad)

#print axioms cover_fit
#print axioms cannot_be_even
end DotsLift.CrossPrime.Triad.Clean
end
