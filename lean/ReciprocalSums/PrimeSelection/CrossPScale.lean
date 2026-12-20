import ReciprocalSums.PrimeSelection.CrossPSharp
import ReciprocalSums.LevelStructures.CrossKSupport

/-! An odd good prime may be removed from the explicit affine cover
by a rational square change, even if the given equation is nonminimal. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p:ℕ} [hp:Fact p.Prime]

open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot (unit_of_bar)

private theorem c4_scale_formula {k:Type} [Field k] (x y:k) :
    (E x y).c₄=16*(x^2-x*y+y^2) := by
  simp only [E,c₄,b₂,b₄]
  ring

open Polynomial in
private theorem scale_sextic {R K:Type} [CommRing R] [Field K] [Algebra R K]
    [IsIntegrallyClosedIn R K] (a b c:R) (x:K)
    (hx:x^6=algebraMap R K a*x^4-algebraMap R K b*x^2+
      algebraMap R K c) :
    ∃r,algebraMap R K r=x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^6-(C a*X^4-C b*X^2+C c),?_,?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

private theorem scale_integral_split (ho:p≠2) (a b:ℤ_[p]) (x y:ℚ_[p])
    (ha:algebraMap ℤ_[p] ℚ_[p] a=16*(x^2-x*y+y^2))
    (hb:algebraMap ℤ_[p] ℚ_[p] b=16*x^2*y^2*(x-y)^2) :
    ∃r:ℤ_[p],algebraMap ℤ_[p] ℚ_[p] r=x := by
  have h₂ : IsUnit (2:ℤ_[p]) := by
    apply unit_of_bar
    rw [map_ofNat]
    change ((2:ℕ):ZMod p)≠0
    exact mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp
      (fun h=>ho ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  have h₄ : IsUnit (4:ℤ_[p]) := by
    rw [show (4:ℤ_[p])=2*2 by norm_num]
    exact h₂.mul h₂
  obtain ⟨r,hr⟩ := scale_sextic (2*a) (a^2) (256*b) (4*x) (by
    simp only [map_mul,map_ofNat,map_pow,ha,hb]
    ring)
  refine ⟨↑(h₄.unit⁻¹)*r,?_⟩
  have hmap : algebraMap ℤ_[p] ℚ_[p] 4=4 := by rw [map_ofNat]
  rw [map_mul,hr,←hmap,←mul_assoc,←map_mul]
  have he:↑(h₄.unit⁻¹)*(4:ℤ_[p])=1 := h₄.unit.inv_mul
  rw [he,map_one,one_mul]

variable {α β:ℚ}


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

theorem clean_scale (ha:α≠0) (hb:β≠0) (hab:α≠β) (ho:p≠2)
    (hg:(pairAt (E α β) p).2≠0) :
    ∃ r:ℚ, r≠0 ∧ ¬p∣cover (r^2*α) (r^2*β) := by
  let W:WeierstrassCurve ℚ_[p] := (E α β).baseChange ℚ_[p]
  have : (E α β).IsElliptic := elliptic ha hb hab
  have : W.IsElliptic := by
    change ((E α β).map (algebraMap ℚ ℚ_[p])).IsElliptic
    infer_instance
  have hw : W=(E α β).map (algebraMap ℚ ℚ_[p]) := rfl
  let M:=model ℤ_[p] W
  have hm:IsModel W M := isModel _ _
  have hg' : (M.map PadicInt.toZMod).Δ ≠ 0 := by
    intro hz
    rw [pair_zmod] at hg
    change (redPair (M.map PadicInt.toZMod)).2≠0 at hg
    rw [redPair,ite_eq_right (not_not.mpr hz)] at hg
    split at hg <;> exact hg rfl
  obtain ⟨v,hv⟩:=hm.iso
  let x := (↑(v.u⁻¹):ℚ_[p])^2*algebraMap ℚ ℚ_[p] α
  let y := (↑(v.u⁻¹):ℚ_[p])^2*algebraMap ℚ ℚ_[p] β
  have hc : algebraMap ℤ_[p] ℚ_[p] M.c₄=16*(x^2-x*y+y^2) := by
    rw [←map_c₄,←hv,variableChange_c₄,hw,map_c₄,c4_scale_formula]
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,x,y]
    ring
  have hd : algebraMap ℤ_[p] ℚ_[p] M.Δ=16*x^2*y^2*(x-y)^2 := by
    rw [←map_Δ,←hv,variableChange_Δ,hw,map_Δ,discriminant]
    simp only [map_mul,map_sub,map_pow,map_ofNat,x,y]
    ring
  obtain ⟨r,hr⟩:=scale_integral_split ho M.c₄ M.Δ x y hc hd
  obtain ⟨s,hs⟩:=scale_integral_split ho M.c₄ M.Δ y x (by rw [hc];ring) (by rw [hd];ring)
  let t : ℚ := (p:ℚ) ^ (↑(v.u⁻¹):ℚ_[p]).valuation
  have ht : t≠0 := zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hnorm : ‖algebraMap ℚ ℚ_[p] t‖=‖(↑(v.u⁻¹):ℚ_[p])‖ := by
    unfold t
    rw [map_zpow₀,map_natCast,Padic.norm_eq_zpow_neg_valuation
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
      Padic.valuation_zpow,Padic.valuation_p,mul_one,
      Padic.norm_eq_zpow_neg_valuation (Units.ne_zero _)]
  have hx : ‖algebraMap ℚ ℚ_[p] (t^2*α)‖≤1 := by
    rw [map_mul,map_pow,norm_mul,norm_pow,hnorm,←norm_pow,←norm_mul]
    change ‖x‖≤1
    rw [←hr]
    exact PadicInt.norm_le_one r
  have hy : ‖algebraMap ℚ ℚ_[p] (t^2*β)‖≤1 := by
    rw [map_mul,map_pow,norm_mul,norm_pow,hnorm,←norm_pow,←norm_mul]
    change ‖y‖≤1
    rw [←hs]
    exact PadicInt.norm_le_one s
  have hd' : ‖algebraMap ℚ ℚ_[p] (E (t^2*α) (t^2*β)).Δ‖=1 := by
    have hdz : (E (t^2*α) (t^2*β)).Δ=t^12*(E α β).Δ := by
      rw [discriminant,discriminant]
      ring
    have hu : IsUnit M.Δ := unit_of_bar (by rw [←map_Δ];exact hg')
    have hun : ‖algebraMap ℤ_[p] ℚ_[p] M.Δ‖=1 := PadicInt.isUnit_iff.mp hu
    rw [←map_Δ,←hv,variableChange_Δ,hw,map_Δ,norm_mul,norm_pow] at hun
    rw [hdz,map_mul,map_pow,norm_mul,norm_pow,hnorm]
    exact hun
  refine ⟨t,ht,?_⟩
  simp only [cover,hp.out.dvd_mul,not_or]
  exact ⟨⟨⟨⟨mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho,
    clean_den hx⟩,clean_den hy⟩,clean_den hd'.le⟩,clean_num hd'⟩

end ReciprocalSums.CrossPrime.Triad.Series
