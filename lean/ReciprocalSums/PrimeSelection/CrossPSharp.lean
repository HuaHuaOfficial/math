import ReciprocalSums.PrimeSelection.CrossPCount
import ReciprocalSums.Modularity.SpotB

/-! Odd good reduction of the *minimal* model.  After extracting the
square scale, each root is integral by a monic sextic in c4 and Delta.
Their reduction therefore gives the desired split curve even when
the original rational equation has nonintegral coefficients. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
variable {p:ℕ} [hp:Fact p.Prime]

open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot (unit_of_bar)

private theorem c4_formula {k:Type} [Field k] (x y:k) :
    (E x y).c₄=16*(x^2-x*y+y^2) := by
  simp only [E,c₄,b₂,b₄]
  ring

open Polynomial in
private theorem sextic {R K:Type} [CommRing R] [Field K] [Algebra R K]
    [IsIntegrallyClosedIn R K] (a b c:R) (x:K)
    (hx:x^6=algebraMap R K a*x^4-algebraMap R K b*x^2+
      algebraMap R K c) :
    ∃r,algebraMap R K r=x := by
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  refine ⟨X^6-(C a*X^4-C b*X^2+C c),?_,?_⟩
  · apply monic_X_pow_sub
    compute_degree!
  · simp [hx]

private theorem integral_split (ho:p≠2) (a b:ℤ_[p]) (x y:ℚ_[p])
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
  obtain ⟨r,hr⟩ := sextic (2*a) (a^2) (256*b) (4*x) (by
    simp only [map_mul,map_ofNat,map_pow,ha,hb]
    ring)
  refine ⟨↑(h₄.unit⁻¹)*r,?_⟩
  have hmap : algebraMap ℤ_[p] ℚ_[p] 4=4 := by rw [map_ofNat]
  rw [map_mul,hr,←hmap,←mul_assoc,←map_mul]
  have he:↑(h₄.unit⁻¹)*(4:ℤ_[p])=1 := h₄.unit.inv_mul
  rw [he,map_one,one_mul]

variable {α β:ℚ}

theorem split_model (ha:α≠0) (hb:β≠0) (hab:α≠β) (ho:p≠2)
    (hg:(pairAt (E α β) p).2≠0) :
    ∃ x y:ZMod p, (E x y).Δ≠0 ∧ pairAt (E α β) p=redPair (E x y) := by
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
    rw [←map_c₄,←hv,variableChange_c₄,hw,map_c₄,c4_formula]
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,x,y]
    ring
  have hd : algebraMap ℤ_[p] ℚ_[p] M.Δ=16*x^2*y^2*(x-y)^2 := by
    rw [←map_Δ,←hv,variableChange_Δ,hw,map_Δ,discriminant]
    simp only [map_mul,map_sub,map_pow,map_ofNat,x,y]
    ring
  obtain ⟨r,hr⟩:=integral_split ho M.c₄ M.Δ x y hc hd
  obtain ⟨s,hs⟩:=integral_split ho M.c₄ M.Δ y x (by rw [hc];ring) (by rw [hd];ring)
  let N:WeierstrassCurve ℤ_[p] := ⟨0,-(r+s),0,r*s,0⟩
  let u:VariableChange ℚ_[p] := ⟨v.u,0,0,0⟩
  have hu:u • W=N.map (algebraMap ℤ_[p] ℚ_[p]) := by
    rw [hw]
    ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,E,N,WeierstrassCurve.map,
      u,map_zero,map_neg,map_mul,map_add,hr,hs,x,y] <;> ring
  have he:N.Δ=M.Δ := by
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [←map_Δ,←map_Δ,←hu,←hv,variableChange_Δ,variableChange_Δ] <;> rfl
  have hb' : PadicInt.toZMod N.Δ≠0 := by rw [he,←map_Δ];exact hg'
  have hn : IsModel W N := ⟨⟨u,hu⟩,economical_of_semistable _ (Or.inl (unit_of_bar hb'))⟩
  have hred : N.map PadicInt.toZMod=E (PadicInt.toZMod r) (PadicInt.toZMod s) := by
    ext <;> simp [E,N,WeierstrassCurve.map]
  refine ⟨PadicInt.toZMod r,PadicInt.toZMod s,?_,?_⟩
  · rw [←hred,map_Δ]
    exact hb'
  rw [pair_zmod,←hred]
  exact hm.redPair_eq hn PadicInt.toZMod

theorem trace_strict (ha:α≠0) (hb:β≠0) (hab:α≠β) (ho:p≠2)
    (hg:(pairAt (E α β) p).2≠0) : |pointTrace (E α β) p|+1<(p:ℤ) := by
  obtain ⟨x,y,hd,he⟩:=split_model ha hb hab ho hg
  rw [pointTrace,he,redPair,ite_eq_left hd,Nat.card_zmod]
  exact split_strict hd

end ReciprocalSums.CrossPrime.Triad.Series
