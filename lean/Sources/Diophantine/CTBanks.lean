import DotsCTDovetail

/-!
# Passing to the bounded arithmetic fibre

At any *fixed* ramified height both reflected signs are retained.  The
phase correction is an integral unit by its exact augmentation.  We work
inside the ring localized only at 2, not the unrestricted formal series
ring over a field.  No nonvanishing hypothesis is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve DotsCurve.Center.Receiver.CM AxisPair
open DotsCurve.Horizontal DotsCT.Ink PowerSeries Finset IsLocalRing
open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n N:ℕ} {δ:ℚ} {ι:Type} {V:Ultrafilter ι} {h:ι→ℕ}

def tapes {b:ℕ} (x:I N×I b→O) (i:I N) : Tape :=
  stamp fun j:I b=>x (i,j)

def flippedRow (P:I N→Tape) (i:I N) : Tape := Ink.turn (P (-i))

theorem across (x:∀i,I N×I (h i)→O) (V:Ultrafilter ι) :
    ∃P:I N→Tape,Tendsto (fun i=>tapes (x i)) V (𝓝 P) := by
  choose P hp using fun j:I N=>tape_limit V (fun i=>tapes (x i) j)
  exact ⟨P,tendsto_pi_nhds.mpr hp⟩

theorem stamp_cont {x:ι→I N→Tape} {P:I N→Tape}
    (hx:Tendsto x V (𝓝 P)) :
    Tendsto (fun i=>stamp (x i)) V (𝓝 (stamp P)) := by
  apply tendsto_finsetSum
  intro j _
  exact (((continuous_C (R:=Tape)).tendsto (P j)).comp
    (tendsto_pi_nhds.mp hx j)).mul tendsto_const_nhds

theorem reverse_cont (hh:Tendsto h V atTop) {x:∀i,I N×I (h i)→O} {P:I N→Tape}
    (hx:Tendsto (fun i=>tapes (x i)) V (𝓝 P)) :
    Tendsto (fun i=>tapes (reverseBoth (x i))) V (𝓝 (flippedRow P)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact turn_limit hh (a:=fun i t=>x i (-j,t)) (tendsto_pi_nhds.mp hx (-j))

theorem beam_reverse (u:Oˣ) {b:ℕ} (x:I N×I b→O) :
    beam u (reverseBoth x)=reverseBoth (beam u x) := by
  funext i
  change x (-(Dyadic.red N u.val*i.1,i.2))=x (Dyadic.red N u.val*(-i.1),-i.2)
  rw [mul_neg]
  rfl

theorem phase_unit_limit {A:ι→Sheet O} {E:Sheet O}
    (ht:Tendsto A V (𝓝 E)) (he:∀ᶠ i in V, constantCoeff (constantCoeff (A i))=1) :
    IsUnit E := by
  have hx:=((continuous_constantCoeff O).comp (continuous_constantCoeff Tape)).tendsto E |>.comp ht
  have hu:constantCoeff (constantCoeff E)=1 :=
    tendsto_nhds_unique hx (tendsto_const_nhds.congr' (he.mono fun _ hi=>hi.symm))
  exact isUnit_iff_constantCoeff.mpr (isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one))

theorem den_unit {R:Type} [CommRing R] (ψ:Sheet O→+*R) (h₂:IsUnit (ψ 2))
    {d:O} (hd:d≠0) : IsUnit (ψ (C (C d))) := by
  obtain ⟨k,u,hu⟩:=IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd two_adic_irreducible
  rw [hu,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_ofNat,map_ofNat]
  exact (((u.isUnit.map C).map C).map ψ).mul (h₂.pow k)

theorem counter_ne (j:ℕ) (hd:δ≠0) : counter j δ≠0 := by
  intro hu
  have he:=counter_clear j δ
  rw [hu,map_zero,map_natCast] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr δ.den_ne_zero) (fee_ne hd j)) he.symm

theorem associate_of_unit {R:Type} [CommRing R] {p q f g:R}
    (hp:IsUnit p) (hq:IsUnit q) (he:p*f=q*g) : Associated f g := by
  obtain ⟨a,rfl⟩:=hp
  obtain ⟨b,rfl⟩:=hq
  refine ⟨a*b⁻¹,?_⟩
  rw [Units.val_mul,←mul_assoc,mul_comm f,he,mul_comm (b:R),mul_assoc,
    Units.mul_inv,mul_one]

theorem compare_bounded
    (h₂:(2:O)∈maximalIdeal O) (hd:δ≠0)
    {W E P Q:Sheet O} (hE:IsUnit E)
    (he:tame (specialize h₂ n) (C (C (counter (n+1) δ))^2*W)=
      tame (specialize h₂ n) (C (C (δ.den:O))^2*(E*(P*Q)))) :
    Associated (sampleAt h₂ n W) (sampleAt h₂ n P * sampleAt h₂ n Q) := by
  let ψ:Sheet O→+*Fiber O n:=(Horizontal.bounded _).comp (tame (specialize h₂ n))
  have hψ:IsUnit (ψ 2) := by
    change IsUnit (Horizontal.bounded _ (tame (specialize h₂ n) 2))
    rw [map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  have heq:ψ (C (C (counter (n+1) δ))^2*W)=
      ψ (C (C (δ.den:O))^2*(E*(P*Q))) := congrArg (Horizontal.bounded _) he
  simp only [map_mul,map_pow] at heq
  rw [←mul_assoc ((ψ (C (C (δ.den:O))))^2)] at heq
  have hz:(δ.den:O)≠0:=Nat.cast_ne_zero.mpr δ.den_ne_zero
  exact associate_of_unit ((den_unit ψ hψ (counter_ne (n+1) hd)).pow 2)
    (((den_unit ψ hψ hz).pow 2).mul (hE.map ψ)) heq

theorem banks (hh:Tendsto h V atTop) (u:Oˣ)
    (h₂:(2:O)∈maximalIdeal O) (hd:δ≠0)
    {W:ι→Sheet O} {W₀:Sheet O} (hw:Tendsto W V (𝓝 W₀))
    {x:∀i,I (n+1)×I (h i)→O} {P:I (n+1)→Tape}
    (hx:Tendsto (fun i=>tapes (beam u (x i))) V (𝓝 P))
    (he:∀ᶠ i in V, ∃E:Sheet O,constantCoeff (constantCoeff E)=1 ∧
      wrap (h i) ∣ tame (specialize h₂ n) (C (C (counter (n+1) δ))^2*W i) -
        tame (specialize h₂ n) (C (C (δ.den:O))^2*
          (E*(press (beam u (x i))*press (beam u (reverseBoth (x i))))))) :
    Associated (sampleAt h₂ n W₀)
      (sampleAt h₂ n (stamp P) * sampleAt h₂ n (stamp (flippedRow P))) := by
  let H (i:ι) (E:Sheet O):=constantCoeff (constantCoeff E)=1 ∧
      wrap (h i) ∣ tame (specialize h₂ n) (C (C (counter (n+1) δ))^2*W i) -
        tame (specialize h₂ n) (C (C (δ.den:O))^2*
          (E*(press (beam u (x i))*press (beam u (reverseBoth (x i))))))
  have get (i:ι) : ∃E, (∃D,H i D)→H i E := by
    by_cases h:∃D,H i D
    · exact ⟨h.choose,fun _=>h.choose_spec⟩
    exact ⟨0,fun h'=>False.elim (h h')⟩
  choose E hE using get
  obtain ⟨D,hD⟩:=sheet_limit V E
  have hu:IsUnit D:=phase_unit_limit hD (he.mono fun i hi=>(hE i hi).1)
  apply compare_bounded h₂ hd hu
  apply specialize_limit h₂ hh
    ((tendsto_const_nhds (x:=(C (C (counter (n+1) δ)):Sheet O)^2)).mul hw)
    ((tendsto_const_nhds (x:=(C (C (δ.den:O)):Sheet O)^2)).mul
      (hD.mul ((stamp_cont hx).mul (stamp_cont (reverse_cont hh (x:=fun i=>beam u (x i)) hx)))))
  filter_upwards [he] with i hi
  have e := (hE i hi).2
  rw [beam_reverse] at e
  exact e

#print axioms across
#print axioms stamp_cont
#print axioms reverse_cont
#print axioms phase_unit_limit
#print axioms den_unit
#print axioms compare_bounded
#print axioms banks
end DotsCT.LocalTwo.Unram.Generator
end
