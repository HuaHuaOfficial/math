import ReciprocalSums.DescentCohomology.CTBanks
import ReciprocalSums.DescentConditions.CrossDFrame
import ReciprocalSums.DescentCohomology.CTDovetail

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace ReciprocalSums.CrossPrime.Triad.Pulse
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open PowerSeries.WithPiTopology Filter
open scoped PowerSeries.WithPiTopology Topology Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n N:ℕ} {δ:ℚ} {ι:Type} {V:Ultrafilter ι} {h:ι→ℕ}


variable {α:ℚ}

theorem disk_counter_ne (hdisk:Disk.Key α) (j:ℕ) (hd:δ≠0) : Disk.root α * counter j δ≠0 :=
  mul_ne_zero (fun h=>hdisk.cnz (by rw [h,map_zero])) (counter_ne j hd)

theorem disk_compare (hdisk:Disk.Key α)
    (h₂:(2:O)∈maximalIdeal O) (hd:δ≠0)
    {W E P Q:Sheet O} (hE:IsUnit E)
    (he:tame (specialize h₂ n) (C (C (Disk.root α * counter (n+1) δ))^2*W)=
      tame (specialize h₂ n) (C (C (δ.den:O))^2*(E*(P*Q)))) :
    Associated (sampleAt h₂ n W) (sampleAt h₂ n P * sampleAt h₂ n Q) := by
  let ψ:Sheet O→+*Fiber O n:=(Horizontal.bounded _).comp (tame (specialize h₂ n))
  have hψ:IsUnit (ψ 2) := by
    change IsUnit (Horizontal.bounded _ (tame (specialize h₂ n) 2))
    rw [map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  have heq:ψ (C (C (Disk.root α * counter (n+1) δ))^2*W)=
      ψ (C (C (δ.den:O))^2*(E*(P*Q))) := congrArg (Horizontal.bounded _) he
  simp only [map_mul ψ,map_pow ψ] at heq
  rw [←mul_assoc ((ψ (C (C (δ.den:O))))^2)] at heq
  have hz:(δ.den:O)≠0:=Nat.cast_ne_zero.mpr δ.den_ne_zero
  exact associate_of_unit ((den_unit ψ hψ (disk_counter_ne hdisk (n+1) hd)).pow 2)
    (((den_unit ψ hψ hz).pow 2).mul (hE.map ψ)) heq

theorem banks (hdisk:Disk.Key α) (hh:Tendsto h V atTop) (u:Oˣ)
    (h₂:(2:O)∈maximalIdeal O) (hd:δ≠0)
    {W:ι→Sheet O} {W₀:Sheet O} (hw:Tendsto W V (𝓝 W₀))
    {x:∀i,ReciprocalSums.DescentCohomology.Ink.I (n+1)×ReciprocalSums.DescentCohomology.Ink.I (h i)→O} {P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape}
    (hx:Tendsto (fun i=>tapes (beam u (x i))) V (𝓝 P))
    (he:∀ᶠ i in V, ∃E:Sheet O,constantCoeff (constantCoeff E)=1 ∧
      wrap (h i) ∣ tame (specialize h₂ n) (C (C (Disk.root α * counter (n+1) δ))^2*W i) -
        tame (specialize h₂ n) (C (C (δ.den:O))^2*
          (E*(press (beam u (x i))*press (beam u (reverseBoth (x i))))))) :
    Associated (sampleAt h₂ n W₀)
      (sampleAt h₂ n (stamp P) * sampleAt h₂ n (stamp (flippedRow P))) := by
  let H (i:ι) (E:Sheet O):=constantCoeff (constantCoeff E)=1 ∧
      wrap (h i) ∣ tame (specialize h₂ n) (C (C (Disk.root α * counter (n+1) δ))^2*W i) -
        tame (specialize h₂ n) (C (C (δ.den:O))^2*
          (E*(press (beam u (x i))*press (beam u (reverseBoth (x i))))))
  have get (i:ι) : ∃E, (∃D,H i D)→H i E := by
    by_cases h:∃D,H i D
    · exact ⟨h.choose,fun _=>h.choose_spec⟩
    exact ⟨0,fun h'=>False.elim (h h')⟩
  choose E hE using get
  obtain ⟨D,hD⟩:=sheet_limit V E
  have hu:IsUnit D:=phase_unit_limit hD (he.mono fun i hi=>(hE i hi).1)
  apply disk_compare (W:=W₀) (P:=stamp P) (Q:=stamp (flippedRow P)) hdisk h₂ hd hu
  apply specialize_limit h₂ hh
    ((tendsto_const_nhds (x:=(C (C (Disk.root α * counter (n+1) δ)):Sheet O)^2)).mul hw)
    ((tendsto_const_nhds (x:=(C (C (δ.den:O)):Sheet O)^2)).mul
      (hD.mul ((stamp_cont hx).mul (stamp_cont (reverse_cont hh (x:=fun i=>beam u (x i)) hx)))))
  filter_upwards [he] with i hi
  have e := (hE i hi).2
  rw [beam_reverse] at e
  exact e


end ReciprocalSums.CrossPrime.Triad.Pulse
end
