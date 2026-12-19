import ReciprocalSums.PrimeSelection.CrossPTorsion
import ReciprocalSums.PrimeSelection.CrossPReaders
import ReciprocalSums.ModularForms.CrossHArmada
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube
open ReciprocalSums.Selmer (Γ Ω ι Quad resGal Cuts)
open ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned align)
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank (Fresh full_cost)
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index dial inverse_address local_axis axis_at Valued clock axis_tame axis_near
  inverse_near opposite_dual opposite_at direct_dual meter_cost base_scale Digits reverse_digits)
open ReciprocalSums.CrossDyad (Matches)
open Artin Bank Bank.FiniteRow Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]

open Matrix ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Ink PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

open Stage ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.TateModule (Axes)

theorem depth_grows {p:ℕ→ℕ} {V:Ultrafilter ℕ}
    (ha:Tendsto (fun i=>cutSize (p i)) V atTop) :
    Tendsto (fun i=>16*cutSize (p i)) V atTop:=by
  refine tendsto_atTop.2 fun n=>?_
  filter_upwards [ha.eventually (eventually_ge_atTop n)] with i hi
  exact hi.trans (Nat.le_mul_of_pos_left _ (by decide))

variable {p b c ℓ d:ℕ} {α β:ℚ} {W:ℕ} {χ:Quad ℚ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {g:Γ k} {b₀:GI}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {τ:GI}
    {v:ℕ→ReciprocalSums.DescentCohomology.LocalTwo.Unram.L}
    {A:Ultrafilter ℕ} {q:ℕ→ℕ}
    {ψ:∀j,(cutField χ).fixingSubgroup→*Digit (height (q j))}
    {E:∀j,((cutField χ).fixingSubgroup→*Digit (height (q j)))→Prop}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {l:∀j:ℕ,Readers α β ρ S θ (q j) (ψ j) F' d}
    {M:ℕ→Mat d} {B:Mat d}
    [Fact ℓ.Prime] [∀j,Fact (q j).Prime]
    {ξ:∀j,cutGroup χ→*Digit (height (q j))}
    {V:∀j,Index (height (q j))→Geom α β}
    {C₀:∀j,Index (height (q j))→O} {f:Tape}
    {Q:Geom α β} {γ:ℕ→cutGroup χ} {τ₀:GI}

theorem native_nontorsion
    (sm:RadicalFrame α β) (V₁:Axes (Geom α β)) (pk:Packet α β) (h₀:CutData α β W ℓ χ) (hs':ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F') (hF:Aligned i F b₀)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z)
    (hh:Tendsto (fun j=>height (q j)) A atTop)
    (ha:Tendsto (fun j=>cutSize (q j)) A atTop)
    (hp:Tendsto q A atTop) (h₁:∀n,∀ᶠ j in A,q j≡1 [MOD (2^n)])
    (hfr:∀ᶠ j in A,AbsoluteFrob (q j) (γ j).val)
    (hJ:Tendsto (fun j=>action V₁ (γ j).val) A (𝓝 (action V₁ τ₀)))
    (hdet:(action V₁ τ₀).det=1) (htrace:(action V₁ τ₀).trace≠2)
    (hM:Tendsto M A (𝓝 B))
    (hr:∀ᶠ j in A,Detailed (K:=cutField χ) l M j)
    (hV:∀ᶠ j in A,Pulse.Returns α β hs' b₀ g v Z (q j) (E j) (ξ j) (C₀ j) Q (ψ j) (V j))
    (hc₀:Tendsto (fun j=>ReciprocalSums.DescentCohomology.Ink.stamp (C₀ j)) A (𝓝 f))
    (hD:(2:ℕ) • order (up f) ≤ order (up (constantCoeff B.det)))
    (ht:IsOfFinAddOrder Q) : False:=by
    obtain ⟨a₀,w₀,ho,ht'⟩:=Pulse.Returns.killed hV ht
    obtain ⟨L,hL,_⟩:=pk.sample_qlog
    obtain ⟨c,hb⟩:=joint_ceiling sm V₁ S hp h₁ h₀.cuts hfr hJ hdet htrace
    have he':order (up f)≠⊤:=by
      intro he'
      rw [det_size hM hr,two_smul,he',top_add] at hD
      exact ENat.natCast_ne_top _ (top_unique hD)
    let b:ℕ:=(order (up f)).toNat
    have hf':order (up f)=↑b:=(ENat.natCast_toNat he').symm
    have hψ:∀ᶠ j in A,(∃s,Signed (q j) s (ψ j)) ∧ Odd (q j):=by
      filter_upwards [hV,hp.eventually (eventually_gt_atTop 2)] with j hj hj'
      exact ⟨hj.1,(Fact.out:(q j).Prime).odd_of_ne_two hj'.ne'⟩
    have hlt:=torsion_gap (l:=l) (V:=V) (ξ:=ξ) (C₀:=C₀) sm pk h₀ hs' he hc hf hF
      hS hB hg hx hZ hL hh ha (depth_grows ha) hM hr hb hψ
      (hV.mono fun _ h=>h.2.2.1) (hV.mono fun _ h=>h.2.2.2.1)
      (hV.mono fun _ h=>h.2.2.2.2.1) hc₀ hf' ho ht'
    rw [two_smul,hf',←Nat.cast_add,←two_mul] at hD
    exact (not_le_of_gt hlt) hD

end ReciprocalSums.CrossPrime.Triad.Centre
end
