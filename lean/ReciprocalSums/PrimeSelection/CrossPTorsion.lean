import ReciprocalSums.PrimeSelection.CrossPWidths
import ReciprocalSums.PrimeSelection.CrossPShort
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

open ReciprocalSums.DescentCohomology.Centre (core_frame frame_loss Key)
variable {J:Type} [Fintype J] [DecidableEq J]
    {p b c ℓ:ℕ} {α β:ℚ} {W:ℕ} {χ:Quad ℚ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {g:Γ k} {b₀:GI}
    {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k} {Z:Points (α:C₂) (β:C₂)→+C₂} {τ:GI}
    {v:ℕ→ReciprocalSums.DescentCohomology.LocalTwo.Unram.L}
    {A:Ultrafilter ℕ} {h q a d w:ℕ→ℕ}
    {ψ:∀j,(cutField χ).fixingSubgroup→*Digit (h j)}
    {t:ℕ→Γ (cutField χ)→ℕ}
    {l:∀j:ℕ,J→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:cutField χ) (β:cutField χ) (t j)
      (dial ((ψ j).comp ρ)) (outside ρ (q j) S) F' (a j) (d j) (w j))}
    {M:ℕ→Matrix J J Sheet} {B:Matrix J J Sheet}

variable [Fact ℓ.Prime] [∀j,Fact (q j).Prime]
    {ξ:∀j,cutGroup χ→*Digit (h j)}
    {V:∀j,Index (h j)→Geom α β}
    {C₀:∀j,Index (h j)→O} {f:Tape}

/-- Torsion in the same actual aggregate forces a *strict*
inequality, by finite counts before taking any quotient length. -/
theorem torsion_gap
    (sm:RadicalFrame α β) (pk:Packet α β) (h₀:CutData α β W ℓ χ) (hs':ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F') (hF:Aligned i F b₀)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hL:Matches L)
    (hh:Tendsto h A atTop) (ha:Tendsto a A atTop) (hw:Tendsto w A atTop)
    (hM:Tendsto M A (𝓝 B))
    (hr:∀ᶠ j in A,Detailed (K:=cutField χ) l M j)
    (hbound:∀ᶠ j in A,Ceiling α β χ S (q j) c)
    (hψ:∀ᶠ j in A,(∃s,Signed (q j) s (ψ j)) ∧ Odd (q j))
    (hv:∀ᶠ j in A,∀(x:(cutField χ).fixingSubgroup) (y:cutGroup χ),
      x.val=y.val→ψ j x=ξ j y)
    (hV:∀ᶠ j in A,∀u:cutGroup χ,∀z,act α β u.val (V j z)=V j (z+(ξ j u).toAdd))
    (hb:∀ᶠ j in A,Triad.Pulse.Billed (α:=α) (β:=β) g (v (h j)) (h j) (branchMap hs' b₀ (ξ j)) Z
      (branchAt α β b₀ ∘ V j) (fun z=>(C₀ j z:k)))
    (hc₀:Tendsto (fun j=>ReciprocalSums.DescentCohomology.Ink.stamp (C₀ j)) A (𝓝 f))
    (hf₀:order (up f)=↑b)
    {a₀ w₀:ℕ} (ho:Odd a₀) (ht:∀ᶠ j in A,a₀ • ((2:ℕ)^w₀ • ∑z,V j z)=0) :
    order (up (constantCoeff B.det)) < ↑(2*b):=by
  rw [det_size hM hr, ENat.natCast_lt_natCast]
  by_contra! hmul
  obtain ⟨D,hD,hpower⟩:=core_frame B
  obtain ⟨d₁,hsep⟩:=frame_loss hD
  obtain ⟨j₀,hj₀⟩:=reverse_digits hh hc₀ hf₀
  let n:=Fintype.card J
  let cost:=debits c d₁ n b j₀ w₀
  let r:=cost*(n+1+b+b)+1
  let e:=r+cost
  have hU:=bound_lanes ha hM hr hpower e r b
  suffices h:∀ᶠ _j in (A:Filter ℕ),False from h.exists.choose_spec
  filter_upwards [hr,hbound,hψ,hv,hV,hb,hj₀ e,hU,ht,
    ha.eventually (eventually_ge_atTop e),hw.eventually (eventually_ge_atTop (n+1+b)),
    hh.eventually (eventually_ge_atTop (e+1+(n+1+b+1)))]
    with j hrj hcj hψj hvj hVj hbj hdj hUj htj haj hwj hhj
  obtain ⟨⟨s,hσ⟩,hod⟩:=hψj
  apply budget_impossible (n:=n) cost hmul
  exact finite_bound sm pk h₀ hs' he hc hf hF hS hB hcj hg hx hZ hL hσ hod
    hvj hVj hbj hhj hdj ho htj hrj.1 haj hsep
    (hwj.trans (Nat.le_succ _)) hUj le_rfl

end ReciprocalSums.CrossPrime.Triad.Centre
end
