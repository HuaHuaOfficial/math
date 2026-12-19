import ReciprocalSums.PrimeSelection.CrossPLabels
import ReciprocalSums.PrimeSelection.CrossPTally
import ReciprocalSums.DescentConditions.CrossDProng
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

variable {J B:Type} [Fintype J] [Fintype B]
    {p a b c n e r j j' d₀ w f h q ℓ:ℕ} {α β:ℚ} {W:ℕ}
    {χ:Quad ℚ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {L:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k} {Z:Points (α:C₂) (β:C₂)→+C₂} {τ:GI}
    {t:Γ (cutField χ)→ℕ}
    {l:B→ReciprocalSums.DescentCohomology.Dual.Char (Cell (α:cutField χ) (β:cutField χ) t (dial (ψ.comp ρ)) (outside ρ q S) F' a d₀ w)}
    {D:(J→O)→ₗ[O](B→O)}
    [Fact q.Prime] [Fact ℓ.Prime]

theorem two_widths
    (sm:RadicalFrame α β) (pk:Packet α β) (h₀:CutData α β W ℓ χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F')
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hbound:Ceiling α β χ S q c)
    (hg:cyclo 2 g) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hL:Matches L)
    (hψ:Signed q s ψ) (hr:Odd q)
    (hh:e+(n+1+b+1)≤h)
    {X Y:Row (α:cutField χ) (β:cutField χ)}
    (hX:Settled pk ρ q S (dial (inverse_address ρ ψ)) F F' h (n+1+b) e X)
    (hv:Valued (β/α) L (dial (inverse_address ρ ψ) ∘ resGal F) n b e j (locate pk F X))
    (hY:Settled pk ρ q S (dial (inverse_address ρ ψ)) F F' h (n+1+b+1) e Y)
    (hv':Valued (β/α) L (dial (inverse_address ρ ψ) ∘ resGal F) (n+1) b e j' (locate pk F Y))
    (ht:∃P:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • P=0 ∧ ∀σ,Y σ (n+1+b)=act _ _ σ P-P)
    (hp:Complete (K:=cutField χ) l) (ha:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    (hN:n+1+b≤w+1)
    (hU:∀u:J→Index r,leg e l D u∈lane (α:cutField χ) (β:cutField χ) (n+1+b))
    (h₁:r+f+(2*(n+1+b)+(full_cost c (n+1+b)+meter_cost n b c j)+1)≤e)
    (h₂:r+(2*(n+1+b+1)+full_cost c (n+1+b))+(j'+4)+1≤e) :
    r*(Fintype.card J+(n+2))≤e*(n+1+b+b):=by
  have hd:0<ℓ:=(Fact.out:ℓ.Prime).pos
  have hw:e+(n+1+b)≤h:=by omega
  obtain ⟨A,hA,hvA⟩:=second_table sm pk hd h₀.cuts he hc hf hψ hr hB hg hZ hh hY hv' ht
  have hlabel:=first_labels sm pk hd h₀.cuts he hc hf hψ hr hS hg hZ hL hbound hw hX hv
    (leg e l D) (fun u=>leg_pledge hp hN (hU u)) (by
      intro u
      rw [leg_zero]
      exact AddSubgroup.zero_mem _)
  refine tally (c:=full_cost c (n+1+b)) (d:=meter_cost n b c j) pk hp ha hD hL hvA
    rfl h₁ h₂ hw hA hlabel ?_
  obtain ⟨a,ha⟩:=align i F
  obtain ⟨a',ha'⟩:=align i F'
  intro W hW
  exact ordinary_rate (t:=local_axis ρ ψ F) (u:=local_axis ρ ψ F')
    sm pk h₀ he hc hf hS hB hbound hg
    rfl (axis_near hc hψ F).1 (axis_tame he ha hψ hr)
    rfl (axis_near hc hψ F').1 (axis_tame he ha' hψ hr)
    hZ hw (quiet_signed sm he hB hψ e) (opposite_dual hc hψ hw) W hW

def debits (c f n b j w₀:ℕ) : ℕ :=
  let N:=n+1+b
  let j₀:=j+(4*N+w₀)
  let j₁:=j+(4*(n+1+1+b)+w₀)
  f+(2*N+(full_cost c N+meter_cost n b c j₀)+1)+
    (2*(N+1)+full_cost c N)+(j₁+4)+1+j

variable {a₀ w₀:ℕ} {b₀:GI} {ξ:cutGroup χ→*Digit h} {V:Index h→Geom α β}
    {v:ℕ→ReciprocalSums.DescentCohomology.LocalTwo.Unram.L} {C₀:Index h→O}

theorem finite_bound
    (sm:RadicalFrame α β) (pk:Packet α β) (h₀:CutData α β W ℓ χ) (hs':ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F') (hF:Aligned i F b₀)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hbound:Ceiling α β χ S q c)
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hL:Matches L)
    (hψ:Signed q s ψ) (hr:Odd q)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act α β u.val (V j)=V (j+(ξ u).toAdd))
    (hb:Triad.Pulse.Billed (α:=α) (β:=β) g (v h) h (branchMap hs' b₀ ξ) Z (branchAt α β b₀ ∘ V) (fun i=>(C₀ i:k)))
    (hh:e+1+(n+1+b+1)≤h) (hd:Digits e b j (fun i=>C₀ (-i)))
    (ho:Odd a₀) (ht:a₀ • ((2:ℕ)^w₀ • ∑j,V j)=0)
    (hp:Complete (K:=cutField χ) l) (ha:e≤a)
    (hD:∀x,Fresh x→∃i,PadicInt.toZModPow f (D x i)≠0)
    (hN:n+1+b≤w+1)
    (hU:∀u:J→Index r,leg e l D u∈lane (α:cutField χ) (β:cutField χ) (n+1+b))
    (hpay:r+debits c f n b j w₀≤e) :
    r*(Fintype.card J+(n+2))≤e*(n+1+b+b):=by
  simp only [debits] at hpay
  have hj:j≤e+1:=by omega
  obtain ⟨X,hX,hvX,-⟩:=opposite_point (n:=n) sm pk he hc hF hs' hψ hr hB hv hV hg hx
    hZ hL hb (by omega) hj hd ho ht F'
  obtain ⟨Y,hY,hvY,hYt⟩:=opposite_point (n:=n+1) sm pk he hc hF hs' hψ hr hB hv hV hg hx
    hZ hL hb (by omega) hj hd ho ht F'
  rw [show n+1+1+b=n+1+b+1 by omega] at hY
  exact two_widths sm pk h₀ he hc hf hS hB hbound hg hZ hL hψ hr
    (by omega) hX hvX hY hvY hYt hp ha hD hN hU (by omega) (by omega)

lemma budget_impossible (c₀:ℕ) (hn:2*b≤Fintype.card J)
    (h:(c₀*(n+1+b+b)+1)*(Fintype.card J+(n+2))≤
      ((c₀*(n+1+b+b)+1)+c₀)*(n+1+b+b)) : False:=by
  let r₀:=c₀*(n+1+b+b)+1
  have ht:r₀*(n+1+b+b+1)≤r₀*(Fintype.card J+(n+2)):=
    Nat.mul_le_mul_left _ (by omega)
  have hp:r₀*(n+1+b+b+1)≤(r₀+c₀)*(n+1+b+b):=ht.trans h
  rw [Nat.mul_add r₀ _ 1,Nat.mul_one,Nat.add_mul r₀ c₀ (n+1+b+b)] at hp
  dsimp [r₀] at hp
  omega

end ReciprocalSums.CrossPrime.Triad.Centre
end
