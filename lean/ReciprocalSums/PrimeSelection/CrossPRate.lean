import ReciprocalSums.PrimeSelection.CrossPRelabel
import ReciprocalSums.PrimeSelection.CrossPSwing
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index Valued clock)
open ReciprocalSums.CrossDyad.Node (Core)
open ReciprocalSums.EllipticCurves.Center.Receiver Tube
open Artin (act)
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "K₂" => ℂ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {S:Finset ℕ} {r n e h:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k}
    {T U:Γ (cutField χ)→ℕ}
    {X Y:Row (α:cutField χ) (β:cutField χ)}
    {t u:G₂→*Multiplicative (Index h)}


open ReciprocalSums.DescentCohomology.Bank (collapse dual_shrink combine split_eq full_cost chain_cost)
variable {g:G₂} {Z:Points (α:K₂) (β:K₂)→+K₂} {c ℓ:ℕ}

lemma zero_rate {K:Type} [Field K] [CharZero K] {a b:K} {I:Set (Γ K)}
    {t:Γ K→ℕ} (x:Row a b) (hx:Pledge I t 0 e x) : x=0:=by
  funext g j
  exact (hx.ready.support g trivial).tail j (Nat.zero_le _)

theorem ordinary_rate [Fact ℓ.Prime] [Fact r.Prime] {W:ℕ}
    (sm:RadicalFrame α β) (pk:Packet α β) (h₀:CutData α β W ℓ χ)
    (he:Intertwines i ρ) (hc:Continuous ρ) (hf:F≠F')
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hm:Ceiling α β χ S r c)
    (hg:cyclo 2 g)
    (ht:T ∘ resGal F=clock t) (ht':IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hu:T ∘ resGal F'=clock u) (hu':IsLocallyConstant u) (hi':∀σ∈inertia,u σ=1)
    (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hh:e+n≤h)
    (hq:quiet (α:cutField χ) (β:cutField χ) (outside ρ r S) T e) (hd:ReciprocalSums.WeilPairing.Clock.Dual ⊤ U T n e)
    {I:Type} (X:I→Row (α:cutField χ) (β:cutField χ)) (hx:∀l,Settled pk ρ r S T F F' h n e (X l)) :
    ∃φ:I→Fin (2^(e*n)),∀j l,φ j=φ l→
      (2:ℕ)^(full_cost c n) • (X j-X l)∈Walls (α:cutField χ) (β:cutField χ) T n e:=by
  induction n generalizing X with
  | zero=>
    refine ⟨fun _=>0,fun j l _=>?_⟩
    rw [zero_rate (X j) (hx j).hold,zero_rate (X l) (hx l).hold,sub_zero,smul_zero]
    exact AddSubgroup.zero_mem _
  | succ n ih=>
    obtain ⟨φ,hφ⟩:=last_labels sm pk h₀ he hc hf hS hB hm
      (fun l σ=>X l σ n) (fun l=>(hx l).hold.top) (fun l=>(hx l).hold.ready.loc n)
      (fun l σ=>((hx l).hold.ready.support σ trivial).kill _)
      (fun l σ hσ=>by rw [(hx l).hold.clean σ hσ];rfl)
      (fun l=>Core.head (hx l).left) (fun l=>Core.head (hx l).right)
    obtain ⟨f,hf₀,hf₁⟩:=collapse φ
    let b:ℕ:=(2:ℕ)^(4+c^2)
    let W:=fun j=>b • (X j-X (f j))
    have hr (j:I): ∃Y:Row (α:cutField χ) (β:cutField χ),Y∈Walls (α:cutField χ) (β:cutField χ) T (n+1) e ∧
        Settled pk ρ r S T F F' h n e ((16:ℕ) • (W j-Y)):=by
      obtain ⟨P,hp,hP⟩:=hφ j (f j) (hf₀ j)
      exact Settled.reduce pk hg ht ht' hi hu hu' hi' hZ hh
        (((hx j).sub (hx (f j))).scale b) hq hd hp hP
    choose Y hY hy using hr
    obtain ⟨ξ,hξ⟩:=ih (by omega) (dual_shrink hd (Nat.le_succ _))
      (fun j=>(16:ℕ) • (W j-Y j)) hy
    refine ⟨combine φ ξ (by rw [Nat.mul_succ,add_comm]),fun j l hj=>?_⟩
    obtain ⟨h₁,h₂⟩:=split_eq φ ξ (by rw [Nat.mul_succ,add_comm]) hj
    have hz:=Walls_mono _ _ T (Nat.le_succ n) e (hξ j l h₂)
    rw [←smul_sub,sub_sub_sub_comm] at hz
    unfold W at hz
    rw [hf₁ _ _ h₁,←smul_sub,sub_sub_sub_cancel_right] at hz
    exact chain_cost _ _ _ hz ((Walls _ _ _ _ _).sub_mem (hY j) (hY l))

end ReciprocalSums.CrossPrime.Triad.Bank
end
