import ReciprocalSums.DescentConditions.CrossDBell
import ReciprocalSums.DescentConditions.CrossDCarrier
import ReciprocalSums.DescentConditions.CrossDOverhead
import ReciprocalSums.DescentConditions.CrossDBalance
import ReciprocalSums.DescentConditions.CrossDJoint
import ReciprocalSums.DescentCohomology.CTProng

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "R" => PadicInt.toZModPow (p:=2)
local notation "G" => Γ ℚ_[2]
variable {m ε:ℚ} {J h n e b j:ℕ} {g:G} {Z:Points (m:C)→+C}
variable {t:G→*Multiplicative (Index h)} {v:ℕ→L} {c:Index h→O}
variable {l:Points (m:k)→+k}

theorem flipped_price
    {t u:Γ k→*Multiplicative (Index h)} {Y f:Index h→Geom (m:k)}
    (sm:Depth (m:C) J) (hg:cyclo 2 g) (hx:Compatible g v) (hZ:NormalLog (m:=m) Z) (hl:Matches l)
    (ht:IsLocallyConstant u) (hi:∀σ∈inertia,t σ=1) (hu:∀σ,u σ=(t σ)⁻¹)
    (hy:Shift t Y)
    (hb:SplitBill (m:=m) g (v h) h t Z Y (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hf:(2:ℕ)^e • f=markP g ∘ (fun i=>Y (-i)))
    (hc:Digits e b j (fun i=>c (-i))) :
    paint (m:k) (clock u) h (n+1+b) f ∈ Core m (clock u) h (n+1+b) e ∧
      Valued m l (clock u) n b e j (paint (m:k) (clock u) h (n+1+b) f) := by
  have hp := counter_paid (m:=m) (d:=f) (V:=Y) hg hi hu hy hf
  have hu' : ∀σ∈inertia,u σ=1 := fun σ hσ => by rw [hu,hi σ hσ,inv_one]
  have hp' := counter_bill (m:=m) (V:=Y) (c:=fun i=>(c i:k)) hu hb
  have henc : Encodes (m:=m) g (v h) h u Z ((2:ℕ)^e • f) (fun i=>(c (-i):k)) := by
    rw [hf]
    exact hp'
  exact ⟨⟨f,hp,rfl⟩,priced_point (d:=f) (c:=fun i=>c (-i)) sm hg hx ht hu'
    hZ hl hh hj hp henc hc⟩

end ReciprocalSums.CrossDyad.Node

namespace ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver Tube CM.AxisPair
open ReciprocalSums.Selmer (Γ Ω ι Quad resGal)
open ReciprocalSums.CrossPrime.Triad.Artin (act)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Index dial inverse_address local_axis axis_at)
open ReciprocalSums.CrossDyad ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.Bank.FiniteRow (Digits Valued clock axis_tame axis_near inverse_near)
open ReciprocalSums.DescentCohomology.Ink
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
local notation "C" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {h r e n b j w a:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F F':cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {ξ:cutGroup χ→*Digit h} {V:Index h→Geom α β}
    {l:ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):k)→+k} {Z:Points (α:C) (β:C)→+C} {v:ℕ→L}
    {c:Index h→O} {d:Index h→Geom (α:cutField χ) (β:cutField χ)}

theorem paid_left (pk:Packet α β) (he:Intertwines i ρ) (hρ:Continuous ρ)
    (ha:Aligned i F b₀) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (hs:Signed r s ψ) (hr:Odd r)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act α β u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hl:Matches l)
    (hb:Triad.Pulse.Billed (α:=α) (β:=β) g (v h) h (branchMap hχ b₀ ξ) Z (branchAt α β b₀ ∘ V) (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1)
    (hd:(2:ℕ)^e • d=tuned i (-(local_axis ρ ψ F g).toAdd) V)
    (hc:Digits e b j (fun i=>c (-i))) :
    let U:=dial (inverse_address ρ ψ)
    let D:=paint (α:cutField χ) (β:cutField χ) U h (n+1+b) d
    locate pk F D ∈ Core (β/α) (U ∘ resGal F) h (n+1+b) e ∧
      Valued (β/α) l (U ∘ resGal F) n b e j (locate pk F D):=by
  intro U D
  let t:=local_axis ρ ψ F
  let u:=t⁻¹
  let Y:=Disk.back β pk.disk b₀ ∘ V
  let f:=place pk F ∘ d
  have ht:t=branchMap hχ b₀ ξ:=axis_at he ha hχ hv
  have hu:∀σ,u σ=(t σ)⁻¹:=fun _=>rfl
  have hi:∀σ∈inertia,t σ=1:=fun σ hσ=>axis_tame he ha hs hr σ hσ
  have hv':Shift t Y:=by
    intro σ i
    rw [ht]
    simp only [Y,Function.comp_apply]
    rw [Disk.back_act]
    exact congrArg (Disk.back β pk.disk b₀) (hV ⟨_,cut_send hχ b₀ σ⟩ i)
  have hf:(2:ℕ)^e • f=markP (m:=β/α) g ∘ (fun i=>Y (-i)):=by
    have h':(2:ℕ)^e • f=place pk F ∘ ((2:ℕ)^e • d):=by
      funext i
      exact (map_nsmul (place pk F) ((2:ℕ)^e) (d i)).symm
    rw [h',hd]
    exact tuned_at pk he ha hχ hv hV g
  obtain ⟨d₀,L,hL,heq⟩:=hZ
  have hbill : SplitBill (m:=β/α) g (v h) h t L Y (fun i=>(c i:k)) := by
    rw [ht]
    exact hb pk.disk L hL heq
  have hd' : locate pk F D = ReciprocalSums.DescentCohomology.Bank.FiniteRow.paint ((β/α:ℚ):k) (U ∘ resGal F) h (n+1+b) f :=
    tone_at pk F U _ d
  have ht' : U ∘ resGal F = clock u := rfl
  rw [hd',ht']
  exact flipped_price (Y:=Y) (f:=f) (c:=c) pk.node_depth hg hx hL hl
    (axis_near hρ hs F).2 hi hu hv' hbill hh hj hf hc

theorem paid_right (pk:Packet α β) (he:Intertwines i ρ) (ha:Aligned i F' b₀)
    (hs:Signed r s ψ) (hr:Odd r)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act α β u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hh:e+n≤h) {a:Index h}
    (hd:(2:ℕ)^e • d=tuned i a V) :
    let U:=dial (inverse_address ρ ψ)
    locate pk F' ((2:ℕ)^(4*n) • paint (α:cutField χ) (β:cutField χ) U h n d) ∈
      Core (β/α) (U ∘ resGal F') h n e:=by
  intro U
  rw [map_nsmul,tone_at pk]
  refine ReciprocalSums.CrossDyad.Node.overhead (t:=(local_axis ρ ψ F')⁻¹) hg ?_ hh (lifted_at pk he hv hV hd F')
  intro σ hσ
  change (local_axis ρ ψ F' σ)⁻¹=1
  rw [axis_tame he ha hs hr σ hσ,inv_one]

theorem opposite_point (sm:RadicalFrame α β) (pk:Packet α β) (he:Intertwines i ρ) (hρ:Continuous ρ)
    (ha:Aligned i F b₀) (hχ:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ)
    (hs:Signed r s ψ) (hr:Odd r) (hB:divisors (Geometry.bad α β)⊆S)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀u:cutGroup χ,∀j,act α β u.val (V j)=V (j+(ξ u).toAdd))
    (hg:cyclo 2 g) (hx:Compatible g v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (hl:Matches l)
    (hb:Triad.Pulse.Billed (α:=α) (β:=β) g (v h) h (branchMap hχ b₀ ξ) Z (branchAt α β b₀ ∘ V) (fun i=>(c i:k)))
    (hh:e+1+(n+1+b)≤h) (hj:j≤e+1) (hc:Digits e b j (fun i=>c (-i)))
    (ho:Odd a) (ht:a • ((2:ℕ)^w • ∑j,V j)=0) (F':cutField χ→+*k) :
    let U:=dial (inverse_address ρ ψ)
    ∃D:Row (α:cutField χ) (β:cutField χ),
      Settled pk ρ r S U F F' h (n+1+b) e D ∧
      Valued (β/α) l (U ∘ resGal F) n b e (j+(4*(n+1+b)+w)) (locate pk F D) ∧
      ∃Q:Geom (α:cutField χ) (β:cutField χ),(2:ℕ)^e • Q=0 ∧
        ∀σ,D σ (n+b)=act _ _ σ Q-Q:=by
  intro U
  let a₀:=-(local_axis ρ ψ F g).toAdd
  obtain ⟨d,hd⟩:=lifted sm e (tuned i a₀ V)
  let D:=paint (α:cutField χ) (β:cutField χ) U h (n+1+b) d
  have hv':∀σ j,act (α:cutField χ) (β:cutField χ) σ (((2:ℕ)^e • d) j)=
      ((2:ℕ)^e • d) (j+(inverse_address ρ ψ σ).toAdd):=by
    rw [hd]
    exact tuned_shift he hv hV a₀
  have hN:e+(n+1+b)≤h:=by omega
  have hp:Pledge (outside ρ r S) U (n+1+b) e D:=
    ⟨tone hN (inverse_near hρ hs) hv', outside_tone sm he hB hs d hv' _⟩
  obtain ⟨h₁,h₂⟩:=paid_left pk he hρ ha hχ hs hr hv hV hg hx hZ hl hb hh hj hd hc
  obtain ⟨b₁,ha'⟩:=align i F'
  have hb':=paid_right pk he ha' hs hr hv hV hg hN hd
  let N:=n+1+b
  have hD:Settled pk ρ r S U F F' h N e ((2:ℕ)^(4*N) • D):=
    ⟨hp.scale _,by rw [map_nsmul];exact AddSubgroup.nsmul_mem _ h₁ _,hb'⟩
  refine ⟨(2:ℕ)^(4*N+w) • D,?_,?_,?_⟩
  · rw [Nat.add_comm (4*N) w,pow_add,mul_smul]
    exact hD.scale _
  · rw [map_nsmul]
    exact h₂.scale _
  have hsum:(2:ℕ)^e • (∑j,d j)=∑j,tuned i a₀ V j:=by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _=>congrFun hd j)
  have hk:a • ((2:ℕ)^(4*N+w) • ((2:ℕ)^e • ∑j,d j))=0:=by
    rw [hsum,pow_add,mul_smul,smul_comm a ((2:ℕ)^(4*N)),tuned_killed i a₀ ht,smul_zero]
  have hq:∀σ,act (α:cutField χ) (β:cutField χ) σ ((2:ℕ)^e • ∑j,d j)=((2:ℕ)^e • ∑j,d j):=by
    rw [hsum]
    exact tuned_total he hv hV a₀
  have heq:D=paint (α:cutField χ) (β:cutField χ) U h (n+b+1) d:=by
    unfold D
    rw [show n+1+b=n+b+1 by omega]
  rw [heq]
  exact still_tip _ _ (n+b) _ _ ho hk hq

end ReciprocalSums.CrossPrime.Triad.Bank.FiniteRow
end
