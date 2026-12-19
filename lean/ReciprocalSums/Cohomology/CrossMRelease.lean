import ReciprocalSums.ModularForms.CrossHBoarding
import ReciprocalSums.ModularForms.CrossHEuler
import ReciprocalSums.DescentConditions.CrossDLoomPrice
import ReciprocalSums.LocalEstimates.Odds

/-! Pay at the fixed and moving places before taking the two independent row bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad
namespace Braid
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.Frobenius (GI AA AbsoluteFrob ZI)
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Wave Hand Dial point neutral)
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Radial (phase pin_count)
open ReciprocalSums.DescentCohomology.Braid (Motion roll roll_motion roll_actual roll_quiet)
open ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.CrossPrime.Triad.Geometry (qθ)
open ReciprocalSums.DescentCohomology.Radial (realGauge)
open ReciprocalSums.DescentCohomology.Braid (roll_gauge)
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}
open ReciprocalSums.DescentCohomology.Braid (signed_to_cut prime_away odd_rate)
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Limit
variable {r₀:ℕ→ℕ} [∀j,Fact (r₀ j).Prime] {U₀:Ultrafilter ℕ}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {η:∀j,cutGroup χ→*Digit (height (r₀ j))}
    {δ:ℕ→cutGroup χ} {v₀:ℕ→Unram.L}
theorem passage (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hn:3≤n) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀) (hs:Splits χ)
    (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ₀:Visible (cutGroup χ) S θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ j).val ∧
      shave 3 (θ₀ (δ j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ j y=η j z)
    (w:Oˣ) (hp:Prime p) (π:PowerSeries (Store n)→+*Q.space k)
    (hπ:∀g:Polynomial (Store n),π (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,π f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    {f₀ g₀:ℕ→cutGroup χ} (hlb:ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.Labelled χ S f₀ g₀)
    (Y:Bool→ArithmeticFiber n) (U:Bool→PowerSeries (Store n)) (hy:∀t,Y t≠0)
    (hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,
      Triad.Pulse.tameLedger α β S θ₀ η U₀ (two_mem two_adic_irreducible) n (if t then g₀ else f₀)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t)
    (hsupply:∀e,∀ᶠ j in U₀, Supply α β S ρ θ (r₀ j) (φ j) F₂ (Q.raised k) e
      (Q.test.natDegree*(multiplicity p (Y false)+multiplicity p (Y true)+1)))
    (hchart:∀e:ℕ,∀ᶠ j in U₀,∃P D:Address n (height (r₀ j))→Geom α β,
      (∀i,(2:ℕ)^e • D i=P i) ∧
      (∀g∈cutGroup χ,∀i,G5.CTSk.act (stable α β) g (P i)=P (i+roll θ₀ (r₀ j) (η j) w n g)) ∧
      Triad.Duo.Physical.Marks Q (show (α:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hα) (show (β:k₂)≠0 from ReciprocalSums.EllipticCurves.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (ReciprocalSums.EllipticCurves.placeMap dyad).injective.ne hl) M (Q.unbeam w k (height (r₀ j)))
        (fun i=>branchAt α β b₀ (P (-i))) (fun g=> -realGauge hs b₀ θ₀ (r₀ j) (η j) w n g)
        e C₀ γ ζ f (v₀ (height (r₀ j))) Z (π (U true))):
    ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A M hα hm hl i F₁ F₂ (Triad.Artin.project (qθ ρ θ (r₀ j))) (Triad.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam w k (height (r₀ j))) (roll θ₀ (r₀ j) (η j) w n)
        (realGauge hs b₀ θ₀ (r₀ j) (η j) w n) γ ζ f (v₀ (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(Q.test.natDegree*multiplicity p
          (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U false))))+c)):=by
  letI:∀j:S,Fact j.val.Prime:=fun j=>⟨(hS j j.property).1⟩
  obtain ⟨d,x,P,hneg,hP,hU,hlevy,hsync⟩:=paid_places (α:=α) (β:=β) (θ:=θ₀) (η:=η) hp w Q π hπ hk hh hlb Y
    (fun t=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)) hy (fun t => hd t)
  obtain ⟨C,C₁,hpass⟩:=border A Q x hneg he sm hS hn hk hp π hπ h0 P hP hχ hθ₀ hα hm hl w
  intro c
  have hrate:=Q.rate_real hk hp π hπ h0 (U true) (hU true)
    (C₁+C₀) c (fixed_loss Q k S (α:cutField χ) (β:cutField χ) C) _ _ _ hlevy
  filter_upwards [hrate] with e hfee
  obtain ⟨L,hL⟩:=hpass (e+1)
  filter_upwards [prime_away hN hS hr,hf,hj,hh.eventually (eventually_ge_atTop L),
    hh.eventually (eventually_ge_atTop (n+1)),hsync (e+1),hsupply e,hchart (e+1)]
    with j hq hfr hchar hmin ht hclock hw hchart'
  obtain ⟨⟨t,hE,htame⟩,hψ⟩:=hchar
  obtain ⟨t₀,ht₀,hs₀⟩:=signed_to_cut hE htame hψ
  obtain ⟨R,D,hD,hR,hM⟩:=hchart'
  refine boarding A M hN hmod hN' hχ hα hm hl hk he hc hρ ha hF hbb hs
    Fact.out sm hB hS hθ₀.1 hθ htame hs₀.1 ht' hψ w ht hD hR hM hw
    (C:=C) (C₁:=C₁) (a₁:=2^n*(Q.test.natDegree*levy p P)) hfee ?_
  intro b a hb ha hw' hy ι hι X hx
  exact hL hmin hq.1 hq.2.1 hq.2.2 hfr.1 hfr.2 ht₀ hs₀ hb ha hclock hw' hy hx

theorem odd_passage (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hn:3≤n) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ₀:Visible (cutGroup χ) S θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ j).val ∧
      shave 3 (θ₀ (δ j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ j y=η j z)
    (w:Oˣ) (hp:Prime p) (π:PowerSeries (Store n)→+*Q.space k)
    (hπ:∀g:Polynomial (Store n),π (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,π f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    {f₀ g₀:ℕ→cutGroup χ} (hlb:ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse.Labelled χ S f₀ g₀)
    (Y:Bool→ArithmeticFiber n) (U:Bool→PowerSeries (Store n)) (hy:∀t,Y t≠0)
    (hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,
      Triad.Pulse.tameLedger α β S θ₀ η U₀ (two_mem two_adic_irreducible) n (if t then g₀ else f₀)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t)
    (hsupply:∀e,∀ᶠ j in U₀, Supply α β S ρ θ (r₀ j) (φ j) F₂ (Q.raised k) e
      (Q.test.natDegree*(multiplicity p (Y false)+multiplicity p (Y true)+1)))
    (hchart:∀e:ℕ,∀ᶠ j in U₀, Wave e (Q.unbeam w k (height (r₀ j)))):
    ∀D₀:ℕ,∃C:ℕ,D₀≤C ∧ 1≤C ∧ ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      ∀P' D':Address n (height (r₀ j))→Geom α β,
      (∀i,(2:ℕ)^(e+1) • D' i=P' i) →
      (∀g∈cutGroup χ,∀i,G5.CTSk.act (stable α β) g (P' i)=P' (i+roll θ₀ (r₀ j) (η j) w n g)) →
      OddRows A C hα hm hl a₀ b₀ D' i F₂ (Triad.Artin.project (qθ ρ θ (r₀ j))) (Triad.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam w k (height (r₀ j))) (roll θ₀ (r₀ j) (η j) w n)
        (e+1) (2^(e*(2^n*(Q.test.natDegree*(
        multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U false))+
        multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U true)))))+c)):=by
  letI:∀j:S,Fact j.val.Prime:=fun j=>⟨(hS j j.property).1⟩
  obtain ⟨d,x,P,hneg,hP,_,hlevy,hsync⟩:=paid_places (α:=α) (β:=β) (θ:=θ₀) (η:=η) hp w Q π hπ hk hh hlb Y
    (fun t=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)) hy (fun t => hd t)
  obtain ⟨C,C₁,hpass⟩:=border A Q x hneg he sm hS hn hk hp π hπ h0 P hP hχ hθ₀ hα hm hl w
  intro D₀
  let fee := max C (D₀+1)
  have hCD:D₀≤fee:=le_trans (Nat.le_succ _) (le_max_right _ _)
  have hC1:1≤fee:=le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_right _ _)
  refine ⟨fee,hCD,hC1,?_⟩
  intro c
  have hrate:=odd_rate (n:=n) C₁ c (fixed_loss Q k S (α:cutField χ) (β:cutField χ) fee) _ _ _ _ Q.pos hlevy
  filter_upwards [hrate] with e hfee
  obtain ⟨L,hL⟩:=hpass (e+1)
  filter_upwards [prime_away hN hS hr,hf,hj,hh.eventually (eventually_ge_atTop L),
    hh.eventually (eventually_ge_atTop (n+1)),hsync (e+1),hsupply e,hchart (e+1)]
    with j hq hfr hchar hmin ht hclock hw hchart'
  obtain ⟨⟨t,hE,htame⟩,hψ⟩:=hchar
  obtain ⟨t₀,ht₀,hs₀⟩:=signed_to_cut hE htame hψ
  intro R D hD hR
  refine odd_boarding (Q:=Q) A hN hmod hN' hχ hα hm hl hk he hc hρ hbb
    Fact.out sm hB hS hθ₀.1 hθ htame hs₀.1 ht' hψ w ht hD hR hchart' hw
    (C:=fee) (C₁:=C₁) (a₁:=2^n*(Q.test.natDegree*levy p P)) hfee ?_
  intro b a hb ha hw' hy ι hι X hx
  obtain ⟨key,hkey⟩:=hL hmin hq.1 hq.2.1 hq.2.2 hfr.1 hfr.2 ht₀ hs₀ hb ha hclock hw' hy hx
  refine ⟨key,?_⟩
  intro x y hxy coeff d hd hodd z hz
  obtain ⟨u₁,u₂,hbudget,hin⟩:=hkey x y hxy coeff d hodd z hz
  exact ⟨u₁,u₂,hbudget.trans (le_max_left C (D₀+1)),hin⟩
end Braid
end ReciprocalSums.CrossPrime.Triad

end
