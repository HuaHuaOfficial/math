import DotsCrossMBill
import DotsCrossMOdds
import DotsLoomRelease

/-! Simultaneous ordinary and odd boarding at the same signed prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace DotsLift.CrossPrime.Triad
namespace Braid
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraFrob (GI AA AbsoluteFrob ZI)
open DotsCurve.Center (cutGroup cutField)
open DotsCurve.Tower DotsCurve.Tower.Binary
open DotsCurve.Tower.Binary.Port (Aligned)
open DotsCurve.Tower.Binary.Duo (Wave Hand Dial point neutral)
open DotsCT.Pass DotsCT.Movement DotsCT.LocalTwo DotsCurve.Horizontal
open DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open AstraRay AstraResidual AstraTame G5.AstraPrimary Filter
open DotsCT.Pass.Lens (Address)
open DotsCT.Tame DotsCT.First G5.AstraOnePlace
open DotsCT.Radial (phase pin_count)
open DotsCT.Braid (Motion roll roll_motion roll_actual roll_quiet)
open DotsLift.CrossPrime.Triad.Radial
open DotsLift.CrossPrime.Triad.Duo
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
local notation "O" => ℤ_[2]
open DotsLift.CrossPrime.Triad.Geometry (qθ)
open DotsCT.Radial (realGauge)
open DotsCT.Braid (roll_gauge)
variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*G5.AstraOnePlace.Dyadic}
    {θ₀:cutGroup χ→*G5.AstraOnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}
theorem boarding {L T C₁ a₁:ℕ}
    (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    (he:AstraRay.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀) (hs:Splits χ)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ht:Continuous θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    {j:(cutField χ).fixingSubgroup} (hj:Signed r j ψ) (hξ:Continuous ψ₀)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hψ':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→ψ y=ψ₀ z)
    (w:Oˣ) (hh:n+1≤height r)
    {P D:Address n (height r)→Geom α β}
    (hD:∀j,(2:ℕ)^(e+1) • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+roll θ₀ r ψ₀ w n g))
    (hM:Triad.Duo.Physical.Marks Q (show (α:k₂)≠0 from DotsCurve.place_ne_zero dyad hα) (show (β:k₂)≠0 from DotsCurve.place_ne_zero dyad hm) (show (α:k₂)≠(β:k₂) from (DotsCurve.placeMap dyad).injective.ne hl) M (Q.unbeam w k (height r))
      (fun j=>branchAt α β b₀ (P (-j))) (fun g=> -realGauge hs b₀ θ₀ r ψ₀ w n g)
      (e+1) C₀ γ ζ f x Z z)
    (hsupply:Supply α β S ρ θ r ψ F₂ (Q.raised k) e T)
    (hd:2^((e+1)*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))*(L+1)*
      2^fixed_loss Q k S (α:cutField χ) (β:cutField χ) C<2^(e*(2^n*T)))
    (hpass:
      let b:=roll θ₀ r ψ₀ w n
      let a:=Q.unbeam w k (height r)
      Motion (cutGroup χ) b → DotsWeil.FixedOdd.Wave (e+1) a →
      (∀g∈cutGroup χ,a (b g)=phase (Q.raised k)
        (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ)) (A.pull g))→
      Thread (cutGroup χ) b (e+1) (shiftedPair α β b (orient α β a₀ b₀ D))→
      ∀{ι:Type} [Finite ι] {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀i,Strict (α:cutField χ) (β:cutField χ) (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ))
        (outside ρ r S) F₂ (Q.raised k) (e+1) (R i))→
      ∃q:ι→Fin (2^((e+1)*a₁+C₁)),
        ∀i' j',q i'=q j'→∀c:Q.space k,∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀z':GI,
        q'∈S ∨ q'=r→Invoice (cutGroup χ) b (e+1) C (strand A i α β a (R i'-R j') c)
          (shiftedPair α β b (orient α β a₀ b₀ D)) q' z'):
    Crowd A M hα hm hl i F₁ F₂ (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ)) (outside ρ r S)
      (Q.unbeam w k (height r)) (roll θ₀ r ψ₀ w n) (realGauge hs b₀ θ₀ r ψ₀ w n)
      γ ζ f x Z (e+1) L:=by
  obtain ⟨R,hi,hx⟩:=hsupply
  obtain ⟨htc,hcc⟩:=pin_count hN hmod hN' hχ he hc hS hp' F₂
  have hmove:=roll_motion ht hξ w hh
  have hphase:=roll_actual A ht' hψ' w hh Q k
  have hwave:Wave (e+1) (Q.unbeam w k (height r)):=by
    obtain ⟨hv,_⟩:=hM;exact hv
  obtain ⟨q,hq⟩:=hpass hmove ⟨hwave.origin,hwave.shift⟩ hphase
    (oriented_thread hmove hbb hD hp) hx
  have hneg:∀g,realGauge hs b₀ θ₀ r ψ₀ w n g+(-realGauge hs b₀ θ₀ r ψ₀ w n g)=0:=
    fun _=>add_neg_cancel _
  exact occupants A M (neg_neg_of_pos (show (0:ℚ)<(N:ℚ) by exact_mod_cast hN.pos)) hχ
    hα hm hl he hρ ha hF hbb hp' sm hB hS hmove hphase
    (roll_quiet A hθ hj ht' hψ' w n) hneg (roll_gauge he ha hbb hs ht' hψ' w n)
    hD hp hM hx q hq hk htc hcc hi (by rw [Fintype.card_fin];exact hd)

theorem odd_boarding {L T C₁ a₁:ℕ}
    (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (hk:0<k)
    (he:AstraRay.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:RadicalFrame α β) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ht:Continuous θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    {j:(cutField χ).fixingSubgroup} (hj:Signed r j ψ) (hξ:Continuous ψ₀)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hψ':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→ψ y=ψ₀ z)
    (w:Oˣ) (hh:n+1≤height r)
    {P D:Address n (height r)→Geom α β}
    (hD:∀j,(2:ℕ)^(e+1) • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+roll θ₀ r ψ₀ w n g))
    (hwave:Wave (e+1) (Q.unbeam w k (height r)))
    (hsupply:Supply α β S ρ θ r ψ F₂ (Q.raised k) e T)
    (hd:2^((e+1)*a₁+C₁)*(L+1)*
      2^fixed_loss Q k S (α:cutField χ) (β:cutField χ) C<2^(e*(2^n*T)))
    (hpass:
      let b:=roll θ₀ r ψ₀ w n
      let a:=Q.unbeam w k (height r)
      Motion (cutGroup χ) b → DotsWeil.FixedOdd.Wave (e+1) a →
      (∀g∈cutGroup χ,a (b g)=phase (Q.raised k)
        (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ)) (A.pull g))→
      Thread (cutGroup χ) b (e+1) (shiftedPair α β b (orient α β a₀ b₀ D))→
      ∀{ι:Type} [Finite ι] {R:ι→Tape (α:cutField χ) (β:cutField χ) (Q.raised k)},
      (∀i,Strict (α:cutField χ) (β:cutField χ) (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ))
        (outside ρ r S) F₂ (Q.raised k) (e+1) (R i))→
      ∃q:ι→Fin (2^((e+1)*a₁+C₁)),
        ∀i' j',q i'=q j'→∀c:Q.space k,∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀z':GI,
        q'∈S ∨ q'=r→Invoice (cutGroup χ) b (e+1) C (strand A i α β a (R i'-R j') c)
          (shiftedPair α β b (orient α β a₀ b₀ D)) q' z'):
    OddRows A C hα hm hl a₀ b₀ D i F₂ (Triad.Artin.project (qθ ρ θ r)) (Triad.Artin.project (ψ.comp ρ)) (outside ρ r S)
      (Q.unbeam w k (height r)) (roll θ₀ r ψ₀ w n) (e+1) L:=by
  obtain ⟨R,hi,hx⟩:=hsupply
  obtain ⟨htc,hcc⟩:=pin_count hN hmod hN' hχ he hc hS hp' F₂
  have hmove:=roll_motion ht hξ w hh
  have hphase:=roll_actual A ht' hψ' w hh Q k
  obtain ⟨q,hq⟩:=hpass hmove ⟨hwave.origin,hwave.shift⟩ hphase
    (oriented_thread hmove hbb hD hp) hx
  exact odd_occupants (Q:=Q) A hα hm hl he hρ hbb hp' sm hB hS hwave hmove hphase
    (roll_quiet A hθ hj ht' hψ' w n) hD hp hx q hq hk htc hcc hi
    (by rw [Fintype.card_fin];exact hd)

end Braid
end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.Braid.boarding
#print axioms DotsLift.CrossPrime.Triad.Braid.odd_boarding
end
