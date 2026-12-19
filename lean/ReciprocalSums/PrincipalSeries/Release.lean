import ReciprocalSums.PrincipalSeries.Bill
import ReciprocalSums.PrincipalSeries.Price
import ReciprocalSums.PrincipalSeries.ChordLite

/-! Consume one real strict supply. The marked and
projected local conditions are checked before the pigeonhole step,
not reconstructed from the resulting cardinality. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open ReciprocalSums.OnePlace
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}


local notation "O" => ℤ_[2]
variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}

theorem boarding {L T C₁ a₁:ℕ}
    (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀) (hs:Splits χ)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (ht:Continuous θ₀) (hθ:Visible (cutField χ).fixingSubgroup S θ)
    {j:(cutField χ).fixingSubgroup} (hj:Signed r j ψ) (hξ:Continuous ψ₀)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ y=θ₀ z)
    (hψ':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→ψ y=ψ₀ z)
    (w:Oˣ) (hh:n+1≤height r)
    {P D:Address n (height r)→Geom m}
    (hD:∀j,(2:ℕ)^(e+1) • D j=P j)
    (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+roll θ₀ r ψ₀ w n g))
    (hM:Marks Q (show (m:k₂)≠0 from place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) (show (m:k₂)≠1 from place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) M (Q.unbeam w k (height r))
      (fun j=>branchAt m b₀ (P (-j))) (fun g=> -realGauge hs b₀ θ₀ r ψ₀ w n g)
      (e+1) C₀ γ ζ f x Z z)
    (hsupply:Supply m S ρ θ r ψ F₂ (Q.raised k) e T)
    (hd:2^((e+1)*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))*(L+1)*
      2^fixed_loss Q k S (m:cutField χ) C<2^(e*(2^n*T)))
    (hpass:
      let b:=roll θ₀ r ψ₀ w n
      let a:=Q.unbeam w k (height r)
      Motion (cutGroup χ) b → ReciprocalSums.WeilPairing.FixedOdd.Wave (e+1) a →
      (∀g∈cutGroup χ,a (b g)=phase (Q.raised k)
        (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) (A.pull g))→
      Thread (cutGroup χ) b (e+1) (shiftedPair m b (orient m a₀ b₀ D))→
      ∀{ι:Type} [Finite ι] {R:ι→Tape (m:cutField χ) (Q.raised k)},
      (∀i,Strict (m:cutField χ) (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ))
        (outside ρ r S) F₂ (Q.raised k) (e+1) (R i))→
      ∃q:ι→Fin (2^((e+1)*a₁+C₁)),
        ∀i' j',q i'=q j'→∀c:Q.space k,∀q':ℕ,∀[Fact q'.Prime],q'≠2→∀z':GI,
        q'∈S ∨ q'=r→Invoice (cutGroup χ) b (e+1) C (strand A i m a (R i'-R j') c)
          (shiftedPair m b (orient m a₀ b₀ D)) q' z'):
    Crowd A M hm hl i F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ r)) (ReciprocalSums.DescentCohomology.Artin.project (ψ.comp ρ)) (outside ρ r S)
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
    hm hl he hρ ha hF hbb hp' sm hB hS hmove hphase
    (roll_quiet A hθ hj ht' hψ' w n) hneg (roll_gauge he ha hbb hs ht' hψ' w n)
    hD hp hM hx q hq hk htc hcc hi (by rw [Fintype.card_fin];exact hd)

end ReciprocalSums.DescentCohomology.Braid
end

/-! A strict excess at one horizontal prime survives
all old odd-place costs and the opposite ordinary test. All losses
which are constant in the precision may be taken before sending the
auxiliary prime to the given ultrafilter. -/
set_option autoImplicit false
set_option maxHeartbeats 240000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.DescentCohomology.First
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
open ReciprocalSums.OnePlace
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}


local notation "O" => ℤ_[2]
variable {N r₁:ℕ}
    {θ:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {θ₀:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {ψ:(cutField χ).fixingSubgroup→*Digit (height r)}
    {ψ₀:cutGroup χ→*Digit (height r)}


open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Limit

theorem signed_to_cut {j:(cutField χ).fixingSubgroup}
    (hj:ExactTame (cutField χ).fixingSubgroup r j) (hs:Signed r j ψ)
    (ha:∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→ψ y=ψ₀ z):
    ∃t:cutGroup χ,AtInertia r t.val ∧ Signed r t ψ₀:=by
  obtain ⟨_,y,ξ,hy,hh,_,hξ⟩:=ReciprocalSums.DescentCohomology.Stage.signed_along (cut_fixing χ) hj hs
  have he:ξ=ψ₀:=by
    apply MonoidHom.ext
    intro a
    let ax:(cutField χ).fixingSubgroup:=⟨a.val,by rw [cut_fixing];exact a.property⟩
    exact (hh ax a rfl).symm.trans (ha ax a rfl)
  exact ⟨y,hy.symm ▸ hj.1,he ▸ hξ⟩

variable {r₀:ℕ→ℕ} [∀j,Fact (r₀ j).Prime] {U₀:Ultrafilter ℕ}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {η:∀j,cutGroup χ→*Digit (height (r₀ j))}
    {δ:ℕ→cutGroup χ} {v₀:ℕ→Unram.L}

theorem prime_away (hN:N.Prime) (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hr:Tendsto r₀ U₀ atTop):
    ∀ᶠ j in U₀,¬r₀ j∣2 ∧ ¬r₀ j∣N ∧ (∀q∈S,¬q∣r₀ j):=by
  have hS':∀ᶠ j in U₀,∀q:S,q.val<r₀ j:=
    eventually_all.mpr fun q=>hr.eventually (eventually_gt_atTop q.val)
  filter_upwards [hS',hr.eventually (eventually_gt_atTop 2),
    hr.eventually (eventually_gt_atTop N)] with j h h₂ hN'
  refine ⟨Nat.not_dvd_of_pos_of_lt (by decide) h₂,Nat.not_dvd_of_pos_of_lt hN.pos hN',?_⟩
  intro q hq hd
  have he:=(Nat.prime_dvd_prime_iff_eq (hS q hq).1 (Fact.out:Nat.Prime (r₀ j))).mp hd
  exact (h ⟨q,hq⟩).ne he

theorem passage (hN:N.Prime) (hmod:N%16=7) (hN':7<N) (hχ:Cuts (-(N:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hn:3≤n) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hc:Continuous ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀) (hs:Splits χ)
    (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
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
    {f₀ g₀:ℕ→cutGroup χ} (hlb:Pulse.Labelled χ S f₀ g₀)
    (Y:Bool→ArithmeticFiber n) (U:Bool→PowerSeries (Store n)) (hy:∀t,Y t≠0)
    (hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,
      Pulse.tameLedger m S θ₀ η U₀ (two_mem two_adic_irreducible) n (if t then g₀ else f₀)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t)
    (hsupply:∀e,∀ᶠ j in U₀, Supply m S ρ θ (r₀ j) (φ j) F₂ (Q.raised k) e
      (Q.test.natDegree*(multiplicity p (Y false)+multiplicity p (Y true)+1)))
    (hchart:∀e:ℕ,∀ᶠ j in U₀,∃P D:Address n (height (r₀ j))→Geom m,
      (∀i,(2:ℕ)^e • D i=P i) ∧
      (∀g∈cutGroup χ,∀i,act m g (P i)=P (i+roll θ₀ (r₀ j) (η j) w n g)) ∧
      Marks Q (show (m:k₂)≠0 from place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) (show (m:k₂)≠1 from place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) M (Q.unbeam w k (height (r₀ j)))
        (fun i=>branchAt m b₀ (P (-i))) (fun g=> -realGauge hs b₀ θ₀ (r₀ j) (η j) w n g)
        e C₀ γ ζ f (v₀ (height (r₀ j))) Z (π (U true))):
    ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A M hm hl i F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam w k (height (r₀ j))) (roll θ₀ (r₀ j) (η j) w n)
        (realGauge hs b₀ θ₀ (r₀ j) (η j) w n) γ ζ f (v₀ (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(Q.test.natDegree*multiplicity p
          (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U false))))+c)):=by
  letI:∀j:S,Fact j.val.Prime:=fun j=>⟨(hS j j.property).1⟩
  obtain ⟨d,x,P,hneg,hP,hU,hlevy,hsync⟩:=paid_places (m:=m) (θ:=θ₀) (η:=η) hp w Q π hπ hk hh hlb Y
    (fun t=>algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)) hy (fun t => hd t)
  obtain ⟨C,C₁,hpass⟩:=border A Q x hneg he sm hS hn hk hp π hπ h0 P hP hχ hθ₀ hm hl w
  intro c
  have hrate:=Q.rate_real hk hp π hπ h0 (U true) (hU true)
    (C₁+C₀) c (fixed_loss Q k S (m:cutField χ) C) _ _ _ hlevy
  filter_upwards [hrate] with e hfee
  obtain ⟨L,hL⟩:=hpass (e+1)
  filter_upwards [prime_away hN hS hr,hf,hj,hh.eventually (eventually_ge_atTop L),
    hh.eventually (eventually_ge_atTop (n+1)),hsync (e+1),hsupply e,hchart (e+1)]
    with j hq hfr hchar hmin ht hclock hw hchart'
  obtain ⟨⟨t,hE,htame⟩,hψ⟩:=hchar
  obtain ⟨t₀,ht₀,hs₀⟩:=signed_to_cut hE htame hψ
  obtain ⟨R,D,hD,hR,hM⟩:=hchart'
  refine boarding A M hN hmod hN' hχ hm hl hk he hc hρ ha hF hbb hs
    Fact.out sm hB hS hθ₀.1 hθ htame hs₀.1 ht' hψ w ht hD hR hM hw
    (C:=C) (C₁:=C₁) (a₁:=2^n*(Q.test.natDegree*levy p P)) hfee ?_
  intro b a hb ha hw' hy ι hι X hx
  exact hL hmin hq.1 hq.2.1 hq.2.2 hfr.1 hfr.2 ht₀ hs₀ hb ha hclock hw' hy hx

end ReciprocalSums.DescentCohomology.Braid
end

/-! Obtain the marks used in the ordinary count at the
actual height of each auxiliary prime. No choice of a new diagram
and no replacement of the opposite point table are involved. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {ζ:A₂} {c₀:Oˣ} {α:I (n+1)→Tate.U (n+1)} {γ:I (n+1)→G₂}

open Solving
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire

variable {sm:Sample K ε m} {τ:Γ ℚ} {g:Tate ((ordinary m).HSel χ)}
    {f:G₂} {v':ℕ→Unram.L} {s₀:ℕ} {E:(((cutField χ).fixingSubgroup)→*Digit (height r))→Prop}
    {ξ:cutGroup χ→*Digit (height r)} {Y:I (height r)→Geom (m:k₂)} {C:I (height r)→O}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₁:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
variable {P₀:I (n+1)→Tape} {j:ℕ} {π:ArithmeticFiber n}


open ReciprocalSums.DescentCohomology.Braid ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower

theorem Sail.true_marks
    (h:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ P₀)
    (hn:0<n) (ht:Continuous θ) (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hr:∀ᶠ i in U₀,Odd (r₀ i))
    (hdial:Dialed χ b₀ θ u c₀)
    (hZ:NormalLog (m:=m) Z) (hm:m≠0) (hl:m≠1)
    (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g):
    ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
    IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,
    ∃P D':Address n (height (r₀ i))→Geom m,
      (∀j,(2:ℕ)^e • D' j=P j) ∧
      (∀g∈cutGroup χ,∀j,act m g (P j)=P (j+roll θ (r₀ i) (η i) u n g)) ∧
      Marks L₀ (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl) (dial L₀ hj)
        (L₀.unbeam u j (height (r₀ i))) (fun j=>branchAt m b₀ (P (-j)))
        (fun g=> -ReciprocalSums.DescentCohomology.Radial.realGauge hs b₀ θ (r₀ i) (η i) u n g)
        e C₀ γ ζ f (v' (height (r₀ i))) Z
        (φ (ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))):=by
  obtain ⟨B,ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,hfed,C₀,hmarks⟩:=
    h.re_meter hn ht hh hr hdial hZ (place_ne_zero ReciprocalSums.EllipticCurves.Tower.Binary.dyad hm) (place_ne_one ReciprocalSums.EllipticCurves.Tower.Binary.dyad hl)
      L₀ hj φ hφ true
  refine ⟨ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,C₀,?_⟩
  intro e
  filter_upwards [hfed,hmarks e] with i hfed' hmark
  obtain ⟨_,_,_,_,_,_,P,D',hD,hP,hB⟩:=hfed'.actual e
  rw [hB] at hmark
  exact ⟨P,D',hD,hP,hmark⟩


/-! Pass from the original receipt to an excess family over the
undepleted table at the very same prime and actual Frobenius labels. -/
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (align Aligned Anchor)
open ReciprocalSums.DescentCohomology.Limit ReciprocalSums.DescentCohomology.Repair ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Tower IsLocalRing ReciprocalSums.TameSymbols
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.DescentCohomology.First
variable {S:Finset ℕ} {ι:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ₁:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {T:(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ₁:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {F₁ F₂:cutField χ→+*k₂} {a₀:GI} {fr:ℕ→cutGroup χ}
    {f₁ g₁:ℕ→cutGroup χ} {J₁:Model} {l:ℕ} {H₀:I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape}

theorem Sail.spill
    (h:Sail sm hs b₀ X J₁ ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀ H₀)
    (A:Anchor χ ρ₁)
    (hp:p.Prime) (hmod:p%16=7) (hp':7<p) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hn:3≤n)
    (he:ReciprocalSums.RayClassGroups.Intertwines ι ρ₁) (hc:Continuous ρ₁) (hρ:Function.Surjective ρ₁)
    (ha:Aligned ι F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hB:divisors (ReciprocalSums.DescentCohomology.Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hθ:Visible (cutGroup χ) S θ) (hT:Visible (cutField χ).fixingSubgroup S T)
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→T y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hfrob:∀ᶠ j in U₀,Odd (r₀ j) ∧ AbsoluteFrob (r₀ j) (fr j).val ∧
      shave 3 (θ (fr j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ₁ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ₁ j y=η j z)
    (hdial:Dialed χ b₀ θ u c₀) (hZ:NormalLog (m:=m) Z)
    (hlb:Labelled χ S f₁ g₁)
    (hcharged:Charged m S θ η U₀ f₁ g₁ n P₀ H₀)
    (hfull:BoundedOverflow l m S ρ₁ T r₀ φ₁ F₂ U₀ n
      (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp P₀))
      (sampleAt (two_mem two_adic_irreducible) n (ReciprocalSums.DescentCohomology.Ink.stamp (flippedRow P₀)))):
    let h₂:=two_mem two_adic_irreducible
    ∃π:ArithmeticFiber n,Prime π ∧ (Ideal.span {π}).height=1 ∧ Nonempty (Lens π) ∧
      ∀L₀:Lens π,L₀.test.natDegree ≤ l ∧
      ∀ᶠ k:ℕ in atTop,∃hk:0<k,
      ∃(ζ:A₂) (α:I (n+1)→Tate.U (n+1)) (γ:I (n+1)→G₂) (f:G₂) (v':ℕ→Unram.L),
      IsPrimitiveRoot ζ (2^(n+1+2):ℕ) ∧ High.Mark ζ α γ ∧ cyclo 2 f ∧ f ζ=ζ ∧ Compatible f v' ∧
      ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial L₀ hk) hm hl ι F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (ReciprocalSums.DescentCohomology.Geometry.qθ ρ₁ T (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ₁ j).comp ρ₁))
        (ReciprocalSums.ResidualRepresentations.outside ρ₁ (r₀ j) S) (L₀.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (v' (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(L₀.test.natDegree*multiplicity π
          (sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp H₀))))+c)):=by
  let h₂:=two_mem two_adic_irreducible
  let Y:Bool→ArithmeticFiber n:=fun t=>sampleAt h₂ n (ReciprocalSums.DescentCohomology.Ink.stamp (if t then flippedRow P₀ else P₀))
  let U:Bool→PowerSeries (Store n):=fun t=>ReciprocalSums.DescentCohomology.Movement.wheel n (ReciprocalSums.DescentCohomology.Ink.stamp (if t then flippedRow H₀ else H₀))
  have hd:∀[∀j:S,Fact j.val.Prime],∀t:Bool,tameLedger m S θ η U₀ h₂ n (if t then g₁ else f₁)
      *algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) (U t)∣Y t:=by
    intro ht t
    cases t
    · exact (hcharged h₂).1.dvd
    · exact (hcharged h₂).2.dvd
  obtain ⟨hy,hz,π,hπ,h₁,hL,hQ⟩:=hfull
  have hY:∀t,Y t≠0:=by intro t;cases t;exact hy;exact hz
  refine ⟨π,hπ,h₁,hL,fun L₀=>?_⟩
  obtain ⟨_,hdeg,_,_,hSupply⟩:=hQ L₀
  refine ⟨hdeg,?_⟩
  filter_upwards [hSupply,eventually_gt_atTop 0] with k hS' hk
  obtain ⟨ψ,_,hψ,h0,_⟩:=L₀.bounded hk
  obtain ⟨ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,C₀,hmark⟩:=
    h.true_marks (by omega) hθ.1 hh (hfrob.mono fun _ ht=>ht.1) hdial hZ hm hl L₀ hk ψ hψ
  refine ⟨hk,ζ,α,γ,f,v',hζ,hα,hf,hfix,hv,?_⟩
  exact ReciprocalSums.DescentCohomology.Braid.passage A (dial L₀ hk) hp hmod hp' hχ hm hl hn hk he hc hρ ha hF hbb hs sm
    hB hS hθ hT ht' hr hh (hfrob.mono fun _ ht=>ht.2) hj u hπ ψ hψ h0 hlb Y U hY hd hS' hmark

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
