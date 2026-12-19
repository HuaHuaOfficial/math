import ReciprocalSums.LocalOperators.Quays
import ReciprocalSums.LocalOperators.Ration
import ReciprocalSums.Descent.QuadraticPairs.Sail
import ReciprocalSums.Frobenius.InertiaSign
import ReciprocalSums.LocalOperators.Prices
import Mathlib.Combinatorics.Pigeonhole

/-! Pass from a fixed payment on the real odd places to
local orthogonality of the actual scaled difference at the other place.
Every operation below uses the same D, Anchor, clock and lens. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {m d:ℚ} {I:Type} [AddCommGroup I] [Fintype I] {e n:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {k:ℕ} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {X:Tape (m:cutField χ) (Q.raised k)} {a:I→(Q.space k)} {b:Γ ℚ→I}
    {P D:I→Geom m} {u t:G₂→I}
    {J:Type} [Fintype J] (M:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial J ((Q.space k)))


theorem strand_smul (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (m:ℚ) (a:I→(Q.space k)) (c:(Q.space k)) (l:ℕ) (X:Tape (m:cutField χ) (Q.raised k)):
    strand A i m a (l • X) c=l • strand A i m a X c:=by
  funext g j
  simp only [strand,Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul]

theorem strand_sub (A:Anchor χ ρ) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (m:ℚ) (a:I→(Q.space k)) (c:(Q.space k)) (X Z:Tape (m:cutField χ) (Q.raised k)):
    strand A i m a (X-Z) c=strand A i m a X c-strand A i m a Z c:=by
  funext g j
  simp only [strand,Pi.sub_apply,AddMonoidHom.sub_apply,map_sub]

theorem connect_charged {C:ℕ}
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a) (hx:Strict (m:cutField χ) s v B F₂ (Q.raised k) e X)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (Y:Board (m:k₂) t e) (hY:∀j,Y.val j=branchAt m b₀ (D (-j)))
    (c:(Q.space k))
    (hod:∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i m a X c) (shiftedPair m b (orient m a₀ b₀ D)) r z):
    neutral e ((M.pair (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu ht ho).cup
      ((hx.times ((2:ℕ)^C)).atSite F₁) (M.source a c Y)):=by
  apply connect A M hd hχ hm hl he ha hF hbb hv (hx.times ((2:ℕ)^C)) hb hw hu ht ho hr hD hp Y hY c
  rw [strand_smul]
  exact invoices hm hl hb (strand_thread A he hv hx hw c) (oriented_thread hb hbb hD hp) hod


theorem at_one
    (hm:m≠0) (hl:m≠1) (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀)
    (hv:Wave e a) (hx:Strict (m:cutField χ) s v B F₂ (Q.raised k) e X)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (hr:b ∘ twistedRes dyad a₀⁻¹=u):
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One
      (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) (hx.atSite F₁):=by
  obtain ⟨basis⟩:=Q.register k
  apply hx.atSite_one F₁ basis _ _ hv hu
  intro g
  have hi:twistedRes dyad a₀⁻¹ g∈cutGroup χ:=by
    change a₀⁻¹*resGal (Rat.castHom k₂) g*(a₀⁻¹)⁻¹∈cutGroup χ
    rw [inv_inv]
    exact ha.inside he g
  exact (congrArg a (congrFun hr.symm g)).trans ((hw _ hi).trans
    (congrArg (phase (Q.raised k) s v) (ha.at_return A he g)))

omit [Fintype I] in
theorem atSite_scaled {Z:Tape (m:cutField χ) (Q.raised k)}
    (hx:Strict (m:cutField χ) s v B F₂ (Q.raised k) e X)
    (hz:Strict (m:cutField χ) s v B F₂ (Q.raised k) e Z)
    (F₁:cutField χ→+*k₂) (C:ℕ) :
    (((hx.difference hz).times C).atSite F₁)=C • hx.atSite F₁-C • hz.atSite F₁:=by
  funext g
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  simp only [Pi.sub_apply,Pi.smul_apply,AddMonoidHom.sub_apply,AddMonoidHom.nsmul_apply,
    Strict.atSite_apply,map_nsmul,map_sub,smul_sub] <;> rfl

theorem deduct {C N:ℕ} {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hv:Wave e a)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hu:Hand u) (ht:Hand t) (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (Y:Board (m:k₂) t e) (hY:∀j,Y.val j=branchAt m b₀ (D (-j)))
    (D₀:Board (m:k₂) u e)
    (hcount:∀W:ι→G₂→Tangent (Q.space k) (m:k₂) e,
      (∀x,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One
        (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) (W x))→
      (∀x c,neutral e ((M.pair (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu ht ho).cup
        (W x) (M.source a c Y)))→
      ∃f:ι→Fin N,∀x y,f x=f y→∃v₀ w,W x-W y=M.source a v₀ D₀+
        point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w)
    {R:ι→Tape (m:cutField χ) (Q.raised k)}
    (hx:∀x,Strict (m:cutField χ) s v B F₂ (Q.raised k) e (R x))
    (q:ι→U)
    (hfee:∀x y,q x=q y→∀c:Q.space k,∀r:ℕ,∀[Fact r.Prime],r≠2→∀z:Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i m a (R x-R y) c)
        (shiftedPair m b (orient m a₀ b₀ D)) r z):
    ∃f:ι→Fin N,∀x y,q x=q y→f x=f y→∃v₀ w,
      ((2:ℕ)^C • (hx x).atSite F₁-(2:ℕ)^C • (hx y).atSite F₁)=
        M.source a v₀ D₀+point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w:=by
  choose f hf using fun z:Set.range q=>z.property
  let base:ι→ι:=fun x=>f ⟨q x,x,rfl⟩
  have hb' (x:ι):q x=q (base x):=(hf ⟨q x,x,rfl⟩).symm
  let W (x:ι):=((((hx x).difference (hx (base x))).times ((2:ℕ)^C)).atSite F₁)
  have hW (x:ι):ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One
      (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) (W x):=
    at_one A hm hl he ha hv (((hx x).difference (hx (base x))).times ((2:ℕ)^C)) hw hu hr
  have hN (x:ι) (c:Q.space k):neutral e
      ((M.pair (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu ht ho).cup
        (W x) (M.source a c Y)):=
    connect_charged A M hd hχ hm hl he ha hF hbb hv ((hx x).difference (hx (base x)))
      hb hw hu ht ho hr hD hp Y hY c (hfee x (base x) (hb' x) c)
  obtain ⟨φ,hφ⟩:=hcount W hW hN
  refine ⟨φ,fun x y hxy heq=>?_⟩
  have hbase:base x=base y:=congrArg f (Subtype.ext hxy)
  obtain ⟨v₀,w,hh⟩:=hφ x y heq
  refine ⟨v₀,w,?_⟩
  rw [←hh]
  dsimp only [W]
  have he':(hx (base x)).atSite F₁=(hx (base y)).atSite F₁:=
    congrArg (fun j=>(hx j).atSite F₁) hbase
  rw [atSite_scaled (hx x) (hx (base x)) F₁ ((2:ℕ)^C),
    atSite_scaled (hx y) (hx (base y)) F₁ ((2:ℕ)^C),he']
  abel

end ReciprocalSums.DescentCohomology.Braid
end

/-! Apply the ordinary logarithm test to a single
symmetric CM table and every globally paid strict family.  The
power of two paid on the global class is fixed before taking the
finite character index.  We keep a normalized generator, not a
trivialization of the entire local H¹. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {m d:ℚ} {h e n k C C₀:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→Geom m} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:Points (m:C₂)→+C₂} {z:Q.space k}

theorem opposite_board (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g)):
    ∃Y:Board (m:k₂) t e,(∀j,Y.val j=branchAt m b₀ (D (-j))) ∧
      ∀j,(2:ℕ)^e • Y.val j=branchAt m b₀ (P (-j)):=by
  have heq (g:G₂):b (twistedRes dyad a₀⁻¹ g)+t g=0:=by
    change (b ∘ twistedRes dyad a₀⁻¹) g+t g=0
    rw [hr,ho]
  refine ⟨⟨_,actual_board he ha hbb hb hD hp heq⟩,fun j=>rfl,fun j=>?_⟩
  change (2:ℕ)^e • branchAt m b₀ (D (-j))=_
  rw [←map_nsmul,hD]

theorem meter_family {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (hM:Marks Q (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) M a
      (fun j=>branchAt m b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (m:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (m:cutField χ) s v B F₂ (Q.raised k) e (R j))
    (q:ι→U)
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀r:ℕ,∀[Fact r.Prime],r≠2→∀z':Γ ℚ,
      Invoice (cutGroup χ) b e C (strand A i m a (R j-R l) c)
        (shiftedPair m b (orient m a₀ b₀ D)) r z') :
    ∃(hv:Wave e a) (hu:Hand u) (D₀:Board (m:k₂) u e),
      UnitRow m γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
      ∃φ:ι→Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀)),
        ∀j l,q j=q l→φ j=φ l→∃v₀ w,
        (2:ℕ)^C • (hx j).atSite F₁-(2:ℕ)^C • (hx l).atSite F₁=
        M.source a v₀ D₀+point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w:=by
  obtain ⟨hv,ht,h⟩:=hM
  have hu:=hb.as_hand he ha hr
  obtain ⟨⟨D₀,h₀⟩,bound⟩:=h u hu ho
  obtain ⟨Y,hY,hY'⟩:=opposite_board he ha hbb hb ho hr hD hp
  refine ⟨hv,hu,D₀,h₀,?_⟩
  exact deduct A M hd hχ hm hl he ha hF hbb hv hb hw hu ht ho hr hD hp
    Y hY D₀ (fun W=>bound D₀ h₀ Y hY' W) hx q hfee

end ReciprocalSums.DescentCohomology.Braid
end

/-! In the high primitive direction an occupied ordinary
coset is orthogonal against every opposite Kummer board.  All
non-listed, non-moving places are removed from the accounting. -/
/-! The ordinary summand and its exact translate are invisible against
every genuine Kummer board for the opposite local clock. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.Selmer
open scoped Classical
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {m:k} {e:ℕ}
  {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J] {a:I→V} {s t:G→I}

theorem ordinary_neutral (M:Dial J V) (hm:m≠0) (hl:m≠1)
    (ha:Wave e a) (hs:Hand s) (ht:Hand t) (ho:∀g,s g+t g=0)
    {X:G→Tangent V m e} {D:Board m s e} {c:V} {p:Tangent V m e}
    (hX:X=M.source a c D+point (rotor hm hl ha hs) p)
    (w:V) (E:Board m t e) :
    neutral e ((M.pair hm hl ha hs ht ho).cup X (M.source a w E)):=by
  let P:=M.pair hm hl ha hs ht ho
  have he:=P.exact_left (x:=point (rotor hm hl ha hs) p) ⟨p,fun _=>rfl⟩
    (M.source_one hm hl ha ht w E)
  have h:=M.source_neutral hm hl ha hs ht ho c w D E
  rw [hX]
  convert h.add he using 1
  funext g f
  exact P.add _ _ _

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
end

set_option maxHeartbeats 2800000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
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


theorem rim_invoice {X:Tape (m:cutField χ) (Q.raised k)}
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hv:Wave e a) (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e X)
    (c:Q.space k) (q:ℕ) [hq:Fact q.Prime] (ho:q≠2) (d':Γ ℚ)
    (hloc:q∈S ∨ q=r→Invoice (cutGroup χ) b e C (strand A i m a X c)
      (shiftedPair m b (orient m a₀ b₀ D)) q d'):
    Invoice (cutGroup χ) b e C (strand A i m a X c)
      (shiftedPair m b (orient m a₀ b₀ D)) q d':=by
  by_cases h:q∈S ∨ q=r
  · exact hloc h
  have hr:¬q∣r:=mt (Nat.prime_dvd_prime_iff_eq hq.out hp').mp (fun heq=>h (Or.inr heq))
  have hy:=oriented_thread hb hbb hD hp
  exact free_invoice hρ hS ho (fun hq=>h (Or.inl hq)) hr (strand_thread A he hv hx hw c)
    hy (strand_quiet A hx i a c) (opposite_quiet A sm hB _ hy hz) C d'

theorem meter_rim {ι U:Type}
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (hM:Marks Q (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) M a
      (fun j=>branchAt m b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (m:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e (R j))
    (q:ι→U)
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':Γ ℚ,
      p'∈S ∨ p'=r→Invoice (cutGroup χ) b e C (strand A i m a (R j-R l) c)
        (shiftedPair m b (orient m a₀ b₀ D)) p' z') :
    ∃(hv:Wave e a) (hu:Hand u) (D₀:Board (m:k₂) u e),
      UnitRow m γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
      ∃φ:ι→Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀)),
        ∀j l,q j=q l→φ j=φ l→
        let X:=(2:ℕ)^C • (hx j).atSite F₁-(2:ℕ)^C • (hx l).atSite F₁
        (∃v₀ w,X=M.source a v₀ D₀+
          point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w) ∧
        ∀(ht:Hand t) (c:Q.space k) (E:Board (m:k₂) t e),neutral e
          ((M.pair (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu ht ho).cup
            X (M.source a c E)):=by
  have hwave:Wave e a:=by obtain ⟨hw,_⟩:=hM;exact hw
  obtain ⟨hv,hu,D₀,h₀,φ,hφ⟩:=meter_family A M hd hχ hm hl he ha hF hbb hb hw ho hr
    hD hp hM hx q (C:=C) (fun j l hq c p' _ hn g=>
      rim_invoice A he hρ hbb hp' sm hB hS hwave hb hw hz hD hp
        ((hx j).difference (hx l)) c p' hn g (hfee j l hq c p' hn g))
  refine ⟨hv,hu,D₀,h₀,φ,?_⟩
  intro j l hq heq
  obtain ⟨v₀,w,h⟩:=hφ j l hq heq
  exact ⟨⟨v₀,w,h⟩,fun ht c E=>M.ordinary_neutral _ _ hv hu ht ho h c E⟩

end ReciprocalSums.DescentCohomology.Braid
end

/-! A collection of points above the rank-d threshold
meets an actual fibre at more than 2^d distinct last bits.  No linear
span and no replacement of a point by an arbitrary cochain are used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.DescentCohomology.Radial
open scoped Classical

theorem stripe {A:Type} [AddCommGroup A] {e d:ℕ} {J:Type} [Fintype J]
    (f:J→A) (hi:Function.Injective f)
    (he:∀i j,(2:ℕ)^e • (f i-f j)=0)
    (hc:2^(e*d)<Fintype.card J):
    ∃b:ℕ,b<e ∧ ∃z:Fin (2^d+1)→J,
      Function.Injective (fun l=>(2:ℕ)^b • f (z l)) ∧
      ∀l t,(2:ℕ)^(b+1) • (f (z l)-f (z t))=0:=by
  induction e generalizing J with
  | zero =>
    haveI : Subsingleton J:=⟨fun i j=>hi (sub_eq_zero.mp
      (by simpa only [pow_zero,one_smul] using he i j))⟩
    rw [zero_mul,pow_zero] at hc
    exact False.elim ((not_lt_of_ge (Fintype.card_le_one_iff_subsingleton.mpr (inferInstance:Subsingleton J))) hc)
  | succ e ih =>
    let g:J→A:=fun i=>(2:ℕ)^e • f i
    let P:=Set.range g
    letI:=Fintype.ofFinite P
    let π:J→P:=fun i=>⟨g i,i,rfl⟩
    by_cases hp:2^d<Fintype.card P
    · obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le
        (show Fintype.card (Fin (2^d+1))≤Fintype.card P by rw [Fintype.card_fin];exact hp)
      choose z hz using fun l:Fin (2^d+1)=>(w l).property
      refine ⟨e,Nat.lt_succ_self _,z,fun i j h=>w.injective ?_,fun i j=>he _ _⟩
      exact Subtype.ext ((hz i).symm.trans (h.trans (hz j)))
    have hw:Fintype.card P*2^(e*d)<Fintype.card J:=by
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_not_gt hp))
      rw [←pow_add,add_comm d (e*d),←Nat.succ_mul]
      exact hc
    obtain ⟨x,hx⟩:=Fintype.exists_lt_card_fiber_of_mul_lt_card π hw
    let U:=Finset.univ.filter fun i:J=>π i=x
    have hu:2^(e*d)<Fintype.card (↥U):=by rw [Fintype.card_coe];exact hx
    have ha (i:↥U):g i.val=x.val:=congrArg Subtype.val (Finset.mem_filter.mp i.property).2
    have hb (i j:↥U):(2:ℕ)^e • (f i.val-f j.val)=0:=by
      rw [smul_sub]
      exact sub_eq_zero.mpr ((ha i).trans (ha j).symm)
    obtain ⟨b,hb',z,hz,ht⟩:=ih (fun i:↥U=>f i.val) (hi.comp Subtype.val_injective) hb hu
    exact ⟨b,Nat.lt_succ_of_lt hb',fun i=>(z i).val,hz,ht⟩

end ReciprocalSums.DescentCohomology.Radial
end

/-! A deterministically bounded loss separates actual
residual cochains which lift to any prescribed height, retaining their
pair of source indices and their exact scalar, even if the span of all
the stored rows is not known to be saturated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField ReciprocalSums.Frobenius
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]

variable {n a k r e d:ℕ} {S:Finset ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {K:IntermediateField ℚ AA} {m:K} {F:K→+*ℚ_[2]}
    {ρ:Γ K→*K.fixingSubgroup} {s v:Γ K→ℕ} {ι:Type} {B:Set (Γ K)}

theorem Strict.cut_down {X:Tape m (Q.raised k)}
    (hx:Strict m s v B F (Q.raised k) e X)
    (he:(2:ℕ)^a • X=0):Strict m s v B F (Q.raised k) a X:=by
  refine ⟨fun g x=>?_,hx.continuousAt,hx.outside,hx.strict,hx.rule⟩
  rw [←AddMonoidHom.nsmul_apply,←Pi.smul_apply,he]
  rfl

def budget (Q:Lens p) (k:ℕ) (S:Finset ℕ) (m:K) (t d:ℕ):ℕ:=
  d+fixed_loss Q k S m t+1

theorem strict_stripe [Fintype ι] (hm:m≠0) (hl:m≠1) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape m (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict m s v (outside ρ r S) F (Q.raised k) (e+1) (X i))
    (t:ℕ)
    (hcard:2^(e*d+budget Q k S m t d)≤Fintype.card ι):
    ∃b:ℕ,b≤e ∧ ∃z:Fin (2^d+1)→ι,
      Function.Injective (fun j=>(2:ℕ)^t • ((2:ℕ)^b • (X (z j)-X (z 0)))) ∧
      ∀j,Strict m s v (outside ρ r S) F (Q.raised k) (t+1)
        ((2:ℕ)^b • (X (z j)-X (z 0))):=by
  let P:=Set.range (fun i=>(2:ℕ)^t • X i)
  letI:=Fintype.ofFinite P
  let q:ι→P:=fun i=>⟨_,i,rfl⟩
  have hq:=charged_family (a:=t) hm hl hk ht hc hi hx q
    (fun i j hij=>congrArg Subtype.val hij)
  have hbig:2^((e+1)*d)<Fintype.card P:=by
    by_contra! h
    have h₁:=hcard.trans (hq.trans (Nat.mul_le_mul_right _ h))
    rw [←pow_add] at h₁
    unfold budget at h₁
    exact (not_le_of_gt (Nat.pow_lt_pow_right (show 1<(2:ℕ) by decide)
      (show (e+1)*d+fixed_loss Q k S m t<e*d+(d+fixed_loss Q k S m t+1) by
        rw [Nat.succ_mul];omega))) h₁
  choose w hw using fun l:P=>l.property
  change ∀l:P,(2:ℕ)^t • X (w l)=l.val at hw
  have hP (x:P):(2:ℕ)^(e+1) • x.val=0:=by
    rw [←hw x,smul_comm]
    have hcap:(2:ℕ)^(e+1) • X (w x)=0:=by
      funext g;apply AddMonoidHom.ext;intro y
      rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,(hx (w x)).capped]
      rfl
    rw [hcap,smul_zero]
  obtain ⟨b,hb,z,hz,hz'⟩:=stripe (fun x:P=>x.val) Subtype.val_injective
    (fun i j=>by rw [smul_sub,hP,hP,sub_self]) hbig
  refine ⟨b,Nat.le_of_lt_succ hb,w ∘ z,?_,?_⟩
  · intro i j hij
    apply hz
    change (2:ℕ)^t • ((2:ℕ)^b • (X (w (z i))-X (w (z 0))))=
      (2:ℕ)^t • ((2:ℕ)^b • (X (w (z j))-X (w (z 0)))) at hij
    have hh (l:Fin (2^d+1)):
        (2:ℕ)^t • ((2:ℕ)^b • (X (w (z l))-X (w (z 0))))=
        (2:ℕ)^b • (z l).val-(2:ℕ)^b • (z 0).val:=by
      rw [smul_comm,smul_sub ((2:ℕ)^t),hw (z l),hw (z 0),smul_sub]
    rw [hh i,hh j] at hij
    simpa only [sub_add_cancel] using congrArg (· + (2:ℕ)^b • (z 0).val) hij
  intro j
  refine (((hx (w (z j))).difference (hx (w (z 0)))).times ((2:ℕ)^b)).cut_down ?_
  change (2:ℕ)^(t+1) • ((2:ℕ)^b • (X (w (z j))-X (w (z 0))))=0
  have h:=hz' j 0
  rw [←mul_smul,show (2:ℕ)^(t+1)*2^b=2^(b+1)*2^t by rw [←pow_add,←pow_add,show t+1+b=b+1+t by omega],
    mul_smul ((2:ℕ)^(b+1)),smul_sub ((2:ℕ)^t),hw (z j),hw (z 0)]
  exact h

end ReciprocalSums.DescentCohomology.Radial
end

/-! A pair of places accounts for *all* conjugate labels
over a rational prime. We move both payment witnesses, including the
division-point correction, not merely the values of the local cup. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame Ideal MulAction ReciprocalSums.WeilPairing
open scoped Classical Pointwise
variable {m:ℚ} {I:Type} [AddCommGroup I] {b:GI→I} {X Y:GI→I→Geom m}
    {H:Subgroup GI} {p e C:ℕ} [Fact p.Prime] {a z:GI}

private lemma vertex_turn_site (v:Site) (a z:GI) (g:Γ (atSite v)):
    twistedRes v (z*a) g*z=z*twistedRes v a g:=by
  change z*a*resGal (placeMap v) g*(z*a)⁻¹*z=z*(a*resGal (placeMap v) g*a⁻¹)
  group

private lemma vertex_restore_site (v:Site) (a z:GI) (g:Γ (atSite v)):
    z⁻¹*twistedRes v (z*a) g*z=twistedRes v a g:=by
  rw [mul_assoc,vertex_turn_site,inv_mul_cancel_left]

lemma point_turn (v:Site) (a z:GI) (P:Geom m):
    twistedPoint v (z*a) m (act m z P)=twistedPoint v a m P:=by
  change mapGeom (placeMap v) m (act m (z*a)⁻¹ (act m z P))=_
  rw [←act_mul,show (z*a)⁻¹*z=a⁻¹ by group]
  rfl

variable {v:Site}

lemma shift_turn (hb:Motion H b) (hz:z∈H)
    {g:Γ (atSite v)} (hg:twistedRes v (z*a) g∈H):
    twistedRes v a g∈H ∧ b (twistedRes v (z*a) g)=b (twistedRes v a g):=by
  have h:twistedRes v a g∈H:=by
    rw [←vertex_restore_site v a z g]
    exact H.mul_mem (H.mul_mem (H.inv_mem hz) hg) hz
  have h₀:=congrArg b (vertex_turn_site v a z g)
  rw [hb.plus _ hg _ hz,hb.plus _ hz _ h,add_comm (b z)] at h₀
  exact ⟨h,add_right_cancel h₀⟩

lemma Thread.turn (hx:Thread H b e X) (hb:Motion H b) (hz:z∈H)
    {g:Γ (atSite v)} (hg:twistedRes v (z*a) g∈H) (j:I):
    restrictAt v (z*a) X g j=
      restrictAt v a X g (j+b z)+twistedPoint v (z*a) m (X z j)-
      act (placeMap v m) g (twistedPoint v (z*a) m (X z (j+b (twistedRes v a g)))):=by
  obtain ⟨h,he⟩:=shift_turn hb hz hg
  have h₁:=hx.law _ hg _ hz j
  rw [vertex_turn_site,hx.law _ hz _ h,he] at h₁
  have h₂:=congrArg (twistedPoint v (z*a) m) h₁
  have h₃ (P:Geom m):twistedPoint v (z*a) m (act m (twistedRes v (z*a) g) P)=
      act (placeMap v m) g (twistedPoint v (z*a) m P):=
    twisted_action v (z*a) g P
  rw [map_add,map_add,point_turn,h₃] at h₂
  apply (eq_sub_iff_add_eq).2
  exact (add_comm _ _).trans h₂.symm

theorem paid.turn (hx:Thread H b e X) (hb:Motion H b) (hz:z∈H)
    {R R':Set (Γ (atSite v))} (hr:R' ⊆ R)
    (h:paid (H.comap (twistedRes v a).toMonoidHom) (b ∘ twistedRes v a) e (restrictAt v a X) R):
    paid (H.comap (twistedRes v (z*a)).toMonoidHom) (b ∘ twistedRes v (z*a)) e
      (restrictAt v (z*a) X) R':=by
  obtain ⟨x,hl,hx'⟩:=h
  refine ⟨fun j=>x (j+b z)-twistedPoint v (z*a) m (X z j),fun j=>?_,?_⟩
  · rw [smul_sub,hl _,←map_nsmul,hx.apt _ hz _,map_zero,sub_zero]
  intro g hg hg'
  have ht:twistedRes v (z*a) g∈H:=hg
  obtain ⟨h₀,he⟩:=shift_turn hb hz ht
  have h₁:=hx' g h₀ (hr hg')
  funext j
  rw [hx.turn hb hz ht,h₁]
  change (act (placeMap v m) g (x (j+b z+b (twistedRes v a g)))-x (j+b z))+
      twistedPoint v (z*a) m (X z j)-
      act (placeMap v m) g (twistedPoint v (z*a) m (X z (j+b (twistedRes v a g))))=
    act (placeMap v m) g (x (j+b (twistedRes v (z*a) g)+b z)-
      twistedPoint v (z*a) m (X z (j+b (twistedRes v (z*a) g))))-
        (x (j+b z)-twistedPoint v (z*a) m (X z j))
  rw [he,add_right_comm j (b z),show ∀P Q:Geom (placeMap v m),
    act _ g (P-Q)=act _ g P-act _ g Q from fun P Q=>map_sub (actHom _ g) P Q]
  abel

lemma vertex_turn (p:ℕ) [Fact p.Prime] (a z:GI) (g:Γ ℚ_[p]):
    atVertex p (z*a) g*z=z*atVertex p a g:=by
  change z*a*resGal (placeMap (vertex p)) g*(z*a)⁻¹*z=z*(a*resGal (placeMap (vertex p)) g*a⁻¹)
  group

lemma vertex_restore (p:ℕ) [Fact p.Prime] (a z:GI) (g:Γ ℚ_[p]):
    z⁻¹*atVertex p (z*a) g*z=atVertex p a g:=by
  rw [mul_assoc,vertex_turn,inv_mul_cancel_left]

lemma prime_turn (Q:Ideal ZI) [CharP (ZI ⧸ Q) p] (z:GI):CharP (ZI ⧸ (z • Q)) p:=by
  refine ⟨fun m=>?_⟩
  rw [←map_natCast (Ideal.Quotient.mk _),Ideal.Quotient.eq_zero_iff_mem,
    mem_pointwise_smul_iff_inv_smul_mem,i_nat,
    ←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ p]

theorem cleared.turn (hb:Motion H b) (hx:Thread H b e X) (hy:Thread H b e Y)
    (hz:z∈H) (h:cleared H b e X Y p a):cleared H b e X Y p (z*a):=by
  rcases h with h|⟨Q,hQ,hc,hs,h₁,h₂⟩
  · exact Or.inl (paid.turn (v:=vertex p) (a:=a) hx hb hz (Set.Subset.refl _) h)
  have hi:{g:Γ ℚ_[p]|InQ (z • Q) (atVertex p (z*a) g)} ⊆
      {g:Γ ℚ_[p]|InQ Q (atVertex p a g)}:=by
    intro g hg
    have hg':InQ (z • Q) (atVertex p (z*a) g):=hg
    have hr:=hg'.conj z⁻¹
    rw [inv_smul_smul,inv_inv,vertex_restore] at hr
    exact hr
  refine Or.inr ⟨z • Q,inferInstance,prime_turn Q z,?_,paid.turn (v:=vertex p) (a:=a) hx hb hz hi h₁,
    paid.turn (v:=vertex p) (a:=a) hy hb hz hi h₂⟩
  intro g
  change atVertex p (z*a) g • (z • Q)=z • Q
  rw [←mul_smul,vertex_turn,mul_smul,show atVertex p a g • Q=Q from hs g]

theorem Invoice.turn {χ:Quad ℚ} (hb:Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hz:χ z=χ a) (h:Invoice (cutGroup χ) b e C X Y p a):
    Invoice (cutGroup χ) b e C X Y p z:=by
  have hh:z*a⁻¹∈cutGroup χ:=by change χ (z*a⁻¹)=1;rw [map_mul,map_inv,hz,mul_inv_cancel]
  obtain ⟨l,k,hcost,h'⟩:=h
  refine ⟨l,k,hcost,?_⟩
  simpa only [inv_mul_cancel_right] using
    h'.turn hb (hx.times _) (hy.times _) hh

theorem Invoice.pair {χ:Quad ℚ} (hb:Motion (cutGroup χ) b)
    (hx:Thread (cutGroup χ) b e X) (hy:Thread (cutGroup χ) b e Y)
    (hneg:χ a≠1)
    (h:Invoice (cutGroup χ) b e C X Y p 1)
    (h':Invoice (cutGroup χ) b e C X Y p a) (z:GI):
    Invoice (cutGroup χ) b e C X Y p z:=by
  rcases Int.units_eq_one_or (χ z) with hz|hz
  · exact h.turn hb hx hy (hz.trans (map_one χ).symm)
  exact h'.turn hb hx hy (hz.trans ((Int.units_eq_one_or (χ a)).resolve_left hneg).symm)

end ReciprocalSums.DescentCohomology.Braid
end

/-! A large strict family has a large single-label
fibre even after paying a *fixed* 2-power on every cocycle. The
bound does not introduce an inverse system or an unproved finiteness
property of the full strict module. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ReciprocalSums.DescentCohomology.Radial
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.Selmer ReciprocalSums.ResidualRepresentations ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves Filter
open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Repair IntermediateField ReciprocalSums.Frobenius
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank

variable {n a k r e:ℕ} {S:Finset ℕ} {p:ArithmeticFiber n} {Q:Lens p}
    {K:IntermediateField ℚ AA} {m:K} {F:K→+*ℚ_[2]}
    {ρ:Γ K→*K.fixingSubgroup} {s v:Γ K→ℕ} {ι J:Type}

theorem many_same [Fintype ι] [Fintype J] {T:Type}
    (q:ι→J) (f:ι→T) (t:ℕ)
    (h:Fintype.card J*t<Nat.card (Set.range (fun i=>(q i,f i)))):
    ∃j:J,∃z:Fin t→ι,(∀l,q (z l)=j) ∧ Function.Injective (fun l=>f (z l)):=by
  let P:=Set.range (fun i=>(q i,f i))
  letI:=Fintype.ofFinite P
  let π:P→J:=fun x=>x.val.1
  have hc:Fintype.card J*t<Fintype.card P:=by
    change Fintype.card J*t<Nat.card P at h
    rwa [Nat.card_eq_fintype_card] at h
  obtain ⟨j,hj⟩:=Fintype.exists_lt_card_fiber_of_mul_lt_card π hc
  let U:=Finset.univ.filter fun x:P=>π x=j
  have hu:Fintype.card (Fin t)≤Fintype.card (↥U):=by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hj.le
  obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le hu
  have ha (l:Fin t):∃i,(q i,f i)=(w l).val.val:=(w l).val.property
  choose z hz using ha
  have hq (l:Fin t):q (z l)=j:=(congrArg Prod.fst (hz l)).trans
    (Finset.mem_filter.mp (w l).property).2
  refine ⟨j,z,hq,fun l l' he=>w.injective ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [←hz,←hz,hq,hq]
  exact Prod.ext rfl he

theorem many_charged [Fintype ι] [Fintype J] (hm:m≠0) (hl:m≠1) (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F))
    (hc:Nat.card (ScalarKer ρ r S F)≤2^((S.card+1)*2))
    {X:ι→Tape m (Q.raised k)} (hi:Function.Injective X)
    (hx:∀i,Strict m s v (outside ρ r S) F (Q.raised k) e (X i))
    (q:ι→J) (t:ℕ)
    (h:Fintype.card J*t*2^fixed_loss Q k S m a<Fintype.card ι):
    ∃j:J,∃z:Fin t→ι,(∀l,q (z l)=j) ∧
      Function.Injective (fun l=>(2:ℕ)^a • X (z l)):=by
  let f:=fun i=>(2:ℕ)^a • X i
  let P:=Set.range (fun i=>(q i,f i))
  letI:=Fintype.ofFinite P
  let b:ι→P:=fun i=>⟨_,i,rfl⟩
  have hb (i j:ι) (he:b i=b j):f i=f j:=congrArg (fun z:P=>z.val.2) he
  have hr:=charged_family (a:=a) hm hl hk ht hc hi hx b hb
  apply many_same q f t
  change Fintype.card J*t<Nat.card P
  rw [Nat.card_eq_fintype_card]
  exact lt_of_not_ge (fun hn=>h.not_ge (hr.trans (Nat.mul_le_mul_right _ hn)))

theorem single_cost (e a b c d:ℕ) (hd:(e+1)*a+b+c<e*d):
    (Fintype.card (Fin (2^((e+1)*a+b)))*2^c< Fintype.card (Fin (2^(e*d)))):=by
  rw [Fintype.card_fin,Fintype.card_fin,←pow_add]
  exact Nat.pow_lt_pow_right (by decide) hd

end ReciprocalSums.DescentCohomology.Radial
end

/-! A witness for the ordinary layer, not a cardinality
assumption. The compressed family uses the same strict cochains and both
oriented labels. It is unramified after taking the indicated additive
row, and lies in the span of an actual normalized chart at the other
2-adic place. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.WeilPairing ReciprocalSums.DescentCohomology.Tame
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.DescentCohomology.Ink (I)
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


open ReciprocalSums.DescentCohomology.First

theorem Invoice.discard {I:Type} [AddCommGroup I] {H:Subgroup (Γ ℚ)}
    {q:ℕ} [Fact q.Prime] {d:GI} {X Y:GI→I→Geom m} {b:GI→I}
    (h:Invoice H b e C X Y q d):
    cleared H b e ((2:ℕ)^C • X) 0 q d:=by
  obtain ⟨i,j,hij,h⟩:=h.allocate
  rw [hij,add_comm,pow_add,mul_smul]
  have hv:=h.more ((2:ℕ)^j)
  unfold cleared at hv ⊢
  rcases hv with hh|⟨Q,hQ,hP,hs,hx,_⟩
  · exact Or.inl hh
  refine Or.inr ⟨Q,hQ,hP,hs,hx,paid.of_zero ?_⟩
  intro g _ _
  funext u
  change twistedPoint (vertex q) d m 0=0
  exact map_zero _

def Crowd (hm:m≠0) (hl:m≠1) (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (F₁ F₂:cutField χ→+*k₂) (s v:Γ (cutField χ)→ℕ) (B:Set (Γ (cutField χ)))
    (a:Address n h→Q.space k) (b:GI→Address n h) (u:G₂→Address n h)
    (γ:ZMod (2^(n+1))→G₂) (ζ:A₂) (f:G₂) (x:Unram.L) (Z:Points (m:C₂)→+C₂)
    (e L:ℕ):Prop:=
  ∃(hv:Wave e a) (hu:Hand u) (D₀:Board (m:k₂) u e),
    UnitRow m γ ζ Z f x h u (halfAddress n h) a e D₀ ∧
    ∃Y:Fin L→Tape (m:cutField χ) (Q.raised k),
      Function.Injective Y ∧ ∀l,∃hx:Strict (m:cutField χ) s v B F₂ (Q.raised k) e (Y l),
      (∃v₀ w,hx.atSite F₁=M.source a v₀ D₀+
        point (rotor (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) hv hu) w) ∧
      ∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i m a (Y l) c) 0 p' z'

theorem occupants {ι:Type} [Fintype ι] {L C₁ a₁:ℕ}
    (hd:d<0) (hχ:Cuts d χ) (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (ha:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (hp':r.Prime) (sm:Sample l ε m) (hB:divisors (Geometry.bad m) ⊆ S)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hz:∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)
    (ho:∀g,u g+t g=0) (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (hM:Marks Q (show (m:k₂)≠0 from place_ne_zero dyad hm) (show (m:k₂)≠1 from place_ne_one dyad hl) M a
      (fun j=>branchAt m b₀ (P (-j))) t e C₀ γ ζ f x Z z)
    {R:ι→Tape (m:cutField χ) (Q.raised k)}
    (hx:∀j,Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised k) e (R j))
    (q:ι→Fin (2^(e*a₁+C₁)))
    (hfee:∀j l,q j=q l→∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':Γ ℚ,
      p'∈S ∨ p'=r→Invoice (cutGroup χ) b e C (strand A i m a (R j-R l) c)
        (shiftedPair m b (orient m a₀ b₀ D)) p' z')
    (hk:0<k)
    (ht:Finite (ScalarKer ρ r S F₂))
    (hc:Nat.card (ScalarKer ρ r S F₂)≤2^((S.card+1)*2))
    (hi:Function.Injective R)
    (hsize:2^(e*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))*(L+1)*
      2^fixed_loss Q k S (m:cutField χ) C<Fintype.card ι):
    Crowd A M hm hl i F₁ F₂ s v (outside ρ r S) a b u γ ζ f x Z e L:=by
  obtain ⟨hv,hu,D₀,hD₀,φ,hφ⟩:=meter_rim A M hd hχ hm hl he hρ ha hF hbb hp' sm hB hS
    hb hw hz ho hr hD hp hM hx q hfee
  let E:Fin (2^(e*a₁+C₁))×Fin (2^(e*(Fintype.card (Q.Index k)-imageRank z)+C₀))≃
      Fin (2^(e*(a₁+(Fintype.card (Q.Index k)-imageRank z))+(C₁+C₀))):=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,←pow_add]
      congr 1
      ring)
  let key:=fun i=>E (q i,φ i)
  have hkey (l l':ι) (he:key l=key l'):q l=q l' ∧ φ l=φ l':=Prod.mk.inj (E.injective he)
  obtain ⟨key₀,j,hj,hin⟩:=many_charged (a:=C) (by exact_mod_cast hm) (by exact_mod_cast hl)
    hk ht hc hi hx key (L+1) (by rw [Fintype.card_fin]; exact hsize)
  let Y:=fun l:Fin L=>(2:ℕ)^C • (R (j l.castSucc)-R (j (Fin.last L)))
  refine ⟨hv,hu,D₀,hD₀,Y,?_,?_⟩
  · intro q₁ q₂ hq
    unfold Y at hq
    rw [smul_sub,smul_sub] at hq
    exact Fin.castSucc_injective _ (hin (sub_left_inj.mp hq))
  intro l
  let α:=j l.castSucc
  let β:=j (Fin.last L)
  obtain ⟨heq,heq'⟩:=hkey α β ((hj _).trans (hj _).symm)
  refine ⟨((hx α).difference (hx β)).times ((2:ℕ)^C),?_,?_⟩
  · rw [atSite_scaled]
    exact (hφ α β heq heq').1
  intro c q' hq' hn y
  change cleared _ _ _ (strand A i m a ((2:ℕ)^C • (R α-R β)) c) 0 q' y
  rw [strand_smul]
  exact (rim_invoice A he hρ hbb hp' sm hB hS hv hb hw hz hD hp
    ((hx α).difference (hx β)) c q' hn y (hfee α β heq c q' hn y)).discard

end ReciprocalSums.DescentCohomology.Braid
end

/-! Separate the precision-dependent ranks from all
fixed payments. This is uniform in the moving prime. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Pass.Lens
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.EllipticCurves.Horizontal Filter
open scoped Classical
variable {n:ℕ} {p:ArithmeticFiber n} (Q:Lens p) {k:ℕ}

theorem rate (C c b e a r D:ℕ) (h:a+r<D)
    (he:D+C+c+b+1≤e):
    (2:ℕ)^((e+1)*a+C)*(2^(e*r+c)+1)*2^b < 2^(e*D):=by
  have hn:(2:ℕ)^(e*r+c)+1≤2^(e*r+c+1):=by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add (le_refl _) (Nat.succ_le_of_lt (by positivity))
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hn))
  rw [←pow_add,←pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hk:=Nat.mul_le_mul_left e (show a+r+1≤D from h)
  rw [mul_add,mul_add,mul_one] at hk
  rw [add_mul,one_mul]
  omega

theorem rate_real (hk:0<k) (hp:Prime p)
    (φ:PowerSeries (Store n)→+*Q.space k)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (Q.raised k) g)
    (h0:∀f,φ f=0 ↔ (Q.test:PowerSeries (Store n))^k∣f)
    (Z:PowerSeries (Store n))
    (hz:algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) Z≠0)
    (C c b l y D:ℕ)
    (h:l+(y+multiplicity p (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n) Z))≤D):
    ∀ᶠ e:ℕ in atTop,
      (2:ℕ)^((e+1)*(2^n*(Q.test.natDegree*l)+(Fintype.card (Q.Index k)-imageRank (φ Z)))+C)*
      (2^(e*(2^n*(Q.test.natDegree*y))+c)+1)*2^b <
      2^(e*(2^n*(Q.test.natDegree*(D+1)))):=by
  have hr:=Q.signal_rank hp φ hφ h0 Z hz 0
  rw [pow_zero,one_mul] at hr
  have hw:=Nat.sub_le_sub_left hr (Fintype.card (Q.Index k))
  have ht:=hw.trans (Q.deficit_le k _)
  have hpos:0<2^n*Q.test.natDegree:=Nat.mul_pos (by positivity) Q.pos
  filter_upwards [eventually_ge_atTop (2^n*(Q.test.natDegree*(D+1))+C+c+b+1)] with e he
  refine rate _ _ _ _ _ _ _ ?_ he
  apply lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (le_refl _) ht) (le_refl _))
  rw [←mul_add,←mul_add,←mul_add,←mul_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

end ReciprocalSums.DescentCohomology.Pass.Lens
end
