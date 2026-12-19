import ReciprocalSums.GaloisActions.CrossGCross
import ReciprocalSums.GaloisActions.CrossGCharge
import ReciprocalSums.Cohomology.CrossMOdds
import ReciprocalSums.LevelStructures.CrossKDDiscount
import ReciprocalSums.PrincipalSeries.Release

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll roll_value height_congr roll_first roll_second)
open Radial (Tape Strict)
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open Triad.Geometry (qθ)
open ReciprocalSums.DescentCohomology.Braid (signed_to_cut prime_away roll_motion roll_actual roll_quiet)
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.DescentCohomology.Bank
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G₂" => Γ ℚ_[2]

theorem odd_low {C:ℕ} {J:Type} [Fintype J] (M:Dial J (Q.space k))
    {a₀ b₀:GI} {F₁ F₂:cutField χ→+*k₂}
    (ha₀:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hC:table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k) (e:ℕ)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hN:0<N) (hχ:Cuts (-(N:ℚ)) χ) (hθ:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ) :
    ∃w:ℕ,∀{r:ℕ},∀[hr:Fact r.Prime],w≤height r→¬r∣2→¬r∣N→
    ∀{ψ:cutGroup χ→*Digit (height r)} {g t:cutGroup χ},
      AbsoluteFrob r g.val → shave 3 (θ g)=Multiplicative.ofAdd 4 →
      AtInertia r t.val → Signed r t ψ →
    let b:=roll θ r ψ u n
    let a:=Q.unbeam u k (height r)
    Motion (cutGroup χ) b→∀ha:Wave e a,
    (∀g∈cutGroup χ,A.pull g∈outside ρ r S→b g=0)→
    ∀{s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))},
    (∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g))→
    ∀{P D:Address n (height r)→Geom α β},(∀j,(2:ℕ)^e • D j=P j) →
    (∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g)) →
    ∀{L:ℕ},OddRows A C hα hm hl a₀ b₀ D i F₂ s v B a b e L →
    ∃X:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised k),Function.Injective X ∧
      ∃hx:∀l,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (X l),
      (∀l c,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i α β a (X l) c) 0 p' z') ∧
      ∀{R J':Type} [CommRing R] [Algebra O R] [Fintype J']
       {M':Dial J' R} {a':Address n (height r)→R} {T:R→+*Q.space k} {δ:R}
       {Y:GI→Q.space k→+Geom α β},
      Function.Surjective T → Wave e a' → Weave.Thread (cutGroup χ) a (-b) e Y →
      ChargedLift χ M' a' T b e C D a₀ b₀ δ Y →
      ∀{s' t':G₂→Address n (height r)} (hu:Hand s') (ht:Hand t')
       (hopp:∀g,s' g+t' g=0),b ∘ twistedRes dyad a₀⁻¹=s' →
      ∀Y₀:G₂→Duo.Tangent (Q.space k) (α:k₂) (β:k₂) e,
      (∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) →
      ∀l x, neutral e ((Duo.Dial.pair M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha hu ht hopp).cup
        ((hx l).atSite F₁) (Duo.Dial.stages Y₀ x)):=by
  obtain ⟨w,hw⟩:=odd_cross A Q M sm hS hB hC hc hn hk e he hρ hχ hθ hα hm hl u
  refine ⟨w,?_⟩
  intro r hr hh ho hd ψ g t hg hv hti hs b a hb ha hz s v B hph P D hD hp L hrows
  obtain ⟨X,hin,hX⟩:=hrows
  let hx:=fun l=>(hX l).1
  refine ⟨X,hin,hx,fun l c q _ hq z=>(((hX l).2.2 c).1 q hq z).1,?_⟩
  intro R J' inst inst' inst'' M' a' T δ Y hT ha' hy hL s' t' hu ht hopp hr' Y₀ hY l x
  obtain ⟨z,rfl⟩:=hT x
  have hneg:-(N:ℚ)<0:=neg_lt_zero.mpr (Nat.cast_pos.mpr hN)
  have hpre:=weigh hy (T z)
  refine Weave.strict_connect A M hneg hχ hα hm hl he ha₀ hF ha (hx l) hb hph
    hu ht hopp hr' hpre ?_ (Duo.Dial.stages Y₀ (T z)) (fun g v=>hY g (T z*v))
  obtain ⟨X',hsx,hx',_⟩:=(hX l).2.1
  obtain ⟨W,hW,hf⟩:=hL.prepaid z
  exact hw hh ho hd hg hv hti hs hb ha hz hph (hx l) hsx hx'
    (oriented_thread hb hbb hD hp) (fun c q _ hq j=>(((hX l).2.2 c).1 q hq j).2)
    T hT hpre (fun v j=>(PadicInt.toZModPow e (M'.coeff (v*(z*δ*a' j)))).val)
    W hW (fun g hg h0 v=>by
      change b g = 0 at h0
      rw [hf g hg v,h0,neg_zero,ha'.origin,one_mul])

end ReciprocalSums.CrossPrime.Triad.Braid
end

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.Selmer (Γ Ω Quad Cuts)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.Braid (Motion subPlace roll roll_value height_congr roll_first roll_second)
open Radial (Tape Strict)
open ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open Triad.Geometry (qθ)
open ReciprocalSums.DescentCohomology.Braid (signed_to_cut prime_away roll_motion roll_actual roll_quiet)
open ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

open ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.DescentCohomology.Bank
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G₂" => Γ ℚ_[2]

open ReciprocalSums.DescentCohomology.First ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.DescentCohomology.Wire ReciprocalSums.DescentCohomology.Limit
variable {r₀:ℕ→ℕ} [∀j,Fact (r₀ j).Prime] {U₀:Ultrafilter ℕ}
    {θ':(cutField χ).fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {η:∀j,cutGroup χ→*Digit (height (r₀ j))}
    {δ₀:ℕ→cutGroup χ}

theorem odd_at {C:ℕ} {J:Type} [Fintype J] (M:Dial J (Q.space k))
    {a₀ b₀:GI} {F₁ F₂:cutField χ→+*k₂}
    (ha₀:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β) ⊆ S)
    (hC:table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hN:N.Prime) (hχ:Cuts (-(N:ℚ)) χ) (hθ₀:Visible (cutGroup χ) S θ)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (u:Oˣ)
    (hθ:Visible (cutField χ).fixingSubgroup S θ')
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ' y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ₀ j).val ∧
      shave 3 (θ (δ₀ j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ j y=η j z)
    (e:ℕ):
    ∀ᶠ j in U₀,
    let r:=r₀ j
    let b:=roll θ r (η j) u n
    let a:=Q.unbeam u k (height r)
    let s:=ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ' r)
    let v:=ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ)
    let B:=outside ρ r S
    Motion (cutGroup χ) b ∧
    (∀g∈cutGroup χ,a (b g)=ReciprocalSums.DescentCohomology.Radial.phase (Q.raised k) s v (A.pull g)) ∧
    ∀ha:Wave e a,
    ∀{P D:Address n (height r)→Geom α β},(∀j,(2:ℕ)^e • D j=P j) →
    (∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g)) →
    ∀{L:ℕ},OddRows A C hα hm hl a₀ b₀ D i F₂ s v B a b e L →
    ∃X:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised k),Function.Injective X ∧
      ∃hx:∀l,Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (X l),
      (∀l c,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
        cleared (cutGroup χ) b e (strand A i α β a (X l) c) 0 p' z') ∧
      ∀{R J':Type} [CommRing R] [Algebra O R] [Fintype J']
       {M':Dial J' R} {a':Address n (height r)→R} {T:R→+*Q.space k} {δ:R}
       {Y:GI→Q.space k→+Geom α β},
      Function.Surjective T → Wave e a' → Weave.Thread (cutGroup χ) a (-b) e Y →
      ChargedLift χ M' a' T b e C D a₀ b₀ δ Y →
      ∀{s' t':G₂→Address n (height r)} (hu:Hand s') (ht:Hand t')
       (hopp:∀g,s' g+t' g=0),b ∘ twistedRes dyad a₀⁻¹=s' →
      ∀Y₀:G₂→Duo.Tangent (Q.space k) (α:k₂) (β:k₂) e,
      (∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) →
      ∀l x, neutral e ((Duo.Dial.pair M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha hu ht hopp).cup
        ((hx l).atSite F₁) (Duo.Dial.stages Y₀ x)):=by
  obtain ⟨w,hw⟩:=odd_low A Q M ha₀ hF hbb sm hS hB hC hc hn hk e he hρ hN.pos hχ hθ₀ hα hm hl u
  filter_upwards [prime_away hN hS hr,hf,hj,hh.eventually (eventually_ge_atTop w),
    hh.eventually (eventually_ge_atTop (n+1))] with j hq hfr hchar hmin ht
  obtain ⟨⟨t,hE,htame⟩,hψ⟩:=hchar
  obtain ⟨t₀,ht₀,hs₀⟩:=signed_to_cut hE htame hψ
  have hb:=roll_motion hθ₀.1 hs₀.1 u ht
  have hw' :=roll_actual A ht' hψ u ht Q k
  refine ⟨hb,hw',fun ha=>?_⟩
  exact hw hmin hq.1 hq.2.1 hfr.1 hfr.2 ht₀ hs₀ hb ha
    (roll_quiet A hθ htame ht' hψ u n) hw'

end ReciprocalSums.CrossPrime.Triad.Braid
end
