import ReciprocalSums.GaloisActions.CrossGSurvey
import ReciprocalSums.DescentConditions.CrossDWeft
import ReciprocalSums.LevelStructures.CrossKDCommon
import ReciprocalSums.Cohomology.CrossMWash
import ReciprocalSums.ModularForms.CrossHConnect
import ReciprocalSums.ModularForms.CrossHStripe

/-! The generators from the initial stripe retain the old true invoice
data and the ordinary dyadic test on a lower precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Weave
open ReciprocalSums.Selmer (Γ Ω Quad)
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction Filter ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open Radial (Strict Tape)
open ReciprocalSums.DescentCohomology.Radial (phase)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.WeilPairing.Unramified ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {n h d e r:ℕ} {π:ArithmeticFiber n} {Q:Lens π}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂}
    {s v:Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {α₀:Address n h→Q.space d} {b:GI→Address n h} {u t:G₂→Address n h}
    {V:Type} [CommRing V] [Algebra O V] (T:V→+*Q.space d)
    (M:Dial (Q.Index d) (Q.space d))
    {hα:α≠0} {hm:β≠0} {hl:α≠β}


def RootRows (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (F₁ F₂:cutField χ→+*k₂)
    (s v:Γ (cutField χ)→ℕ) (r:ℕ) (S:Finset ℕ) (b:GI→Address n h)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀) (hu:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand u) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0) :
    Set (cutGroup χ→V→+Geom α β) :=
  {z|∃Z Z₀ Z₁:Tape (α:cutField χ) (β:cutField χ) (Q.raised d),∃E B:ℕ,∃hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e Z,
    Z=(2:ℕ)^B • (Z₁-Z₀) ∧
    (∀c,∀q:ℕ,∀[Fact q.Prime],q≠2→∀y:GI,
      Braid.cleared (cutGroup χ) b E (Braid.strand A i α β α₀ Z₀ c) 0 q y) ∧
    (∀c,∀q:ℕ,∀[Fact q.Prime],q≠2→∀y:GI,
      Braid.cleared (cutGroup χ) b E (Braid.strand A i α β α₀ Z₁ c) 0 q y) ∧
    Triad.Duo.Dial.Quiet M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha hu ht ho (hx.atSite F₁) ∧
    z=fun x:cutGroup χ=>reduceRow T (weft A i α β Z) x.val}

theorem from_cluster {E E' b₁ L l₀:ℕ}
    {Y:Fin L→Tape (α:cutField χ) (β:cutField χ) (Q.raised d)} {X:Fin (2^l₀+1)→Tape (α:cutField χ) (β:cutField χ) (Q.raised d)} {p:Fin (2^l₀+1)→Fin L}
    (h:Braid.Cluster A M hα hm hl i F₁ F₂ s v (outside ρ r S) α₀ b u E L Y)
    (hinj:Function.Injective (fun l=>(2:ℕ)^E' • X l))
    (hX:∀l,Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) (E'+1) (X l))
    (hd:∀l,X l=(2:ℕ)^b₁ • (Y (p l)-Y (p 0)))
    (he:e≤E'+1) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀)
    (hu:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand u) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0) (l:Fin (2^l₀+1)) :
    (fun x:cutGroup χ=>reduceRow T (weft A i α β ((2:ℕ)^(E'+1-e) • X l)) x.val) ∈
      RootRows A T M i hα hm hl F₁ F₂ s v r S b ha hu ht ho :=by
  let k:=E'+1-e
  have hz:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e ((2:ℕ)^k • X l):=by
    apply ((hX l).times ((2:ℕ)^k)).cut_down
    rw [←mul_smul,←pow_add,show e+k=E'+1 by exact Nat.add_sub_of_le he]
    funext g
    apply AddMonoidHom.ext
    intro x
    exact (hX l).capped g x
  have hE:=h.precision hinj hd
  have ha':ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (E'+1) α₀:=
    ⟨h.choose.origin,fun j k=>dvd_trans (pow_dvd_pow _ hE) (h.choose.shift j k)⟩
  have hQ:=h.quiet hinj hd ha' hu ht ho l (hX l)
  obtain ⟨_,_,_,hh⟩:=h
  refine ⟨_,Y (p 0),Y (p l),E,k+b₁,hz,?_,(hh (p 0)).choose_spec.2,(hh (p l)).choose_spec.2,?_,rfl⟩
  · rw [hd,pow_add,mul_smul]
  · refine Triad.Duo.Dial.Quiet.cut he (Triad.Duo.Dial.Quiet.times M _ _ _ hQ ((2:ℕ)^k)) ?_
    intro g v'
    refine (hz.atSite_apply F₁ g v').trans ?_
    simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul] <;> rfl

open ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving

variable {a₀ b₂:GI} {J:Type} [Fintype J] {a:Address n h→V}
    {ζ:PadicAlgCl 2} {δ:Address n h} {X:Tape (α:cutField χ) (β:cutField χ) (Q.raised d)}
    (N:Dial J V)

/-- Ordinary local data pass through the quotient without a second table
or a fresh isomorphism of the initial lattice. -/
theorem raised_at (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hal:Aligned i F₁ a₀)
    (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (hα₀:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α₀)
    (hT:∀j,T (a j)=α₀ j) (hphase:∀g∈cutGroup χ,α₀ (b g)=phase (Q.raised d) s v (A.pull g))
    (hs:Axis u δ ζ) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0)
    (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e X)
    (hq:Triad.Duo.Dial.Quiet M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) hα₀ hs.toHand ht ho (hx.atSite F₁))
    (P:ℕ) :
    ∃X₀:G₂→Triad.Duo.Tangent V (α:k₂) (β:k₂) e,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (Triad.Duo.rotor (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha hs.toHand) X₀ ∧
      (∀g w,restrictAt dyad a₀⁻¹ (P • reduceRow T (weft A i α β X)) g w=(X₀ g w).val) ∧
      Triad.Duo.Dial.Quietly N (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha u δ ζ X₀ := by
  have hu:=Braid.at_one A hα hm hl he hal hα₀ hx hphase hs.toHand hr
  have hOne:=Triad.Duo.Dial.carry_one (P:=T) (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl)
      hT ha hα₀ hs.toHand hu
  have hQ:=Triad.Duo.Dial.quiet_raise N M (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl)
      hT ha hα₀ hs.toHand ht ho hq
  refine ⟨_,Triad.Duo.Dial.ntimes _ _ _ hOne P,?_,Triad.Duo.Dial.quietly_of_quiet N _ _ _ ha hs ht ho (Triad.Duo.Dial.Quiet.times N _ _ _ hQ P)⟩
  intro g w
  change Triad.place α β dyad a₀⁻¹ ((P • reduceRow T (weft A i α β X)) (twistedRes dyad a₀⁻¹ g) w)=_
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,reduce_at]
  exact congrArg ((P:ℕ) • ·) (weft_place A he hal hx g (T w))

theorem raised_zero (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hal:Aligned i F₂ b₂)
    (hx:Strict (α:cutField χ) (β:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e X)
    (P:ℕ) (g:G₂) (w:V):
    restrictAt dyad b₂⁻¹ (P • reduceRow T (weft A i α β X)) g w=0:=by
  change Triad.place α β dyad b₂⁻¹ ((P • reduceRow T (weft A i α β X)) (twistedRes dyad b₂⁻¹ g) w)=_
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,reduce_at]
  exact (congrArg ((P:ℕ) • ·) (weft_zero A he hal hx g (T w))).trans (Braid.nat_zero _)

end ReciprocalSums.CrossPrime.Triad.Weave
end
