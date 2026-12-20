import ReciprocalSums.Modularity.SurveyC
import ReciprocalSums.PrincipalSeries.Common

/-! The generators from the initial stripe retain the old true invoice
data and the ordinary dyadic test on a lower precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Weave
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing ReciprocalSums.Frobenius
open ReciprocalSums.DescentCohomology.Tame ReciprocalSums.OnePlace ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.WeilPairing.FixedOdd
open Finset MulAction Filter ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.WeilPairing.Unramified ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open scoped Classical Topology
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ} {n h d e r:ℕ} {π:ArithmeticFiber n} {Q:Lens π}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂}
    {s v:Γ (cutField χ)→ℕ} {S:Finset ℕ}
    {α:Address n h→Q.space d} {b:GI→Address n h} {u t:G₂→Address n h}
    {V:Type} [CommRing V] [Algebra O V] (T:V→+*Q.space d)
    (M:Dial (Q.Index d) (Q.space d))
    {hm:m≠0} {hl:m≠1}


def RootRows (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (hm:m≠0) (hl:m≠1) (F₁ F₂:cutField χ→+*k₂)
    (s v:Γ (cutField χ)→ℕ) (r:ℕ) (S:Finset ℕ) (b:GI→Address n h)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α) (hu:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand u) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0) :
    Set (cutGroup χ→V→+Geom m) :=
  {z|∃Z Z₀ Z₁:Tape (m:cutField χ) (Q.raised d),∃E B:ℕ,∃hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e Z,
    Z=(2:ℕ)^B • (Z₁-Z₀) ∧
    (∀c,∀q:ℕ,∀[Fact q.Prime],q≠2→∀y:GI,
      Braid.cleared (cutGroup χ) b E (Braid.strand A i m α Z₀ c) 0 q y) ∧
    (∀c,∀q:ℕ,∀[Fact q.Prime],q≠2→∀y:GI,
      Braid.cleared (cutGroup χ) b E (Braid.strand A i m α Z₁ c) 0 q y) ∧
    Dial.Quiet M (place_ne_zero dyad hm) (place_ne_one dyad hl) ha hu ht ho (hx.atSite F₁) ∧
    z=fun x:cutGroup χ=>reduceRow T (weft A i m Z) x.val}

theorem from_cluster {E E' b₁ L l₀:ℕ}
    {Y:Fin L→Tape (m:cutField χ) (Q.raised d)} {X:Fin (2^l₀+1)→Tape (m:cutField χ) (Q.raised d)} {p:Fin (2^l₀+1)→Fin L}
    (h:Braid.Cluster A M hm hl i F₁ F₂ s v (outside ρ r S) α b u E L Y)
    (hinj:Function.Injective (fun l=>(2:ℕ)^E' • X l))
    (hX:∀l,Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) (E'+1) (X l))
    (hd:∀l,X l=(2:ℕ)^b₁ • (Y (p l)-Y (p 0)))
    (he:e≤E'+1) (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α)
    (hu:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand u) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0) (l:Fin (2^l₀+1)) :
    (fun x:cutGroup χ=>reduceRow T (weft A i m ((2:ℕ)^(E'+1-e) • X l)) x.val) ∈
      RootRows A T M i hm hl F₁ F₂ s v r S b ha hu ht ho :=by
  let k:=E'+1-e
  have hz:Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e ((2:ℕ)^k • X l):=by
    apply ((hX l).times ((2:ℕ)^k)).cut_down
    rw [←mul_smul,←pow_add,show e+k=E'+1 by exact Nat.add_sub_of_le he]
    funext g
    apply AddMonoidHom.ext
    intro x
    exact (hX l).capped g x
  have hE:=h.precision hinj hd
  have ha':ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave (E'+1) α:=
    ⟨h.choose.origin,fun j k=>dvd_trans (pow_dvd_pow _ hE) (h.choose.shift j k)⟩
  have hQ:=h.quiet hinj hd ha' hu ht ho l (hX l)
  obtain ⟨_,_,_,hh⟩:=h
  refine ⟨_,Y (p 0),Y (p l),E,k+b₁,hz,?_,(hh (p 0)).choose_spec.2,(hh (p l)).choose_spec.2,?_,rfl⟩
  · rw [hd,pow_add,mul_smul]
  · refine Dial.Quiet.cut he (Dial.Quiet.times M _ _ hQ ((2:ℕ)^k)) ?_
    intro g v'
    refine (hz.atSite_apply F₁ g v').trans ?_
    simp only [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul] <;> rfl

open ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving

variable {a₀ b₂:GI} {J:Type} [Fintype J] {a:Address n h→V}
    {ζ:PadicAlgCl 2} {δ:Address n h} {X:Tape (m:cutField χ) (Q.raised d)}
    (N:Dial J V)

/-- Ordinary local data pass through the quotient without a second table
or a fresh isomorphism of the initial lattice. -/
theorem raised_at (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hal:Aligned i F₁ a₀)
    (hm:m≠0) (hl:m≠1)
    (ha:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e a) (hα:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Wave e α)
    (hT:∀j,T (a j)=α j) (hphase:∀g∈cutGroup χ,α (b g)=phase (Q.raised d) s v (A.pull g))
    (hs:Axis u δ ζ) (ht:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Hand t) (ho:∀g,u g+t g=0)
    (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e X)
    (hq:Dial.Quiet M (place_ne_zero dyad hm) (place_ne_one dyad hl) hα hs.toHand ht ho (hx.atSite F₁))
    (P:ℕ) :
    ∃X₀:G₂→ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Tangent V (m:k₂) e,
      ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (ReciprocalSums.EllipticCurves.Tower.Binary.Duo.rotor (place_ne_zero dyad hm) (place_ne_one dyad hl) ha hs.toHand) X₀ ∧
      (∀g w,restrictAt dyad a₀⁻¹ (P • reduceRow T (weft A i m X)) g w=(X₀ g w).val) ∧
      Dial.Quietly N (place_ne_zero dyad hm) (place_ne_one dyad hl) ha u δ ζ X₀ := by
  have hu:=Braid.at_one A hm hl he hal hα hx hphase hs.toHand hr
  have hOne:=Dial.carry_one (P:=T) (place_ne_zero dyad hm) (place_ne_one dyad hl)
      hT ha hα hs.toHand hu
  have hQ:=Dial.quiet_raise N M (place_ne_zero dyad hm) (place_ne_one dyad hl)
      hT ha hα hs.toHand ht ho hq
  refine ⟨_,Dial.ntimes _ _ hOne P,?_,Dial.quietly_of_quiet N _ _ ha hs ht ho (Dial.Quiet.times N _ _ hQ P)⟩
  intro g w
  change twistedPoint dyad a₀⁻¹ m ((P • reduceRow T (weft A i m X)) (twistedRes dyad a₀⁻¹ g) w)=_
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,reduce_at]
  exact congrArg ((P:ℕ) • ·) (weft_place A he hal hx g (T w))

theorem raised_zero (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hal:Aligned i F₂ b₂)
    (hx:Strict (m:cutField χ) s v (outside ρ r S) F₂ (Q.raised d) e X)
    (P:ℕ) (g:G₂) (w:V):
    restrictAt dyad b₂⁻¹ (P • reduceRow T (weft A i m X)) g w=0:=by
  change twistedPoint dyad b₂⁻¹ m ((P • reduceRow T (weft A i m X)) (twistedRes dyad b₂⁻¹ g) w)=_
  rw [Pi.smul_apply,AddMonoidHom.nsmul_apply,map_nsmul,reduce_at]
  exact (congrArg ((P:ℕ) • ·) (weft_zero A he hal hx g (T w))).trans (smul_zero _)

end ReciprocalSums.DescentCohomology.Weave
end
