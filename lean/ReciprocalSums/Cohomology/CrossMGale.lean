import ReciprocalSums.ModularForms.CrossHEuler
import ReciprocalSums.ModularForms.CrossHTrack
import ReciprocalSums.ModularForms.CrossHSail

/-! One table of opposed old-place labels on both sides of the level change. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed height)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
namespace Pulse
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

open CM.AxisPair.Pulse (oldTooth trimAt opposite_tooth admissible_move)
open CM.AxisPair.Hinge (straight OpenAt scaledOdd)
open CM.AxisPair (twig)
open CM.AxisPair.PrincipalTest (Hits)
open scoped Pointwise
variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {α β δ:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom α β→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→ReciprocalSums.DescentCohomology.Ink.I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (α:K₂) (β:K₂)→+K₂}
    {F:Sheet O} {c:ReciprocalSums.DescentCohomology.Ink.I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→O}
    {Y₀:∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)} {W₀:ℕ→Sheet O}
variable {J₀:Type} {sm:RadicalFrame α β} {c₀':Oˣ}

variable {S:Finset ℕ} {f g:cutGroup χ}
    {φ:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}
    {M M':Model} {D₀:ComplexFrame α β} {c₁:ℂ} {euler:ℕ→ℤ}
    {hd:1<d} {hN:1<N}

theorem Sail.charge_at (pk:Packet α β)
    {P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape}
    (hP:Sail sm hs b₀ X J ιc π₀ z D u θ r₀ E₀ η Y₀ U₀ Z n c₀' P)
    (hD:Dialed χ b₀ θ u c₀')
    (hr:Tendsto r₀ U₀ atTop) (hw:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hNd:N=d^2) (hb:Allow d euler) (h2:2∣d)
    (hp:D₀.Param M hd (trim euler [2]) c₁) (hc:OpenAt M d p)
    (hm':D₀.Param M' hN (trim euler [2]) c₁) (hc':ClearAt M' N p)
    (hu':D₀.Param J hN 0 (scaledOdd d c₁)) (hu'':ClearAt J N p)
    (f g:ℕ→cutGroup χ)
    (hv:∀q∈tame d,∀k:ℕ,0<k→¬q∣k→Hits ιc X.o k (g q) (twig X.πN q))
    (hf:∀ᶠ i in U₀,∀u:Oˣ,∀n:ℕ,∀q,trimAt u θ (η i) n (f q)= -trimAt u θ (η i) n (g q))
    (hcost:CorrectAt α β (tame d) euler) :
    Continuous θ → (∀ᶠ i in U₀,Odd (r₀ i)) →
    ∃(Y':∀i,ReciprocalSums.DescentCohomology.Ink.I (height (r₀ i))→Geom (α:k₂) (β:k₂)) (P':ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.DescentCohomology.Ink.Tape),
      Sail sm hs b₀ X M' ιc π₀ z D u θ r₀ E₀ η Y' U₀ Z n c₀' P' ∧
      Charged α β (tame d) θ η U₀ f g n P P':=by
  intro hC hodd
  obtain ⟨Y',P',hP',hread⟩:=hP.fresh (l:=(tame d).toList) (δ:=straight euler) (v₀:=f) (g:=g)
    pk hC hD hodd hw M' (hf.mono fun _ hi=>hi u n) (by
    filter_upwards [hr.eventually (eventually_gt_atTop N)] with i hi P R hrep j
    have hk:=(Fact.out : (r₀ i).Prime)
    have hcop:(r₀ i).Coprime N:=
      hk.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hi)
    refine Hinge.deep_tracks X.S ho hχ (sm.pos.trans sm.lt).ne' sm.pos.ne' sm.lt.ne' hNd hb h2 hp hc hm' hc' hu' hu''
      ιc (D (n+1)) R P hcop g ?_ j
    intro q hq
    exact hv q hq _ (mul_pos (by positivity) hk.pos) (admissible_move hNd hq hk hi _))
  refine ⟨Y',P',hP',?_⟩
  intro hprime h₂
  have hpos:=hread h₂
  have hneg:=common_reverse h₂ (tame d).toList (straight euler)
    (oldTooth θ η U₀ n ∘ g) (oldTooth θ η U₀ n ∘ f) (by
      intro q hq
      have he:oldTooth θ η U₀ n (f q)= -oldTooth θ η U₀ n (g q):=
        opposite_tooth hw (hf.mono fun _ hi=>hi 1 n q)
      exact neg_eq_iff_eq_neg.mp he.symm) hpos
  have hu:IsUnit (2:Fiber O n):=by
    have h₂':IsUnit (ReciprocalSums.DescentCohomology.Ink.live h₂ n 2):=by
      rw [ReciprocalSums.DescentCohomology.Ink.live,RingHom.comp_apply,map_ofNat]
      exact IsLocalization.Away.algebraMap_isUnit _
    rwa [map_ofNat] at h₂'
  constructor
  · rw [hpos]
    exact ((ledger_assoc (θ:=θ) (η:=η) (U₀:=U₀) hcost h₂ n f).trans
      (associated_mul_unit_right _ _ hu)).mul_right _
  · rw [hneg]
    exact ((ledger_assoc (θ:=θ) (η:=η) (U₀:=U₀) hcost h₂ n g).trans
      (associated_mul_unit_right _ _ hu)).mul_right _

end Pulse
end ReciprocalSums.CrossPrime.Triad

end
