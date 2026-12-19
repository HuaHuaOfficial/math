import ReciprocalSums.PrincipalSeries.Turn
import ReciprocalSums.LocalConditions.Crowd
import ReciprocalSums.Modularity.OddAtB


/-! The high Kummer tag acts on the low rows at the original dyadic place.
Only the single genuine low chart and the original high board are used. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.EllipticCurves.Center.Receiver.CM ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial ReciprocalSums.WeilPairing.Descent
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

open ReciprocalSums.DescentCohomology.First ReciprocalSums.DescentCohomology.Bank ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "O" => ℤ_[2]

theorem mint {L L' c c₁ l₁ l₂:ℕ} {R J:Type} [CommRing R] [Algebra O R] [Fintype J]
    {M':Dial J R} {a':Address n h→R} {T:R→+*Q.space k} {δ:O} {z':R}
    {α:ZMod (2^(n+1))→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U (n+1)}
    (hn:0<n) (sm:Sample l ε m)
    (hm:m≠0) (hl:m≠1)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,act m g (P j)=P (j+b g))
    (hs:Axis u (halfAddress n h) ζ)
    (mark:High.Mark ζ α γ) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (D₀:Board (m:k₂) u e) (hD₀:UnitRow m γ ζ Z f x h u (halfAddress n h) a e D₀)
    (hv:Wave e a) (hv':Wave e a') (hmid:a (halfAddress n h)= -1)
    (hT:Function.Surjective T) (hmap:∀j,T (a' j)=a j)
    (hδ:δ≠0)
    (hprice:M'.Priced (place_ne_zero dyad hm) (place_ne_one dyad hl)
      (fun g=> -u g) (fun j=>branchAt m b₀ (P (-j))) a' z' (n+1) e)
    (hTag:Tag R (Fintype.card J) (n+1) c₁ l₁ (algebraMap O R ((2:O)^C*δ)*z'))
    (hLow:Tag (Q.space k) (Fintype.card (Q.Index k)) (n+1) c l₂ 0)
    {Y:GI→Q.space k→+Geom m}
    (hy:Weave.Thread (cutGroup χ) a (-b) e Y)
    (hlift:ChargedLift χ M' a' T b e C D a₀ b₀ (algebraMap O R δ) Y)
    (X:Fin L→Tape (m:cutField χ) (Q.raised k))
    (hi:Function.Injective X)
    (hX:∀l,Strict (m:cutField χ) s v B F₂ (Q.raised k) e (X l))
    (ho:∀l,∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
      cleared (cutGroup χ) b e (strand A i m a (X l) c) 0 p' z')
    (hread:∀Y₀:G₂→Tangent (Q.space k) (m:k₂) e,
      (∀g x,Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) →
      ∀l x, neutral e ((M.pair (place_ne_zero dyad hm) (place_ne_one dyad hl) hv hs.toHand
       hs.toHand.minus (fun g=>add_neg_cancel (u g))).cup ((hX l).atSite F₁) (Dial.stages Y₀ x)))
    (hsize:L'*2^(e*(Fintype.card (Q.Index k)-imageRank z')+
        6*Fintype.card (Q.Index k)+c*Fintype.card (Q.Index k)+l₁*imageRank z')≤L) :
    Crowd A M hm hl i F₁ F₂ s v B a b u γ ζ f x Z e L':=by
  have h₀:=place_ne_zero dyad hm
  have h₁:=place_ne_one dyad hl
  have hopp:∀g,u g+(-u) g=0:=fun g=>add_neg_cancel _
  obtain ⟨E,hE,hE'⟩:=opposite_board he ha hbb hb hopp hr hD hp
  have ht:=hs.toHand.minus
  have hret:=return_inside he ha
  have hneg (g:G₂):b (twistedRes dyad a₀⁻¹ g)+(-u) g=0:=
    congrArg (fun y=>y+(-u) g) (congrFun hr g) |>.trans (hopp g)
  obtain ⟨Y₀,hY₀,hY⟩:=attach_at hret hneg hy M.b h₀ h₁ hv ht
  have hdesc:=hlift.descends hret hneg h₀ h₁ hv' ht E hE Y₀ hY
  have hscale:algebraMap O R ((2:O)^C*δ)=(2:R)^C*algebraMap O R δ:=by
    rw [map_mul,map_pow,map_ofNat]
  rw [←hscale] at hdesc
  have hOne:=fun l=>at_one A hm hl he ha hv (hX l) hw hs.toHand hr
  obtain ⟨φ,hφ⟩:=M'.discount M h₀ h₁ sm hv' hv hs ht hopp (hs.center_square mark hζ hn)
    (half_twice n _) hmid mark hζ hx hZ D₀ hD₀
    (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:O)≠0)) hδ)
    hmap hT hTag hLow E (hprice hv' ht E hE') hY₀ hdesc
    (fun l=>(hX l).atSite F₁) hOne (hread Y₀ hY)
  exact discount_crowd A M hm hl D₀ hD₀ hv hs.toHand X hi hX ho φ hφ
    (by positivity) hsize

end ReciprocalSums.DescentCohomology.Braid
end


/-! The quantifier order is H then k, then one fixed odd fee and one bound
on the ordinary-place interpolation, independently of e and j. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Braid
open ReciprocalSums.EllipticCurves.Center.Receiver.CM ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial ReciprocalSums.WeilPairing.Descent
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Center ReciprocalSums.WeilPairing
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Pass.Lens ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.EllipticCurves.Horizontal Finset
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius ReciprocalSums.OnePlace Filter
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Repair ReciprocalSums.EllipticCurves.Tower.Binary.Compass ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.WeilPairing.Descent MulAction
open scoped Classical Topology Pointwise ReciprocalSums.EllipticCurves.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {m ε:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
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

open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
theorem refunded {C H ν:ℕ}
    {a₀ b₀:GI} {F₁ F₂:cutField χ→+*k₂}
    (ha₀:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀)
    (sm:Sample K ε m) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad m) ⊆ S)
    (hC:table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k) (hH:0<H) (hkH:k≤H)
    (he:ReciprocalSums.RayClassGroups.Intertwines i ρ) (hρ:Function.Surjective ρ)
    (hN:N.Prime) (hχ:Cuts (-(N:ℚ)) χ) (hθ₀:Visible (cutGroup χ) S θ)
    (hm:m≠0) (hl:m≠1) (u:Oˣ)
    (hθ:Visible (cutField χ).fixingSubgroup S θ')
    (ht':∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→θ' y=θ z)
    (hr:Tendsto r₀ U₀ atTop) (hh:Tendsto (fun j=>height (r₀ j)) U₀ atTop)
    (hf:∀ᶠ j in U₀,AbsoluteFrob (r₀ j) (δ₀ j).val ∧
      shave 3 (θ (δ₀ j))=Multiplicative.ofAdd 4)
    (hj:∀ᶠ j in U₀,
      (∃a:(cutField χ).fixingSubgroup,
        ExactTame (cutField χ).fixingSubgroup (r₀ j) a ∧ Signed (r₀ j) a (φ j)) ∧
      ∀(y:(cutField χ).fixingSubgroup)(z:cutGroup χ),y.val=z.val→φ j y=η j z)
    {ζ:A₂} {α:ZMod (2^(n+1))→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U (n+1)} {γ:ZMod (2^(n+1))→G₂}
    {f:G₂} {x:ℕ→Unram.L} {Z:Points (m:C₂)→+C₂}
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mark:High.Mark ζ α γ)
    (hx:Compatible f x) (hZ:NormalLog (m:=m) Z)
    {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}
    (haxis:∀ᶠ j in U₀,Axis (realGauge hs b₀ θ (r₀ j) (η j) u n)
      (halfAddress n (height (r₀ j))) ζ)
    (V:∀j,Address n (height (r₀ j))→Geom (m:k₂))
    (z:Q.space H) (δ:O) (hδ:δ≠0)
    (hwidth:H*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree)+imageRank z)
    (hmin:(H-k)*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree))
    (hhigh:∀e:ℕ,∀ᶠ j in U₀,
      Wave e (Q.unbeam u H (height (r₀ j))) ∧
      (dial Q hH).Priced (place_ne_zero dyad hm) (place_ne_one dyad hl)
        (fun g=> -realGauge hs b₀ θ (r₀ j) (η j) u n g)
        (fun t=>V j (-t)) (Q.unbeam u H (height (r₀ j))) z (n+1) e)
    (hlow:∀e:ℕ,∀ᶠ j in U₀,
      let b:=roll θ (r₀ j) (η j) u n
      ∃P D:Address n (height (r₀ j))→Geom m,
        (∀t,(2:ℕ)^e • D t=P t) ∧
        (∀g∈cutGroup χ,∀t,act m g (P t)=P (t+b g)) ∧ V j=branchAt m b₀ ∘ P ∧
        ∃Y:GI→Q.space k→+Geom m,Weave.Thread (cutGroup χ) (Q.unbeam u k (height (r₀ j))) (-b) e Y ∧
          ChargedLift χ (dial Q hH) (Q.unbeam u H (height (r₀ j))) (Q.fall hkH)
            b e C D a₀ b₀ (algebraMap O (Q.space H) δ) Y)
    (hpaid:∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial Q hk) hm hl i F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ' (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (x (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(Q.test.natDegree*ν))+c)) ∧
      ∀P D:Address n (height (r₀ j))→Geom m,
        (∀t,(2:ℕ)^(e+1) • D t=P t) →
        (∀g∈cutGroup χ,∀t,act m g (P t)=P (t+roll θ (r₀ j) (η j) u n g)) →
        OddRows A C hm hl a₀ b₀ D i F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ' (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ))
          (outside ρ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
          (e+1) (2^(e*(2^n*(Q.test.natDegree*(2*ν)))+c))) :
    ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      Crowd A (dial Q hk) hm hl i F₁ F₂ (ReciprocalSums.DescentCohomology.Artin.project (qθ ρ θ' (r₀ j))) (ReciprocalSums.DescentCohomology.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (x (height (r₀ j))) Z (e+1)
        (2^(e*(ν*(2^n*Q.test.natDegree)+(H-k)*(2^n*Q.test.natDegree))+c)) := by
  let D:=2^n*Q.test.natDegree
  let δ' := (2:O)^C*δ
  obtain ⟨a,b,hTag⟩:=(dial Q hH).tag (n+1) (algebraMap O (Q.space H) δ'*z)
  obtain ⟨c₀,l₀,hLow⟩:=(dial Q hk).tag (n+1) 0
  have hcard:Fintype.card (Q.Index k)=k*D:=by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    unfold D
    ring
  let B₀ := 6*(k*D)+c₀*(k*D)+b*imageRank z
  intro c
  filter_upwards [hpaid (c+B₀+k*D)] with e hE
  filter_upwards [hE,haxis,hhigh (e+1),hlow (e+1),hj,
    odd_at A Q (dial Q hk) ha₀ hF hbb sm hS hB hC hc hn hk he hρ hN hχ hθ₀ hm hl u
      hθ ht' hr hh hf hj (e+1)] with j hJ hu hhi hlo hv ht
  obtain ⟨P,R,hR,hP,hV,Y,hy,hlift⟩:=hlo
  obtain ⟨⟨hw,_,D₀,hD₀,_⟩,hodd⟩:=hJ
  obtain ⟨hmov,hphase,hready⟩:=ht
  obtain ⟨X,hi,hX,ho,hread⟩:=hready hw hR hP (hodd P R hR hP)
  have hg:=roll_gauge he ha₀ hbb hs ht' hv.2 u n
  have hprice:=hhi.2
  rw [hV] at hprice
  refine mint A (dial Q hk) (by omega) sm hm hl he ha₀ hbb hmov hphase hg hR hP
    hu mark hζ (hx.2 _).1 hZ D₀ hD₀ hw hhi.1 (Q.unbeam_mid u k _)
    (Q.fall_surj hkH) (Q.fall_unbeam hkH u _) hδ hprice hTag hLow hy hlift X hi hX ho
    (hread (Q.fall_surj hkH) hhi.1 hy hlift hu.toHand hu.toHand.minus
      (fun _=>add_neg_cancel _) hg) ?_
  rw [hcard, show 2^n*(Q.test.natDegree*(2*ν))=2*(ν*D) by unfold D; ring,
    show ∀a:ℕ,a+6*(k*D)+c₀*(k*D)+b*imageRank z=a+B₀ from fun a=>by unfold B₀; omega]
  exact discount_card e c B₀ ν H k D (imageRank z) hkH hwidth hmin

end ReciprocalSums.DescentCohomology.Braid
end
