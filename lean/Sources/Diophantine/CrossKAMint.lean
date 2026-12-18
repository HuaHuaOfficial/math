import DotsCrossKDMeter
import DotsCrossKDDiscount
import DotsLoomMint
import DotsCrossMTurn
import DotsCrossMRowCrowd
import DotsCrossGOddAt

/-! The high Kummer tag acts on the low rows at the original dyadic place.
Only the single genuine low chart and the original high board are used. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Braid
open DotsCT.Braid
open DotsCurve.Center.Receiver.CM DotsCurve.Tower.Binary.Duo.Dial DotsWeil.Descent
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary DotsCurve.Tower.Binary.Port DotsCurve.Tower.Binary.Duo DotsCurve.Tower.Binary.Duo.Physical
open DotsCT.Pass DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo DotsCurve.Horizontal
open DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
open AstraRay AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob Filter
open DotsCT.Pass.Lens (Address)
open DotsWeil DotsCT.Tame
open DotsCurve.Center.Receiver DotsCT.Wire
open DotsCT.Geometry DotsCT.Repair DotsCurve.Center.Receiver
open DotsCT.Ink (I)
open scoped Classical Topology
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]

variable {χ:Quad ℚ} {α β d:ℚ} {h e n k C C₀:ℕ} {S:Finset ℕ} {r l:ℕ} {ε:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {F₁ F₂:cutField χ→+*k₂} {a₀ b₀:Γ ℚ}
    {p:ArithmeticFiber n} {Q:Lens p} {s v:Γ (cutField χ)→ℕ} {B:Set (Γ (cutField χ))}
    {a:Address n h→Q.space k} {b:Γ ℚ→Address n h}
    {P D:Address n h→DotsLift.CrossPrime.Triad.Geom α β} {u t:G₂→Address n h}
    (M:Dial (Q.Index k) (Q.space k))
    {γ:ZMod (2^(n+1))→G₂} {ζ:A₂} {f:G₂} {x:Unram.L}
    {Z:DotsLift.CrossPrime.Triad.Points (α:C₂) (β:C₂)→+C₂} {z:Q.space k}

open DotsCT.First DotsCT.Bank DotsCurve.Center.Receiver.CM.AxisPair
open scoped DotsCT.Bank
local notation "O" => ℤ_[2]

theorem mint {L L' c c₁ l₁ l₂:ℕ} {R J:Type} [CommRing R] [Algebra O R] [Fintype J]
    {M':Dial J R} {a':Address n h→R} {T:R→+*Q.space k} {δ:O} {z':R}
    {ξx:ZMod (2^(n+1))→DotsCurve.Center.Receiver.CM.Tate.U (n+1)}
    (hn:0<n) (sm:RadicalFrame α β)
    (hα:α≠0) (hm:β≠0) (hl:α≠β)
    (he:AstraRay.Intertwines i ρ) (ha:Aligned i F₁ a₀) (hbb:χ b₀=χ a₀)
    (hb:Motion (cutGroup χ) b)
    (hw:∀g∈cutGroup χ,a (b g)=phase (Q.raised k) s v (A.pull g))
    (hr:b ∘ twistedRes dyad a₀⁻¹=u)
    (hD:∀j,(2:ℕ)^e • D j=P j) (hp:∀g∈cutGroup χ,∀j,G5.CTSk.act (stable α β) g (P j)=P (j+b g))
    (hs:Axis u (halfAddress n h) ζ)
    (mark:DotsCT.LocalTwo.Unram.High.Mark ζ ξx γ) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:DotsLift.CrossPrime.Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (D₀:DotsLift.CrossPrime.Triad.Duo.Board (α:k₂) (β:k₂) u e) (hD₀:DotsLift.CrossPrime.Triad.Duo.UnitRow α β γ ζ Z f x h u (halfAddress n h) a e D₀)
    (hv:Wave e a) (hv':Wave e a') (hmid:a (halfAddress n h)= -1)
    (hT:Function.Surjective T) (hmap:∀j,T (a' j)=a j)
    (hδ:δ≠0)
    (hprice:DotsLift.CrossPrime.Triad.Duo.Dial.Priced M' (Rat.cast_ne_zero.mpr hα : (α:k₂)≠0) (Rat.cast_ne_zero.mpr hm : (β:k₂)≠0)
        (fun e : (α:k₂)=(β:k₂) => hl (Rat.cast_injective e))
      (fun g=> -u g) (fun j=>DotsLift.CrossPrime.Triad.branchAt α β b₀ (P (-j))) a' z' (n+1) e)
    (hTag:Tag R (Fintype.card J) (n+1) c₁ l₁ (algebraMap O R ((2:O)^C*δ)*z'))
    (hLow:Tag (Q.space k) (Fintype.card (Q.Index k)) (n+1) c l₂ 0)
    {Y:GI→Q.space k→+DotsLift.CrossPrime.Triad.Geom α β}
    (hy:DotsLift.CrossPrime.Triad.Weave.Thread (cutGroup χ) a (-b) e Y)
    (hlift:DotsLift.CrossPrime.Triad.Braid.ChargedLift χ M' a' T b e C D a₀ b₀ (algebraMap O R δ) Y)
    (X:Fin L→DotsLift.CrossPrime.Triad.Radial.Tape (α:cutField χ) (β:cutField χ) (Q.raised k))
    (hi:Function.Injective X)
    (hX:∀l,DotsLift.CrossPrime.Triad.Radial.Strict (α:cutField χ) (β:cutField χ) s v B F₂ (Q.raised k) e (X l))
    (ho:∀l,∀c:Q.space k,∀p':ℕ,∀[Fact p'.Prime],p'≠2→∀z':GI,
      DotsLift.CrossPrime.Triad.Braid.cleared (cutGroup χ) b e (DotsLift.CrossPrime.Triad.Braid.strand A i α β a (X l) c) 0 p' z')
    (hread:∀Y₀:G₂→DotsLift.CrossPrime.Triad.Duo.Tangent (Q.space k) (α:k₂) (β:k₂) e,
      (∀g x,DotsLift.CrossPrime.Triad.Weave.restrictAt dyad a₀⁻¹ Y g x=(Y₀ g x).val) →
      ∀l x, neutral e ((DotsLift.CrossPrime.Triad.Duo.Dial.pair M (Rat.cast_ne_zero.mpr hα : (α:k₂)≠0) (Rat.cast_ne_zero.mpr hm : (β:k₂)≠0)
        (fun e : (α:k₂)=(β:k₂) => hl (Rat.cast_injective e)) hv hs.toHand
       hs.toHand.minus (fun g=>add_neg_cancel (u g))).cup ((hX l).atSite F₁) (DotsLift.CrossPrime.Triad.Duo.Dial.stages Y₀ x)))
    (hsize:L'*2^(e*(Fintype.card (Q.Index k)-imageRank z')+
        6*Fintype.card (Q.Index k)+c*Fintype.card (Q.Index k)+l₁*imageRank z')≤L) :
    DotsLift.CrossPrime.Triad.Braid.Crowd A M hα hm hl i F₁ F₂ s v B a b u γ ζ f x Z e L':=by
  have hα' : (α:k₂)≠0 := Rat.cast_ne_zero.mpr hα
  have h₀ : (β:k₂)≠0 := Rat.cast_ne_zero.mpr hm
  have h₁ : (α:k₂)≠(β:k₂) := fun e=>hl (Rat.cast_injective e)
  have hopp:∀g,u g+(-u) g=0:=fun g=>add_neg_cancel _
  obtain ⟨E,hE,hE'⟩:=DotsLift.CrossPrime.Triad.Braid.opposite_board he ha hbb hb hopp hr hD hp
  have ht:=hs.toHand.minus
  have hret:=return_inside he ha
  have hneg (g:G₂):b (twistedRes dyad a₀⁻¹ g)+(-u) g=0:=
    congrArg (fun y=>y+(-u) g) (congrFun hr g) |>.trans (hopp g)
  obtain ⟨Y₀,hY₀,hY⟩:=DotsLift.CrossPrime.Triad.Braid.attach_at hret hneg hy M.b hα' h₀ h₁ hv ht
  have hdesc:=hlift.descends hret hneg hα' h₀ h₁ hv' ht E hE Y₀ hY
  have hscale:algebraMap O R ((2:O)^C*δ)=(2:R)^C*algebraMap O R δ:=by
    rw [map_mul,map_pow,map_ofNat]
  rw [←hscale] at hdesc
  have hOne:=fun l=>DotsLift.CrossPrime.Triad.Braid.at_one A hα hm hl he ha hv (hX l) hw hs.toHand hr
  obtain ⟨φ,hφ⟩:=DotsLift.CrossPrime.Triad.Duo.Dial.discount M' M hα' h₀ h₁ sm hv' hv hs ht hopp (hs.center_square mark hζ hn)
    (half_twice n _) hmid mark hζ hx hZ ss D₀ hD₀
    (mul_ne_zero (pow_ne_zero _ (by norm_num : (2:O)≠0)) hδ)
    hmap hT hTag hLow E (hprice hv' ht E hE') hY₀ hdesc
    (fun l=>(hX l).atSite F₁) hOne (hread Y₀ hY)
  exact DotsLift.CrossPrime.Triad.Braid.discount_crowd A M hα hm hl D₀ hD₀ hv hs.toHand X hi hX ho φ hφ
    (by positivity) hsize

#print axioms mint
end DotsLift.CrossPrime.Triad.Braid
end



/-! The quantifier order is H then k, then one fixed odd fee and one bound
on the ordinary-place interpolation, independently of e and j. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Braid
open DotsCT.Braid
open DotsCurve.Center.Receiver.CM DotsCurve.Tower.Binary.Duo.Dial DotsWeil.Descent
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open DotsCurve DotsCurve.Tower DotsCurve.Center DotsWeil
open DotsCurve.Tower.Binary.Port DotsCT.Tame AstraRay
open DotsCT.Pass DotsCT.Pass.Lens DotsCT.Movement DotsCT.Radial DotsCT.LocalTwo
open DotsCT.OddBound DotsCurve.Horizontal Finset
open AstraResidual AstraTame G5.AstraPrimary G5.AstraFrob G5.AstraOnePlace Filter
open DotsCT.Geometry DotsCT.Repair DotsCurve.Tower.Binary.Compass DotsCurve.Tower.Binary.Duo
open DotsCurve.Center.Receiver.CM.AxisPair DotsWeil.Descent MulAction
open scoped Classical Topology Pointwise DotsCurve.Center.System
local notation "k₂" => ℚ_[2]
local notation "O" => ℤ_[2]

variable {χ:Quad ℚ} {α β ε:ℚ} {e n k r K N:ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    (A:DotsCurve.Tower.Binary.Port.Anchor χ ρ) {p:ArithmeticFiber n} (Q:Lens p)
    {S:Finset ℕ} {d:GI} {θ:cutGroup χ→*G5.AstraOnePlace.Dyadic} {t:cutGroup χ}
    {ψ:cutGroup χ→*Digit (height r)} {q:ℕ} [Fact q.Prime]

open DotsCurve.Tower.Binary DotsCT.Bank
open scoped DotsCT.Bank
local notation "G₂" => Γ ℚ_[2]

open DotsCT.First DotsCurve.Center.Receiver DotsCT.Wire DotsCT.Limit
variable {r₀:ℕ→ℕ} [∀j,Fact (r₀ j).Prime] {U₀:Ultrafilter ℕ}
    {θ':(cutField χ).fixingSubgroup→*G5.AstraOnePlace.Dyadic}
    {φ:∀j,(cutField χ).fixingSubgroup→*Digit (height (r₀ j))}
    {η:∀j,cutGroup χ→*Digit (height (r₀ j))}
    {δ₀:ℕ→cutGroup χ}

open DotsCurve.Tower.Binary.Duo.Physical DotsCT.LocalTwo.Unram DotsCT.LocalTwo.Unram.Generator
local notation "A₂" => PadicAlgCl 2
local notation "C₂" => ℂ_[2]
theorem refunded {C H ν:ℕ}
    {a₀ b₀:GI} {F₁ F₂:cutField χ→+*k₂}
    (ha₀:Aligned i F₁ a₀) (hF:F₁≠F₂) (hbb:χ b₀=χ a₀) 
    (sm:RadicalFrame α β) (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (DotsLift.CrossPrime.Triad.Geometry.bad α β) ⊆ S)
    (hC:DotsLift.CrossPrime.Triad.Braid.table_floor χ sm hS≤C) (hc:1≤C)
    (hn:3≤n) (hk:0<k) (hH:0<H) (hkH:k≤H)
    (he:AstraRay.Intertwines i ρ) (hρ:Function.Surjective ρ)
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
    {ζ:A₂} {ξx:ZMod (2^(n+1))→DotsCurve.Center.Receiver.CM.Tate.U (n+1)} {γ:ZMod (2^(n+1))→G₂}
    {f:G₂} {x:ℕ→Unram.L} {Z:DotsLift.CrossPrime.Triad.Points (α:C₂) (β:C₂)→+C₂}
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (mark:DotsCT.LocalTwo.Unram.High.Mark ζ ξx γ)
    (hx:Compatible f x) (hZ:DotsLift.CrossPrime.Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    {hs:DotsCT.LocalTwo.Splits χ}
    (haxis:∀ᶠ j in U₀,Axis (realGauge hs b₀ θ (r₀ j) (η j) u n)
      (halfAddress n (height (r₀ j))) ζ)
    (V:∀j,Address n (height (r₀ j))→DotsLift.CrossPrime.Triad.Geom (α:k₂) (β:k₂))
    (z:Q.space H) (δ:O) (hδ:δ≠0)
    (hwidth:H*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree)+imageRank z)
    (hmin:(H-k)*(2^n*Q.test.natDegree)≤ν*(2^n*Q.test.natDegree))
    (hhigh:∀e:ℕ,∀ᶠ j in U₀,
      Wave e (Q.unbeam u H (height (r₀ j))) ∧
      DotsLift.CrossPrime.Triad.Duo.Dial.Priced (dial Q hH) (Rat.cast_ne_zero.mpr hα : (α:k₂)≠0) (Rat.cast_ne_zero.mpr hm : (β:k₂)≠0)
        (fun e : (α:k₂)=(β:k₂) => hl (Rat.cast_injective e))
        (fun g=> -realGauge hs b₀ θ (r₀ j) (η j) u n g)
        (fun t=>V j (-t)) (Q.unbeam u H (height (r₀ j))) z (n+1) e)
    (hlow:∀e:ℕ,∀ᶠ j in U₀,
      let b:=roll θ (r₀ j) (η j) u n
      ∃P D:Address n (height (r₀ j))→DotsLift.CrossPrime.Triad.Geom α β,
        (∀t,(2:ℕ)^e • D t=P t) ∧
        (∀g∈cutGroup χ,∀t,G5.CTSk.act (stable α β) g (P t)=P (t+b g)) ∧ V j=DotsLift.CrossPrime.Triad.branchAt α β b₀ ∘ P ∧
        ∃Y:GI→Q.space k→+DotsLift.CrossPrime.Triad.Geom α β,DotsLift.CrossPrime.Triad.Weave.Thread (cutGroup χ) (Q.unbeam u k (height (r₀ j))) (-b) e Y ∧
          DotsLift.CrossPrime.Triad.Braid.ChargedLift χ (dial Q hH) (Q.unbeam u H (height (r₀ j))) (Q.fall hkH)
            b e C D a₀ b₀ (algebraMap O (Q.space H) δ) Y)
    (hpaid:∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      DotsLift.CrossPrime.Triad.Braid.Crowd A (dial Q hk) hα hm hl i F₁ F₂ (DotsCT.Artin.project (qθ ρ θ' (r₀ j))) (DotsCT.Artin.project ((φ j).comp ρ))
        (outside ρ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
        (realGauge hs b₀ θ (r₀ j) (η j) u n) γ ζ f (x (height (r₀ j))) Z (e+1)
        (2^(e*(2^n*(Q.test.natDegree*ν))+c)) ∧
      ∀P D:Address n (height (r₀ j))→DotsLift.CrossPrime.Triad.Geom α β,
        (∀t,(2:ℕ)^(e+1) • D t=P t) →
        (∀g∈cutGroup χ,∀t,G5.CTSk.act (stable α β) g (P t)=P (t+roll θ (r₀ j) (η j) u n g)) →
        DotsLift.CrossPrime.Triad.Braid.OddRows A C hα hm hl a₀ b₀ D i F₂ (DotsCT.Artin.project (qθ ρ θ' (r₀ j))) (DotsCT.Artin.project ((φ j).comp ρ))
          (outside ρ (r₀ j) S) (Q.unbeam u k (height (r₀ j))) (roll θ (r₀ j) (η j) u n)
          (e+1) (2^(e*(2^n*(Q.test.natDegree*(2*ν)))+c))) :
    ∀c:ℕ,∀ᶠ e:ℕ in atTop,∀ᶠ j in U₀,
      DotsLift.CrossPrime.Triad.Braid.Crowd A (dial Q hk) hα hm hl i F₁ F₂ (DotsCT.Artin.project (qθ ρ θ' (r₀ j))) (DotsCT.Artin.project ((φ j).comp ρ))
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
    DotsLift.CrossPrime.Triad.Braid.odd_at A Q (dial Q hk) ha₀ hF hbb sm hS hB hC hc hn hk he hρ hN hχ hθ₀ hα hm hl u
      hθ ht' hr hh hf hj (e+1)] with j hJ hu hhi hlo hv ht
  obtain ⟨P,R,hR,hP,hV,Y,hy,hlift⟩:=hlo
  obtain ⟨⟨hw,_,D₀,hD₀,_⟩,hodd⟩:=hJ
  obtain ⟨hmov,hphase,hready⟩:=ht
  obtain ⟨X,hi,hX,ho,hread⟩:=hready hw hR hP (hodd P R hR hP)
  have hg:=roll_gauge he ha₀ hbb hs ht' hv.2 u n
  have hprice:=hhi.2
  rw [hV] at hprice
  refine mint A (dial Q hk) (by omega) sm hα hm hl he ha₀ hbb hmov hphase hg hR hP
    hu mark hζ (hx.2 _).1 hZ ss D₀ hD₀ hw hhi.1 (Q.unbeam_mid u k _)
    (Q.fall_surj hkH) (Q.fall_unbeam hkH u _) hδ hprice hTag hLow hy hlift X hi hX ho
    (hread (Q.fall_surj hkH) hhi.1 hy hlift hu.toHand hu.toHand.minus
      (fun _=>add_neg_cancel _) hg) ?_
  rw [hcard, show 2^n*(Q.test.natDegree*(2*ν))=2*(ν*D) by unfold D; ring,
    show ∀a:ℕ,a+6*(k*D)+c₀*(k*D)+b*imageRank z=a+B₀ from fun a=>by unfold B₀; omega]
  exact discount_card e c B₀ ν H k D (imageRank z) hkH hwidth hmin

#print axioms refunded
end DotsLift.CrossPrime.Triad.Braid
end
