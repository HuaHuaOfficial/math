import ReciprocalSums.LevelStructures.CrossKDCommon
import ReciprocalSums.GaloisActions.CrossGODSheet
import ReciprocalSums.Cohomology.CrossMRowGather
import ReciprocalSums.Cohomology.CrossMLineage
import ReciprocalSums.Cohomology.CrossMTurn
import ReciprocalSums.Cohomology.CrossMRowAgainst

/-! Direct local comparison of a normalized row from an actual
descent. Opposite rows use a conjugate embedding; their addresses,
multiplicities and integral corrections are never changed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.CrossPrime.Triad.Braid
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.DescentCohomology.Braid (Motion roll Reflects)
open ReciprocalSums.WeilPairing ReciprocalSums.WeilPairing.Descent ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary
open ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.DescentCohomology.Bank
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Radial ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.Primary ReciprocalSums.Frobenius Filter ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Shore
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {α β:ℚ} {I J R W:Type} [AddCommGroup I] [Fintype I] [Fintype J]
    [CommRing R] [Algebra O R] [CommRing W] [Algebra O W]
    {e C:ℕ} {b:Γ ℚ→I} {s:G₂→I} {a:I→R} {a':I→W}
    {a₀ b₀ b₂:Γ ℚ} {D:I→Geom α β}
    {T:R→+*W} {M:Dial J R}
open ReciprocalSums.TateModule ReciprocalSums.EllipticCurves.Tower.Binary.Compass
open ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.EllipticCurves.Center.Receiver.CM
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial
local notation "AA₂" => PadicAlgCl 2

variable {J':Type} [Fintype J'] (N:Dial J' W)
    {ζ:AA₂} {r:I} {c:R} {Y:GI→W→+Geom α β} {z:GI→I→Geom α β}
    {U:Axes (Geom α β)} {τ:GI} {P Q:I→Geom α β}

theorem Measured.quietly (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:∀g,b (twistedRes dyad a₀⁻¹ g)=s g)
    (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂)) (ha:Wave e a) (ha':Wave e a') (hs:Axis s r ζ)
    (hT:∀j,T (a j)=a' j) (ht:Function.Surjective T)
    (Y₀:G₂→Triad.Duo.Tangent W (α:k₂) (β:k₂) e)
    (hY:∀g v,Weave.restrictAt dyad a₀⁻¹ Y g v=(Y₀ g v).val) :
    Triad.Duo.Dial.Quietly N hα hm hl ha' s r ζ Y₀:=by
  let L:Set G₂:={g|g∈ReciprocalSums.DescentCohomology.LocalTwo.Unram.inertia ∧ g ζ=ζ}
  have hf (g:G₂) (hL:g∈L) : (-b) (twistedRes dyad a₀⁻¹ g)=0 ∧
      ∀j,G5.CTSk.act (stable α β) (twistedRes dyad a₀⁻¹ g) (P j)=P j:= by
    refine ⟨?_,hp a₀ g hL.1 hL.2 (hret g)⟩
    erw [Pi.neg_apply,hr g,hs.fixed _ hL.1 hL.2,neg_zero]
  obtain ⟨B,hB,hB',φ,D,hφ,hfix,hD⟩:=OddDeck.sheet d hb.backwards hz a₀ hret L hf
  let q:=twistedRes dyad a₀⁻¹
  let Z':Geom α β→+Geom (α:k₂) (β:k₂):=Triad.place α β dyad a₀⁻¹
  have hcap (g:G₂) (j:I):(2:ℕ)^e • Z' (z (q g) j)=0:=by
    rw [←map_nsmul,hz.thread.apt _ (hret g),map_zero]
  let F (g:G₂) (j:I):Triad.OddBound.Vect (α:k₂) (β:k₂) e:=⟨Z' (z (q g) j),hcap g j⟩
  have hF (g f:G₂) (j:I): (F (g*f) j).val = (F g j).val +
        G5.CTSk.act (stable (α:k₂) (β:k₂)) g (F f (j-s g)).val:=by
    change Z' (z (q (g*f)) j)=Z' (z (q g) j)+G5.CTSk.act (stable (α:k₂) (β:k₂)) g (Z' (z (q f) (j-s g)))
    have hq:b (q g)=s g:=hr g
    erw [map_mul q g f,hz.thread.law _ (hret g) _ (hret f),Pi.neg_apply,hq,
      ←sub_eq_add_neg,map_add,add_comm]
    exact congrArg (Z' (z (q g) j)+·) (Triad.place_act dyad a₀⁻¹ g (z (q f) (j-s g)))
  obtain ⟨w,hw,he⟩:=h
  let w' := Z'.comp w
  have hw' (v:R):(2:ℕ)^e • w' v=0:=by
    change (2:ℕ)^e • Z' (w v)=0
    rw [←map_nsmul,hw,map_zero]
  let y:Triad.Duo.Tangent R (α:k₂) (β:k₂) e:=AddMonoidHom.mk' (fun v=>⟨w' v,hw' v⟩)
    (fun x y=>Subtype.ext (map_add w' x y))
  apply Triad.Duo.Dial.quietly_of_ledger M N hα hm hl ha ha' hs.toHand hT ht hφ
    (fun g hg hh=>hfix g ⟨hg,hh⟩) F hF D hD (c:=c) (w:=y)
  funext g
  apply AddMonoidHom.ext
  intro v
  apply Subtype.ext
  change (Y₀ g (T v)).val = (Triad.Duo.Dial.contracted M a c F g v).val -
    (G5.CTSk.act (stable (α:k₂) (β:k₂)) g (w' (a (s g)*v))-w' v)
  have hv:(Y₀ g (T v)).val=Z' (Y (q g) (T v)):=(hY g (T v)).symm
  have hh:=he ⟨q g,hret g⟩ v
  change Y (q g) (T v)=_ at hh
  have htw:Z' (G5.CTSk.act (stable α β) (q g) (w (a (s g)*v)))=G5.CTSk.act (stable (α:k₂) (β:k₂)) g (w' (a (s g)*v)):=
    Triad.place_act dyad a₀⁻¹ g _
  have hq:b (⟨q g,hret g⟩:cutGroup χ).val=s g:=hr g
  rw [hv,hh,hq,map_sub,map_sub,htw,Triad.Duo.Dial.contracted_value,map_sum]
  simp only [map_nsmul]
  rfl

theorem Measured.reversed {γ:GI}
    (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b) (hanti:Reflects χ b)
    (hγ:γ∉cutGroup χ)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:b ∘ twistedRes dyad a₀⁻¹=s)
    (hα:(α:k₂)≠0) (hm:(β:k₂)≠0) (hl:(α:k₂)≠(β:k₂)) (ha:Wave e a) (ha':Wave e a') (hs:Axis s r ζ)
    (hmid:r+r=0) (hT:∀j,T (a j)=a' j) (ht:Function.Surjective T)
    (Y₀:G₂→Triad.Duo.Tangent W (α:k₂) (β:k₂) e)
    (hY:∀g v,Weave.restrictAt dyad a₀⁻¹ (Weave.against γ Y) g v=(Y₀ g v).val) :
    Triad.Duo.Dial.Quietly N hα hm hl ha' (-s) r ζ Y₀:=by
  let u:=a₀*γ⁻¹
  have htwin (g:G₂):twistedRes dyad u⁻¹ g=γ*twistedRes dyad a₀⁻¹ g*γ⁻¹:=by
    change u⁻¹ * resGal (placeMap dyad) g * (u⁻¹)⁻¹ =
      γ*(a₀⁻¹*resGal (placeMap dyad) g*(a₀⁻¹)⁻¹)*γ⁻¹
    unfold u
    group
  have hh (g:G₂):twistedRes dyad u⁻¹ g∈cutGroup χ:=by
    rw [htwin]
    change χ _=1
    rw [map_mul,map_mul,map_inv,show χ (twistedRes dyad a₀⁻¹ g)=1 from hret g,
      mul_one,mul_inv_cancel]
  have hrot (g:G₂):b (twistedRes dyad u⁻¹ g)=(-s) g:=by
    rw [htwin g,hanti _ hγ _ (hret g),Pi.neg_apply,show b (twistedRes dyad a₀⁻¹ g)=s g from congrFun hr g]
  apply h.quietly N d hb hz hp hh hrot hα hm hl ha ha' (hs.minus hmid) hT ht Y₀
  intro g v
  rw [←hY]
  change Triad.place α β dyad u⁻¹ (Y (twistedRes dyad u⁻¹ g) v)=
      Triad.place α β dyad a₀⁻¹ (Weave.against γ Y (twistedRes dyad a₀⁻¹ g) v)
  rw [htwin g,Weave.against_at γ Y _ v]
  let Z:=Y (γ*twistedRes dyad a₀⁻¹ g*γ⁻¹) v
  change (diagram α β).r dyad (G5.CTSk.act (stable α β) (u⁻¹)⁻¹ Z)=
    (diagram α β).r dyad (G5.CTSk.act (stable α β) (a₀⁻¹)⁻¹ (G5.CTSk.act (stable α β) γ⁻¹ Z))
  rw [inv_inv,inv_inv]
  exact congrArg ((diagram α β).r dyad) (G5.CTSk.act_mul (h:=stable α β) a₀ γ⁻¹ Z)

open ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Solving
local notation "C₂" => ℂ_[2]
variable {n K cost len:ℕ} {ε:ℚ} {ξx:ZMod (2^(n+1))→Tate.U (n+1)}
    {g:ZMod (2^(n+1))→G₂} {f:G₂} {x:ℕ→Unram.L} {Z:Points (α:C₂) (β:C₂)→+C₂}
    {X:GI→W→+Geom α β}

theorem tariff_at {γ:GI}
    (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b) (hanti:Reflects χ b)
    (hγ:γ∉cutGroup χ)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:b ∘ twistedRes dyad a₀⁻¹=s)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (ha':Wave e a') (hs:Axis s r ζ)
    (hmid:r+r=0) (hT:∀j,T (a j)=a' j) (ht:Function.Surjective T)
    (sample:RadicalFrame α β) (hn:0<n) (hmiddle:a' r= -1)
    (mark:High.Mark ζ ξx g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hTag:Tag W (Fintype.card J') (n+1) cost len 0)
    (hy:Weave.Thread (cutGroup χ) a' b e Y) (hx:Weave.Thread (cutGroup χ) a' b e X)
    (X₀:G₂→Triad.Duo.Tangent W (α:k₂) (β:k₂) e)
    (hOne:ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (Triad.Duo.rotor (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha' hs.toHand) X₀)
    (hX:∀g v,Weave.restrictAt dyad a₀⁻¹ X g v=(X₀ g v).val)
    (hq:Triad.Duo.Dial.Quietly N (place_ne_zero dyad hα) (place_ne_zero dyad hm) ((placeMap dyad).injective.ne hl) ha' s r ζ X₀)
    (v:W) :
    Split ⊤ (2^e) (localValue dyad a₀⁻¹ (Weave.cup N hα hm hl e a' b
      (jointFee (Fintype.card J') cost • X) (Weave.shiftBy v (Weave.against γ Y)))) := by
  have hα':(α:k₂)≠0:=place_ne_zero dyad hα
  have hm':(β:k₂)≠0:=place_ne_zero dyad hm
  have hl':(α:k₂)≠(β:k₂):=(placeMap dyad).injective.ne hl
  have ht':=hy.negative_at hanti hγ
  have hrol (g:G₂):b (twistedRes dyad a₀⁻¹ g)+(-s) g=0:=by
    rw [Pi.neg_apply,show b (twistedRes dyad a₀⁻¹ g)=s g from congrFun hr g,add_neg_cancel]
  obtain ⟨Y₀,hY₀,hY⟩:=attach_at hret hrol ht' N.b hα' hm' hl' ha' hs.toHand.minus
  have hq':=h.reversed N d hb hanti hγ hz hp hret hr hα' hm' hl' ha ha' hs hmid hT ht Y₀ hY
  have he:=Triad.Duo.Dial.common_fee N hα' hm' hl' sample ha' hs hs.toHand.minus (fun g=>add_neg_cancel (s g))
    hn hmid hmiddle mark hζ hf hfix hxx hZ ss hTag hOne hY₀ hq hq' v
  exact Weave.paid_at N hα hm hl hret ha' hx (ht'.translated v) hs.toHand hs.toHand.minus
    (fun g=>add_neg_cancel (s g)) hr X₀ (Triad.Duo.Dial.stages Y₀ v) hX (fun g t=>hY g (v*t)) he

theorem measured_pair {P₁ Q₁:I→Geom α β} {z₁:GI→I→Geom α β} {c₁:R}
    (hz₁:TwistedDescent χ (-b) e P₁ Q₁ z₁) (hp₁:StableSheet χ P₁ ζ)
    (h₁:Measured χ M a T b e c₁ z₁ X) {γ:GI}
    (d:Base α β U χ τ) (hb:Motion (cutGroup χ) b) (hanti:Reflects χ b)
    (hγ:γ∉cutGroup χ)
    (hz:TwistedDescent χ (-b) e P Q z) (hp:StableSheet χ P ζ)
    (h:Measured χ M a T b e c z Y)
    (hret:∀g:G₂,twistedRes dyad a₀⁻¹ g∈cutGroup χ)
    (hr:b ∘ twistedRes dyad a₀⁻¹=s)
    (hα:α≠0) (hm:β≠0) (hl:α≠β) (ha:Wave e a) (ha':Wave e a') (hs:Axis s r ζ)
    (hmid:r+r=0) (hT:∀j,T (a j)=a' j) (ht:Function.Surjective T)
    (sample:RadicalFrame α β) (hn:0<n) (hmiddle:a' r= -1)
    (mark:High.Mark ζ ξx g) (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hxx:Compatible f x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hTag:Tag W (Fintype.card J') (n+1) cost len 0)
    (hy:Weave.Thread (cutGroup χ) a' b e Y) (hx:Weave.Thread (cutGroup χ) a' b e X)
    (v:W) :
    Split ⊤ (2^e) (localValue dyad a₀⁻¹ (Weave.cup N hα hm hl e a' b
      (jointFee (Fintype.card J') cost • X) (Weave.shiftBy v (Weave.against γ Y)))) := by
  have hα':(α:k₂)≠0:=place_ne_zero dyad hα
  have hm':(β:k₂)≠0:=place_ne_zero dyad hm
  have hl':(α:k₂)≠(β:k₂):=(placeMap dyad).injective.ne hl
  have hrol (g:G₂):(-b) (twistedRes dyad a₀⁻¹ g)+s g=0:=by
    rw [Pi.neg_apply,show b (twistedRes dyad a₀⁻¹ g)=s g from congrFun hr g,neg_add_cancel]
  have hx':Weave.Thread (cutGroup χ) a' (- -b) e X:=by rwa [neg_neg]
  obtain ⟨X₀,hOne,hX⟩:=attach_at hret hrol hx' N.b hα' hm' hl' ha' hs.toHand
  have hq:=h₁.quietly N d hb hz₁ hp₁ hret (congrFun hr) hα' hm' hl' ha ha' hs hT ht X₀ hX
  exact tariff_at N d hb hanti hγ hz hp h hret hr hα hm hl ha ha' hs hmid hT ht
    sample hn hmiddle mark hζ hf hfix hxx hZ ss hTag hy hx X₀ hOne hX hq v

end ReciprocalSums.CrossPrime.Triad.Braid
end
