import ReciprocalSums.Descent.QuadraticPairs.Meter
import ReciprocalSums.LevelStructures.CrossKDNode

/-! Existing dyadic arguments, keeping exactly their local hypotheses.
This layer is invoked only after a rational 2-adic change of coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open ReciprocalSums.CrossDyad.Node (Depth node_cloud_bound node_diff_small node_section_lift)
variable {j₀:ℕ}

section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM
open ReciprocalSums.Selmer Filter Finset
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {n e h K:ℕ} {m ε:ℚ} {I:Type} [AddCommGroup I]
  {s:G→I} {r:I} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
  {Z:Points (m:C)→+C} {V:Type} [CommRing V] [Algebra O V] {a:I→V}

namespace Kernel
theorem node_integral (sample:Depth (m:C) j₀) (hs:Axis s r ζ)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (he:r+r=0) (hm:(m:k)≠0) (hl:(m:k)≠1) (e:ℕ) :
    ∃D:Board (m:k) s e, (∀i,D.val (i-r)= -D.val i) ∧
      (∀i,thin m ((2:ℕ)^e • D.val i)) ∧
      CloudLog m g ζ Z f x h (s f) (fun i=>(2:ℕ)^e • D.val i) (sectionWeights s g r):=by
  obtain ⟨P,hp,hshift,hh⟩:=node_section_lift sample hs mark hζ hf hfix hd hx hZ
  let Y:=geometric_half hm hl
  let T:=fun i=>AxisPair.Integral.halves Y (P i) e
  have ht (i:I):(2:ℕ)^e • T i=P i:=AxisPair.Integral.many Y _ e
  let D:=fun i=>T i-T (i-r)
  have hD (i:I):(2:ℕ)^e • D i=P i-P (i-r):=by
    change (2:ℕ)^e • (T i-T (i-r))=_
    rw [smul_sub,ht,ht]
  have into:D∈Board (m:k) s e:=by
    apply into_board _ _ hD
    intro σ i
    change actHom (m:k) σ _=_
    rw [map_sub]
    change act (m:k) σ (P i)-act (m:k) σ (P (i-r))=_
    rw [hshift,hshift,show i-r+s σ=i+s σ-r by abel]
  refine ⟨⟨D,into⟩,fun i=>?_,fun i=>?_,?_⟩
  · change T (i-r)-T (i-r-r)= -(T i-T (i-r))
    rw [sub_sub,he,sub_zero,neg_sub]
  · change Tube.ball (1/2) (local_view m ((2:ℕ)^e • D i))
    rw [hD,map_sub]
    exact node_diff_small sample (hp i) (hp _)
  intro i
  change _=Z (local_view m ((2:ℕ)^e • D i))
  rw [hD,woven,map_sub,map_sub,map_sub,hh,hh]

end Kernel
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end

section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.Selmer Filter Finset
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {n e h K:ℕ} {m ε:ℚ} {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J]
  {s t:G→I} {r:I} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
  {Z:Points (m:C)→+C} {V:Type} [CommRing V] [Algebra O V] {a:I→V}

theorem node_unit_row (sample:Depth (m:C) j₀) (ha:Wave e a) (hs:Axis s r ζ)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (hm:(m:k)≠0) (hl:(m:k)≠1) :
    ∃D:Board (m:k) s e,UnitRow m g ζ Z f x h s r a e D:=by
  obtain ⟨D,hD,hh,hu⟩:=Kernel.node_integral sample hs mark hζ hf hfix hd hx hZ hr hm hl e
  exact ⟨D,hD,hh,_,hu,Kernel.weight_signal hs mark hζ ha hr hmiddle⟩

end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end

section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver Tube CM
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {V:Type} [CommRing V] [Algebra O V]
  {I J:Type} [AddCommGroup I] [Fintype J] [Fintype I]
  {a:I→V} {s t:G→I}
  {m ε:ℚ} {K e n h:ℕ} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G}
  {Z:Points (m:C)→+C} {f:G} {x:L} {d:I}

namespace Dial
variable (M:Dial J V)
variable (hm:(m:k)≠0) (hl:(m:k)≠1)

theorem node_source_signal (ha:Wave e a) (hs:Hand s)
    (c:V) (D:Board (m:k) s e) (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) {b:ZMod (2^n)→I→O}
    (hc:CloudLog m g ζ Z f x h d (fun i=>(2:ℕ)^e • D.val i) b)
    (sample:Depth (m:C) j₀) (hZ:NormalLog (m:=m) Z)
    (r:I) (hr:a r= -1) (hd:∀i,D.val (i-r)= -D.val i)
    (hf:∀σ∈inertia,σ ζ=ζ→s σ=0)
    (ht:∀σ∈inertia,σ ζ= -ζ→s σ=r)
    (he:Exact (rotor hm hl ha hs) (M.source a c D)) :
    (2:V)^e ∣ (2:V)^(2*(n+2))*c*signal a b:=by
  obtain ⟨P,hP⟩:=he
  apply M.divide_weight
  intro v
  have hu (σ:G) : (∑i,M.price e a c v i • shifted (m:k) s D.val σ i)=
      act (m:k) σ (P (a (s σ)*v)).val-(P v).val:=by
    rw [show (∑i,M.price e a c v i • shifted (m:k) s D.val σ i)=
      (M.source a c D σ v).val from (M.source_value ..).symm,hP]
    rfl
  refine node_cloud_bound mark hζ hx hc sample hZ (M.price e a c v) hd (fun _=>rfl)
    (show (2:ℕ)^e • (P v).val=0 from (P v).property) ?_ ?_
  · intro σ hσ hz
    simpa only [shifted,hf σ hσ hz,sub_zero,ha.origin,one_mul] using hu σ
  intro σ hσ hz
  have hh:=hu σ
  simp only [shifted,ht σ hσ hz,hr,neg_one_mul,map_neg] at hh
  exact hh

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end

section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {e n h K:ℕ}
  {J I B:Type} [Fintype J] [AddCommGroup I] [AddCommGroup B]
  {s:G→I} {t:G→B} {a:I→V} {b:B→V} {r:I} {R:B}
  {m ε:ℚ} {Z:Points (m:C)→+C} {f:G} {x:L} {g:ZMod (2^n)→G} {ζ:A}
  {u:ZMod (2^n)→Tate.U n} {q:ZMod (2^n)→+B} {d:B}

namespace Dial
variable (M:Dial J V) (hm:(m:k)≠0) (hl:(m:k)≠1)

variable [Fintype I] [Fintype B]
theorem node_detect (sample:Depth (m:C) j₀)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (π:I→+B) (ht:∀σ,π (s σ)=t σ) (hc:∀i,(2:V)^e∣a i-b (π i))
    (ha:Wave e a) (hb:Wave e b) (hs:Hand s) (ht':Axis t R ζ)
    (hr:r+r=0) (hR:R+R=0) (h₁:∀i,a (i+r)= -a i) (h₂:∀i,b (i+R)= -b i)
    (hy:q (Dyadic.digit n (Tate.flip n))=R)
    {p:B→O} {P:B→Geom (m:k)}
    (hp:Rebuilt m Z P g ζ q f x h d p)
    (D:Board (m:k) s e)
    (hp':LocalDiff e (Tr π _ ((2:ℕ)^n • ((2:ℕ)^(n+2) •
      (fun i=>(2:ℕ)^e • D.val i-(2:ℕ)^e • D.val (i+r))))) P t)
    (z:V) (hz:(2:V)^e∣(∑i,p i • b i)-z) :
    M.Detected hm hl ha hs n D z:=by
  obtain ⟨Y,hY,w,hticket⟩:=Shell.same M π ht hc D r R hr hR h₁ h₂ hp hp'
  refine ⟨_,hz,fun c H=>?_⟩
  have eY:Exact (rotor hm hl hb ht'.toHand) (M.source b c Y):=by
    rw [hticket]
    exact extend_exact hm hl π ht hc ha hb hs ht'.toHand H _
  have hmid:b R= -1:=by simpa only [zero_add,hb.origin] using h₂ 0
  have hh:=M.node_source_signal hm hl hb ht'.toHand c Y mark hζ hx w sample hZ R hmid hY
    ht'.fixed ht'.anti eY
  rw [Shell.spectrum q p R hy hR h₂] at hh
  convert hh using 1
  ring

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end

section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open scoped Classical Topology
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {m ε:ℚ} {K n j:ℕ} {Z:Points (m:C)→+C}
    {f:G} {v:ℕ→Unram.L} {γ:I (n+1)→G} {α:I (n+1)→Tate.U (n+1)} {ζ:A}
    {t:G→*Multiplicative (I (n+1))} {h:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {p:∀i,G→*Multiplicative (I (h i))} {B:∀i,Address n (h i)→Geom (m:k)}
    {P:I (n+1)→Tape} {u c₀:Oˣ} {π:ArithmeticFiber n}

namespace Physical
variable (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (hm:(m:k)≠0) (hl:(m:k)≠1)

include hφ in
theorem node_price_sheet (r:Bool) (sample:Depth (m:C) j₀)
    (ht:Measured n ζ t) (mark:High.Mark ζ α γ)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hx:Compatible f v) (hZ:NormalLog (m:=m) Z)
    (hd:Pulse.DeepReads m n f v Z γ ζ c₀ h U₀ t p B P u) (e:ℕ) :
    ∀ᶠ i in U₀,(dial L₀ hj).Priced hm hl ((way r _) ∘ coords t (p i)) (B i ∘ way r _)
      (L₀.unbeam u j (h i)) (φ (wheel n (stamp (entry r P)))) (n+1) e:=by
  have read:∀ᶠ b:ℕ in atTop,∀z:Address n b→O,
      (∀l,wrap b∣P (Pulse.unbeam u (n+1) l)-stamp (fun i:I b=>z (l,i))) →
      (2:L₀.space j)^e∣(∑i,z i • L₀.unbeam u j b (way r _ i))-φ (wheel n (stamp (entry r P))):=by
    cases r
    · filter_upwards [L₀.from_sheet u φ hφ hj e] with b hb
      exact fun z=>hb z P
    filter_upwards [L₀.from_sheet_flip u φ hφ hj e] with b hb
    exact fun z=>hb z P
  obtain ⟨b,hn,hlow,hkeep,hread⟩:=((eventually_ge_atTop (n+1)).and ((L₀.turns hj e).and
    ((L₀.unbeam_keep u hj e).and read))).exists
  obtain ⟨p',z,Q,hp,hi,hz,_,_,hQ,hrest⟩:=hd b hn
  have hbaxis:=ht.axis hp hi hn
  let a:=L₀.unbeam u j b ∘ way r (Address n b)
  have hbo:Wave e a:=by
    refine ⟨by simp only [a,Function.comp_apply,map_zero,L₀.unbeam_origin],fun i l=>?_⟩
    simp only [a,Function.comp_apply,map_add]
    exact L₀.unbeam_law u hlow _ _
  have hflip:∀i,a (i+halfAddress n b)= -a i:=by
    intro i
    simp only [a,Function.comp_apply,map_add,way_mid r _ (half_twice n b)]
    exact L₀.unbeam_flip u j b _
  filter_upwards [hrest e] with i hlocal
  obtain ⟨hb,hp',hprice⟩:=hlocal
  intro ha hs D hD
  have hmap:∀σ,keep (n+1) hb (coords t (p i) σ)=coords t p' σ:=by
    intro σ
    have h' :=keep_combine hb t (p i)
    rw [hp'] at h'
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h' σ)
  let cut:=(keep (n+1) hb).comp (way r (Address n (h i))).toAddMonoidHom
  have hcut:∀σ,cut (((way r _) ∘ coords t (p i)) σ)=coords t p' σ:=by
    intro σ
    simp only [cut,Function.comp_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      way_way,hmap]
  have hmatch:∀j',(2:L₀.space j)^e∣L₀.unbeam u j (h i) j' - a (cut j'):=by
    intro j'
    simp only [a,cut,Function.comp_apply,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      way_map]
    exact hkeep _ hb _
  refine (dial L₀ hj).node_detect hm hl sample mark hζ (hx.2 b).1 hZ cut
    hcut hmatch ha hbo hs hbaxis (half_twice n _) (half_twice n _)
    (L₀.unbeam_flip u j _) hflip (middle c₀ n b) hQ D ?_
    _ (hread z hz)
  simp only [hD,Function.comp_apply,←mul_smul]
  unfold cut
  rw [way_trace r (keep (n+1) hb) (B i) _ _ (half_twice n _)]
  rw [mul_smul]
  exact hprice

end Physical
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end

end
