import ReciprocalSums.LevelStructures.CrossKDTicket
import ReciprocalSums.LevelStructures.CrossKDDeep

/-! Finite dyadic testing directly on the three-root curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Duo
open ReciprocalSums.Selmer (Γ Ω ι emb_zero)
open ReciprocalSums.EllipticCurves.Tower (Loc)
open Filter
open scoped Classical Topology
open ReciprocalSums.EllipticCurves (layer)
open ReciprocalSums.WeilPairing (push times_nat)
open ReciprocalSums.DescentCohomology.Bank OddBound Finset
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Dial OmegaAdd Hand Wave Mode Pair neutral neutral_iff)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (apply_sum_hom coefficient tariff stepper)
open scoped ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
open ReciprocalSums.DescentCohomology.LocalTwo
open ReciprocalSums.DescentCohomology.LocalTwo.Unram (L inertia cyclo)
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator (Normal)
open ReciprocalSums.EllipticCurves.Center.Receiver

open ReciprocalSums.DescentCohomology.Pass (imageRank)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (Axis point Exact resonance)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Dial (Tag)
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
open ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Wire
open ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator (Compatible exposed halfAddress half_twice)
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink
open ReciprocalSums.DescentCohomology.Pass.Lens (Address)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo (coords Measured)
open ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical (dial way entry)
variable {α β:ℚ} {K n j:ℕ} {Z:Points (α:C) (β:C)→+C}
    {f:G} {v:ℕ→Unram.L} {γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G} {ξx:ReciprocalSums.DescentCohomology.Ink.I (n+1)→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U (n+1)} {ζ:A}
    {t:G→*Multiplicative (ReciprocalSums.DescentCohomology.Ink.I (n+1))} {h:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {p:∀i,G→*Multiplicative (ReciprocalSums.DescentCohomology.Ink.I (h i))} {B:∀i,Address n (h i)→Geom (α:k) (β:k)}
    {P:ReciprocalSums.DescentCohomology.Ink.I (n+1)→Tape} {u c₀:Oˣ} {π:ArithmeticFiber n}

namespace Dial
variable {J V B₀:Type} [Fintype J] [CommRing V] [Algebra O V]
    [Fintype B₀] [AddCommGroup B₀]

def Priced (M:Dial J V) (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k))
    (t:G→B₀) (Y:B₀→Geom (α:k) (β:k)) (a:B₀→V) (z:V) (n e:ℕ) : Prop :=
  ∀(ha:Wave e a) (ht:Hand t) (D:Board (α:k) (β:k) t e),
    (∀i,(2:ℕ)^e • D.val i=Y i) → (Dial.Detected M) hα hm hl ha ht n D z

end Dial
namespace Physical
variable (L₀:Lens π) (hj:0<j) (φ:PowerSeries (Store n)→+*L₀.space j)
    (hφ:∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L₀.raised j) g)
    (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k))

include hφ in
theorem price_sheet (r:Bool) (sample:RadicalFrame α β)
    (ht:Measured n ζ t) (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ ξx γ)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hx:Compatible f v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hd:Triad.Pulse.DeepReads α β n f v Z γ ζ c₀ h U₀ t p B P u) (e:ℕ) :
    ∀ᶠ i in U₀,Dial.Priced (dial L₀ hj) hα hm hl ((way r _) ∘ coords t (p i)) (B i ∘ way r _)
      (L₀.unbeam u j (h i)) (φ (wheel n (stamp (entry r P)))) (n+1) e:=by
  obtain ⟨d,L',hL,_,hd'⟩:=hd
  obtain ⟨hu,hv⟩:=ratio_regular hα hm hl
  filter_upwards [ReciprocalSums.EllipticCurves.Tower.Binary.Duo.Physical.node_price_sheet L₀ hj φ hφ hu hv r
      ss.node_depth ht mark hζ hx hL hd' e] with i hi
  intro ha hs D hD
  have J:=hi ha hs (down d D) (by
    intro j'
    change (2:ℕ)^e • (Disk.overA d β).symm (D.val j')=_
    rw [←map_nsmul]
    exact congrArg (Disk.overA d β).symm (hD j'))
  obtain ⟨z,hz,hv'⟩:=J
  exact ⟨z,hz,fun c he=>hv' c (exact_down _ d hα hm hl hu hv ha hs c D he)⟩

def Marks {j':ℕ} (M:Dial (L₀.Index j) (L₀.space j)) (a:Address n j'→L₀.space j)
    (Y:Address n j'→Geom (α:k) (β:k)) (t:G→Address n j') (e C₀:ℕ)
    (γ:ReciprocalSums.DescentCohomology.Ink.I (n+1)→G) (ζ:A) (f:G) (x:Unram.L) (Z:Points (α:C) (β:C)→+C)
    (z:L₀.space j) : Prop :=
  ∃(ha:Wave e a) (ht:Hand t),∀ (s:G→Address n j') (hs:Hand s) (ho:∀σ,s σ+t σ=0),
    (∃D:Board (α:k) (β:k) s e,UnitRow α β γ ζ Z f x j' s (halfAddress n j') a e D) ∧
    ∀D:Board (α:k) (β:k) s e,UnitRow α β γ ζ Z f x j' s (halfAddress n j') a e D→
    ∀Y':Board (α:k) (β:k) t e,(∀i,(2:ℕ)^e • Y'.val i=Y i)→
    ∀{ι:Type} (X:ι→G→Tangent (L₀.space j) (α:k) (β:k) e),
       (∀i,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs) (X i))→
       (∀i v,neutral e (((Dial.pair M) hα hm hl ha hs ht ho).cup (X i) ((Dial.source M) a v Y')))→
    ∃φ:ι→Fin (2^(e*(Fintype.card (L₀.Index j)-imageRank z)+C₀)),
      ∀i j,φ i=φ j→∃v p,X i-X j=(Dial.source M) a v D+point (rotor hα hm hl ha hs) p

include hφ in
theorem meter (r:Bool) (sample:RadicalFrame α β)
    (ht:Measured n ζ t) (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ ξx γ) (hn:0<n)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hx:Compatible f v) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hh:Tendsto h U₀ atTop)
    (hp:∀ᶠ i in U₀,IsLocallyConstant (p i) ∧ ∀σ∈inertia,p i σ=1)
    (hd:Triad.Pulse.DeepReads α β n f v Z γ ζ c₀ h U₀ t p B P u) :
    ∃C₀:ℕ,∀e:ℕ,∀ᶠ i in U₀,Marks L₀ hα hm hl (dial L₀ hj) (L₀.unbeam u j (h i)) (B i ∘ way r _)
      ((way r _) ∘ coords t (p i)) e C₀ γ ζ f (v (h i)) Z (φ (wheel n (stamp (entry r P)))) :=by
  let M:=dial L₀ hj
  let z:=φ (wheel n (stamp (entry r P)))
  obtain ⟨c,l,hTag⟩:=M.tag (n+1) z
  let J:=Fintype.card (L₀.Index j)
  refine ⟨6*J+c*J+l*imageRank z,fun e=>?_⟩
  filter_upwards [hp,hh.eventually (eventually_ge_atTop (n+1)),hh.eventually (L₀.turns hj e),
    price_sheet L₀ hj φ hφ hα hm hl r sample ht mark hζ hx hZ ss hd e] with i hi hbig hperiod hprice
  let a:=L₀.unbeam u j (h i)
  have ha:Wave e a:=⟨L₀.unbeam_origin u j _,L₀.unbeam_law u hperiod⟩
  have haxis:Axis ((way r _) ∘ coords t (p i)) (halfAddress n (h i)) ζ:=by
    cases r
    · exact ht.axis hi.1 hi.2 hbig
    exact (ht.axis hi.1 hi.2 hbig).minus (half_twice n _)
  refine ⟨ha,haxis.toHand,fun s hs ho=>?_⟩
  have hs':=haxis.opposite hs (half_twice n _) (fun σ=>(add_comm _ _).trans (ho σ))
  have hmid:a (halfAddress n (h i))= -1:=L₀.unbeam_mid u j _
  refine ⟨unit_row sample ha hs' (half_twice n _) hmid mark hζ hf hfix (exposed hbig _)
    (hx.2 _).1 hZ ss hα hm hl,?_⟩
  intro D hD Y hY ι X hX he
  rw [←Nat.add_assoc,←Nat.add_assoc]
  exact (Dial.ticket M) hα hm hl sample ha hs' haxis.toHand ho (hs'.center_square mark hζ hn)
    (half_twice n _) hmid mark hζ (hx.2 _).1 hZ ss D hD hTag Y (hprice ha haxis.toHand Y hY) X hX he


end Physical

end ReciprocalSums.CrossPrime.Triad.Duo
end
