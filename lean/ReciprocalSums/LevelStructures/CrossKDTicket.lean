import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.LevelStructures.CrossKDDepth
import ReciprocalSums.LevelStructures.CrossKDPanel
import ReciprocalSums.LevelStructures.CrossKDMove
import ReciprocalSums.DescentConditions.CrossDNodal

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
variable {n e h K:ℕ} {α β:ℚ} {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J]
  {s t:G→I} {r:I} {ζ:A} {u:ZMod (2^n)→ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
  {Z:Points (α:C) (β:C)→+C} {V:Type} [CommRing V] [Algebra O V] {a:I→V}

def UnitRow (α β:ℚ) (g:ZMod (2^n)→G) (ζ:A) (Z:Points (α:C) (β:C)→+C)
    (f:G) (x:L) (h:ℕ) (s:G→I) (r:I) (a:I→V) (e:ℕ) (D:Board (α:k) (β:k) s e) : Prop :=
  ∃ (d:Disk.Key α) (L':ReciprocalSums.EllipticCurves.Points ((β/α:ℚ):C)→+C),
    Unram.NormalLog (m:=β/α) L' ∧
    (∀ R, CM.Tate.incl (Disk.root α)*Z (Disk.overC d β R)=L' R) ∧
    ReciprocalSums.EllipticCurves.Tower.Binary.Duo.UnitRow (β/α) g ζ L' f x h s r a e (down d D)

theorem unit_row (sample:RadicalFrame α β) (ha:Wave e a) (hs:Axis s r ζ)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k)) :
    ∃D:Board (α:k) (β:k) s e,UnitRow α β g ζ Z f x h s r a e D:=by
  obtain ⟨d,L',hL,hL'⟩:=hZ
  obtain ⟨hu,hv⟩:=ratio_regular hα hm hl
  obtain ⟨D,hD⟩:=ReciprocalSums.EllipticCurves.Tower.Binary.Duo.node_unit_row ss.node_depth ha hs hr hmiddle mark hζ hf hfix hd hx hL hu hv
  refine ⟨up d β D,d,L',hL,hL',?_⟩
  rwa [down_up]

namespace Dial
variable (M:Dial J V) (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k))

def Detected (hα:(α:k)≠0) (hm:(β:k)≠0) (hl:(α:k)≠(β:k))
    (ha:Wave e a) (ht:Hand t) (n:ℕ) (D:Board (α:k) (β:k) t e) (z:V) : Prop :=
  ∃w:V,(2:V)^e ∣ w-z ∧ ∀c:V,Exact (rotor hα hm hl ha ht) ((Dial.source M) a c D) →
    (2:V)^e ∣ c * ((2:V)^(2*(n+2))*(4*w))

theorem unit_test (ha:Wave e a) (hs:Axis s r ζ) (hmiddle:a r= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (ss:Packet α β)
    {D:Board (α:k) (β:k) s e} (hD:UnitRow α β g ζ Z f x h s r a e D)
    (c:V) (he:Exact (rotor hα hm hl ha hs.toHand) (source M a c D)) :
    (2:V)^e∣c*(2:V)^(2*(n+2)+3) := by
  obtain ⟨d,L',hL,_,hd,_,b,hb,hval⟩:=hD
  obtain ⟨hu,hv⟩:=ratio_regular hα hm hl
  have hlower:=exact_down M d hα hm hl hu hv ha hs.toHand c D he
  have hdiv:=M.node_source_signal hu hv ha hs.toHand c (down d D) mark hζ hx hb
    ss.node_depth hL r hmiddle hd hs.fixed hs.anti hlower
  rw [hval] at hdiv
  convert hdiv using 1
  ring

theorem ticket (sample:RadicalFrame α β) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=r)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:ReciprocalSums.DescentCohomology.LocalTwo.Unram.High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:Triad.NormalLog (α:=α) (β:=β) Z) (ss:Packet α β)
    (D:Board (α:k) (β:k) s e) (hD:UnitRow α β g ζ Z f x h s r a e D)
    {z:V} {c l:ℕ} (hTag:Tag V (Fintype.card J) n c l z)
    (Y:Board (α:k) (β:k) t e) (hy':(Dial.Detected M) hα hm hl ha ht n Y z)
    {ι:Type} (X:ι→G→Tangent V (α:k) (β:k) e)
    (hX:∀i,ReciprocalSums.EllipticCurves.Tower.Binary.Duo.One (rotor hα hm hl ha hs.toHand) (X i))
    (he:∀i v,neutral e (((Dial.pair M) hα hm hl ha hs.toHand ht ho).cup (X i) ((Dial.source M) a v Y))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J-imageRank z)+6*Fintype.card J+c*Fintype.card J+l*imageRank z)),
    ∀i j,φ i=φ j→∃v p,X i-X j=(Dial.source M) a v D+point (rotor hα hm hl ha hs.toHand) p:=by
  obtain ⟨U,W,hU,hW,hu,hw⟩:=hTag e
  obtain ⟨w,hz,hbound⟩:=hy'
  refine (Dial.panel M) hα hm hl ha hs.toHand ht ho (g:=y) (f:=y)
    (by rw [hy,hmiddle]) (by rw [resonance hs ht hr ho hy,hmiddle]) D Y U W hU hW ?_ ?_ X hX he
  · intro v hv l hl' h
    apply hu v hv l hl'
    exact unit_test M hα hm hl ha hs hmiddle mark hζ hx ss hD (v-l) h
  exact fun v hv l hl' h=>hw w hz v hv l hl' (hbound _ h)

end Dial

end ReciprocalSums.CrossPrime.Triad.Duo
end
