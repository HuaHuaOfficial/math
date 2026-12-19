import ReciprocalSums.Descent.QuadraticPairs.Arc
import ReciprocalSums.Descent.QuadraticPairs.Budget

/-! Detect the defect of a full-height clock, retaining a prescribed
primitive Kummer basis.  All losses here are independent of precision. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

def UnitRow (m:ℚ) (g:ZMod (2^n)→G) (ζ:A) (Z:Points (m:C)→+C)
    (f:G) (x:L) (h:ℕ) (s:G→I) (r:I) (a:I→V) (e:ℕ) (D:Board (m:k) s e) : Prop :=
  (∀i,D.val (i-r)= -D.val i) ∧ (∀i,thin m ((2:ℕ)^e • D.val i)) ∧
  ∃b:ZMod (2^n)→I→O,CloudLog m g ζ Z f x h (s f) (fun i=>(2:ℕ)^e • D.val i) b ∧
    signal a b=8

theorem unit_row (sample:Sample K ε m) (ha:Wave e a) (hs:Axis s r ζ)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (hm:(m:k)≠0) (hl:(m:k)≠1) :
    ∃D:Board (m:k) s e,UnitRow m g ζ Z f x h s r a e D:=by
  obtain ⟨D,hD,hh,hu⟩:=Kernel.integral sample hs mark hζ hf hfix hd hx hZ hr hm hl e
  exact ⟨D,hD,hh,_,hu,Kernel.weight_signal hs mark hζ ha hr hmiddle⟩

namespace Dial
variable (M:Dial J V) (hm:(m:k)≠0) (hl:(m:k)≠1)

def Detected (hm:(m:k)≠0) (hl:(m:k)≠1)
    (ha:Wave e a) (ht:Hand t) (n:ℕ) (D:Board (m:k) t e) (z:V) : Prop :=
  ∃w:V,(2:V)^e ∣ w-z ∧ ∀c:V,Exact (rotor hm hl ha ht) (M.source a c D) →
    (2:V)^e ∣ c * ((2:V)^(2*(n+2))*(4*w))

def Tag (V:Type) [CommRing V] [Algebra O V] (j n c l:ℕ) (z:V) : Prop :=
  ∀e:ℕ,∃U W:Finset V,
    2^((e-c)*j)≤U.card ∧ 2^((e-l)*imageRank z)≤W.card ∧
    (∀x∈U,∀y∈U,(2:V)^e∣(x-y)*(2:V)^(2*(n+2)+3)→x=y) ∧
    ∀v:V,(2:V)^e∣v-z→∀x∈W,∀y∈W,(2:V)^e∣(x-y)*((2:V)^(2*(n+2))*(4*v))→x=y

theorem tag (M:Dial J V) (n:ℕ) (z:V) :
    ∃c l:ℕ, Tag V (Fintype.card J) n c l z:=by
  letI:Module.Finite O V:=Module.Finite.of_basis M.b
  letI:Module.Free O V:=Module.Free.of_basis M.b
  exact budget M z n

theorem ticket (sample:Sample K ε m) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {y:G} (hy:s (y*y)=r)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (D:Board (m:k) s e) (hD:UnitRow m g ζ Z f x h s r a e D)
    {z:V} {c l:ℕ} (hTag:Tag V (Fintype.card J) n c l z)
    (Y:Board (m:k) t e) (hy':M.Detected hm hl ha ht n Y z)
    {ι:Type} (X:ι→G→Tangent V (m:k) e)
    (hX:∀i,One (rotor hm hl ha hs.toHand) (X i))
    (he:∀i v,neutral e ((M.pair hm hl ha hs.toHand ht ho).cup (X i) (M.source a v Y))) :
    ∃φ:ι→Fin (2^(e*(Fintype.card J-imageRank z)+6*Fintype.card J+c*Fintype.card J+l*imageRank z)),
    ∀i j,φ i=φ j→∃v p,X i-X j=M.source a v D+point (rotor hm hl ha hs.toHand) p:=by
  obtain ⟨U,W,hU,hW,hu,hw⟩:=hTag e
  obtain ⟨hd,_,b,hb,hval⟩:=hD
  obtain ⟨w,hz,hbound⟩:=hy'
  refine M.panel hm hl ha hs.toHand ht ho (g:=y) (f:=y)
    (by rw [hy,hmiddle]) (by rw [resonance hs ht hr ho hy,hmiddle]) D Y U W hU hW ?_ ?_ X hX he
  · intro v hv l hl' h
    apply hu v hv l hl'
    have hdiv:=M.source_signal hm hl ha hs.toHand (v-l) D mark hζ hx hb sample hZ
      r hmiddle hd hs.fixed hs.anti h
    rw [hval] at hdiv
    convert hdiv using 1
    ring
  exact fun v hv l hl' h=>hw w hz v hv l hl' (hbound _ h)

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
