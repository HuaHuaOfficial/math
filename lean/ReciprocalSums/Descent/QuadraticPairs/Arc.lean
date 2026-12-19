import ReciprocalSums.Descent.QuadraticPairs.Panel
import ReciprocalSums.Descent.QuadraticPairs.Basis

/-! The dyadic local comparison, at a genuine primitive ramified
character with an arbitrary finite unramified clock. The test section
is constructed here, and its size is calibrated with no unknown index.
The right hand test is the particular opposite-clock point table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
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
variable {n e h K:ℕ} {m ε:ℚ} {I J:Type} [AddCommGroup I] [Fintype I] [Fintype J]
  {s t:G→I} {r:I} {ζ:A} {u:ZMod (2^n)→Tate.U n} {g:ZMod (2^n)→G} {f:G} {x:L}
  {Z:Points (m:C)→+C} {V:Type} [CommRing V] [Algebra O V] {a:I→V}

lemma Axis.opposite (hs:Axis s r ζ) (ht:Hand t) (hr:r+r=0) (ho:∀j,s j+t j=0) :
    Axis t r ζ:=by
  refine ⟨ht,?_,?_,?_⟩
  · intro σ hσ he
    simpa only [hs.fixed σ hσ he,zero_add] using ho σ
  · intro σ hσ he
    exact add_left_cancel (show r+t σ=r+r from by rw [hr,←hs.anti σ hσ he];exact ho σ)
  intro σ hσ he
  simpa only [hs.real σ hσ he,zero_add] using ho σ

lemma resonance (hs:Axis s r ζ) (ht:Hand t) (hr:r+r=0) (ho:∀j,s j+t j=0)
    {z:G} (hz:s (z*z)=r) : t (z*z)=r:=by
  exact add_left_cancel (show r+t (z*z)=r+r from by rw [hr,←hz];exact ho _)

theorem Axis.center_square
    {u:ZMod (2^(n+1))→Tate.U (n+1)} {g:ZMod (2^(n+1))→G}
    (hs:Axis s r ζ) (mark:High.Mark ζ u g)
    (hζ:IsPrimitiveRoot ζ (2^(n+1+2):ℕ)) (hn:0<n) :
    s (g (2^(n-1))*g (2^(n-1)))=r:=by
  have h:=hs.upper mark hζ
  rw [Tate.Half.flip_half] at h
  rw [hs.add,←hs.add_tag mark hζ,←two_mul,←pow_succ',Nat.sub_add_cancel hn]
  exact h

namespace Dial
variable (M:Dial J V) (hm:(m:k)≠0) (hl:(m:k)≠1)

theorem arc (sample:Sample K ε m) (ha:Wave e a) (hs:Axis s r ζ)
    (ht:Hand t) (ho:∀σ,s σ+t σ=0) {z:G} (hz:s (z*z)=r)
    (hr:r+r=0) (hmiddle:a r= -1)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (Y:Board (m:k) t e) (hy:∀i,Y.val (i-r)= -Y.val i)
    {b:ZMod (2^n)→I→O} (hY:CloudLog m g ζ Z f x h (t f) (fun i=>(2:ℕ)^e • Y.val i) b)
    {q c w:ℕ} (U W:Finset V)
    (hU:2^((e-c)*Fintype.card J)≤U.card) (hW:2^((e-w)*q)≤W.card)
    (hu:∀v∈U,∀l∈U,(2:V)^e∣(v-l)*(2:V)^(2*(n+2)+3)→v=l)
    (hw:∀v∈W,∀l∈W,(2:V)^e∣(v-l)*((2:V)^(2*(n+2))*signal a b)→v=l)
    {ι:Type} (X:ι→G→Tangent V (m:k) e)
    (hX:∀i,One (rotor hm hl ha hs.toHand) (X i))
    (he:∀i v,neutral e ((M.pair hm hl ha hs.toHand ht ho).cup (X i) (M.source a v Y))) :
    ∃D:Board (m:k) s e, (∀i,D.val (i-r)= -D.val i) ∧
      (∀i,thin m ((2:ℕ)^e • D.val i)) ∧
      CloudLog m g ζ Z f x h (s f) (fun i=>(2:ℕ)^e • D.val i) (Kernel.sectionWeights s g r) ∧
      signal a (Kernel.sectionWeights s g r)=8 ∧
      ∃φ:ι→Fin (2^(e*(Fintype.card J-q)+6*Fintype.card J+c*Fintype.card J+w*q)),
      ∀i j,φ i=φ j→∃v p,X i-X j=M.source a v D+point (rotor hm hl ha hs.toHand) p:=by
  have hT:=hs.opposite ht hr ho
  obtain ⟨D,hD,hDthin,hDlog⟩:=Kernel.integral sample hs mark hζ hf hfix hd hx hZ hr hm hl e
  have hh:=Kernel.weight_signal hs mark hζ ha hr hmiddle
  refine ⟨D,hD,hDthin,hDlog,hh,M.panel hm hl ha hs.toHand ht ho (g:=z) (f:=z)
    (by rw [hz,hmiddle]) (by rw [resonance hs ht hr ho hz,hmiddle]) D Y U W hU hW ?_ ?_ X hX he⟩
  · intro v hv l hl' h
    apply hu v hv l hl'
    have hdiv:=M.source_signal hm hl ha hs.toHand (v-l) D mark hζ hx hDlog sample hZ
      r hmiddle hD hs.fixed hs.anti h
    rw [hh] at hdiv
    convert hdiv using 1
    ring
  intro v hv l hl' h
  apply hw v hv l hl'
  have hdiv:=M.source_signal hm hl ha ht (v-l) Y mark hζ hx hY sample hZ
    r hmiddle hy hT.fixed hT.anti h
  convert hdiv using 1
  ring

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
