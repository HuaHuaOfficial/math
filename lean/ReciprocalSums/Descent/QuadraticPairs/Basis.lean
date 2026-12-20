import ReciprocalSums.Descent.QuadraticPairs.Shifts
import ReciprocalSums.Descent.QuadraticPairs.Signal

/-! An explicit generating test for the ordinary side. We antisymmetrize
the chosen roots, so the integral signal is exactly eight. This test
works with an arbitrary Frobenius translation of order dividing 2^h. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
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
def sectionWeights (s:G→I) (g:ZMod (2^n)→G) (r:I) (t:ZMod (2^n)) (i:I):O:=
  pulse s g t i-pulse s g t (i-r)

lemma woven (s:G→I) (g:ZMod (2^n)→G) (r:I) (i:I) (f:G) (x:L) (h:ℕ) (ζ:A) :
    High.cloud g ζ (fun t=>weave f x (2^h) (s f)
      (fun j=>(sectionWeights s g r t j:k)) i)=
      sectionAt s g f x h ζ i-sectionAt s g f x h ζ (i-r):=by
  have hw (t:ZMod (2^n)) :
      weave f x (2^h) (s f) (fun j=>(sectionWeights s g r t j:k)) i=
        weave f x (2^h) (s f) (fun j=>(pulse s g t j:k)) i-
        weave f x (2^h) (s f) (fun j=>(pulse s g t j:k)) (i-r):=by
    simp only [weave,cluster,sectionWeights,PadicInt.coe_sub,map_sub,mul_sub,
      Finset.sum_sub_distrib,show ∀z:I,i-z-r=i-r-z from by intro;abel]
  have ht (x y:L): ((x-y:L):A)=(x:A)-(y:A):=rfl
  simp only [sectionAt,High.cloud,hw,ht,sub_mul,Finset.sum_sub_distrib]

lemma weight_signal [Fintype I] (hs:Axis s r ζ) (mark:High.Mark ζ u g)
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) (ha:Wave e a) (he:r+r=0) (hr:a r= -1) :
    signal a (sectionWeights s g r)=8:=by
  have aux (t:ZMod (2^n)) :
      (∑i,sectionWeights s g r t i • a i)=
        (2:O) • a (s (g t))-(2:O) • a (s (g t)+r):=by
    simp only [sectionWeights,sub_smul,Finset.sum_sub_distrib,pulse,sub_eq_iff_eq_add]
    simp [ite_smul]
  rw [signal]
  simp only [ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.principal,sub_smul,Finset.sum_sub_distrib]
  rw [aux,aux,hs.identity mark hζ,hs.upper mark hζ,zero_add,he,ha.origin,hr,
    Algebra.smul_def,Algebra.smul_def,map_ofNat]
  ring

lemma section_lift (sample:Sample K ε m) (hs:Axis s r ζ)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z) :
    ∃P:I→Geom (m:k), (∀i,thin m (P i)) ∧
      (∀σ i,act (m:k) σ (P i)=P (i+s σ)) ∧
      ∀i,evaluate2 (sectionAt s g f x h ζ i)=Z (local_view m (P i)):=by
  choose P hp using fun i=>(log_exp sample hZ (bound hζ s g hx i)).exists
  refine ⟨P,fun i=>(hp i).1,fun σ i=>?_,fun i=>(hp i).2.symm⟩
  apply thin_unique sample hZ (thin_move σ (hp i).1) (hp _).1
  rw [←log_action hZ (hp i).1 (hp i).2.symm,transport hs mark hζ hf hfix hd hx,(hp _).2]

theorem integral (sample:Sample K ε m) (hs:Axis s r ζ)
    (mark:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hf:cyclo 2 f) (hfix:f ζ=ζ) (hd:(2:ℕ)^h • s f=0)
    (hx:Normal f (2^h) x) (hZ:NormalLog (m:=m) Z)
    (he:r+r=0) (hm:(m:k)≠0) (hl:(m:k)≠1) (e:ℕ) :
    ∃D:Board (m:k) s e, (∀i,D.val (i-r)= -D.val i) ∧
      (∀i,thin m ((2:ℕ)^e • D.val i)) ∧
      CloudLog m g ζ Z f x h (s f) (fun i=>(2:ℕ)^e • D.val i) (sectionWeights s g r):=by
  obtain ⟨P,hp,hshift,hh⟩:=section_lift sample hs mark hζ hf hfix hd hx hZ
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
    exact diff_small sample (hp i) (hp _)
  intro i
  change _=Z (local_view m ((2:ℕ)^e • D i))
  rw [hD,woven,map_sub,map_sub,map_sub,hh,hh]

end Kernel
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
