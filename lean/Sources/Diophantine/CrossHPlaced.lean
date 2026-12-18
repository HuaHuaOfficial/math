import DotsCrossHBeam

/-! Odd decomposition elements act trivially on the two-power tower. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
open DotsCT.Repair (odd_digit TopOdd odd_nhds)
variable {g:Γ K}
theorem odd_involution [CharZero K] (hg:g∈TopOdd (Γ K)) (P:Geom m D)
    (hp:act m D g (act m D g P)=P) :
    act m D g P=P := by
  obtain ⟨k,⟨j,hk⟩,he⟩:=odd_nhds hg (geom_local P 1)
  have hs (i:ℕ) : act m D ((g^2)^i) P=P:=by
    induction i with
    | zero => rw [pow_zero,act_one]
    | succ i ih => rw [pow_succ',act_mul,ih,sq,act_mul,hp]
  dsimp only at he
  rw [hk,pow_succ',pow_mul,act_mul,hs,act_one] at he
  exact he

variable [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0)
include hm hl hd

theorem odd_binary (hg:g∈TopOdd (Γ K)) (P:Geom m D) (hP:P+P=0) :
    act m D g P=P := geom_fixed_of_two hm hd hl P hP g

theorem odd_fixed (hg:g∈TopOdd (Γ K)) {P:Geom m D} (hP:(2:ℕ)^a • P=0) :
    act m D g P=P := by
  let f:Geom m D→+Geom m D:={toFun:=act m D g,map_zero':=act_zero g,map_add':=act_add g}
  induction a generalizing P with
  | zero => rw [pow_zero,one_smul] at hP;rw [hP,act_zero]
  | succ a ih =>
    rw [pow_succ,mul_smul] at hP
    have he:f ((2:ℕ) • P)=(2:ℕ) • P:=ih hP
    let Q:=f P-P
    have hq:Q+Q=0:=by
      rw [←two_smul ℕ]
      change (2:ℕ) • (f P-P)=0
      rw [smul_sub,←map_nsmul,he,sub_self]
    have hq':f Q=Q:=odd_binary hm hl hd hg Q hq
    have h:f P=Q+P:=(sub_add_cancel (f P) P).symm
    apply odd_involution hg
    change f (f P)=P
    rw [h,map_add,hq',h,←add_assoc,hq,zero_add]

theorem odd_orbit (hx:Continuous ξ) (hy:Continuous ζ)
    (ht:a+(b+1)≤h) (hn:a+(n+1)≤h) (hg:g∈TopOdd (Γ K)) :
    (orbit ξ ζ ht hn g:EndSlot m D a b n)=1 := by
  apply LinearMap.ext
  intro x
  change ((1+Artin.S)^project ξ g) (((1+W)^project ζ g) (σact g x))=x
  have hz:(1:Digit h).toAdd.val=0:=ZMod.val_zero
  simp only [Artin.project,odd_digit hx hg,odd_digit hy hg,hz]
  rw [pow_zero,pow_zero]
  apply Subtype.ext
  funext i j
  exact odd_fixed hm hl hd hg (x.property.1 i j)

#print axioms DotsLift.CrossPrime.Triad.Repair.odd_involution
#print axioms DotsLift.CrossPrime.Triad.Repair.odd_binary
#print axioms DotsLift.CrossPrime.Triad.Repair.odd_fixed
#print axioms DotsLift.CrossPrime.Triad.Repair.odd_orbit
end DotsLift.CrossPrime.Triad.Repair
end

/-! CP1730–1741. All genuine residual rows descend unchanged across
the odd quotient, including their chosen zero at the strict place. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace DotsLift.CrossPrime.Triad.Repair
open AstraSelmer (Γ Ω ι Quad Cuts resGal)
open G5.AstraOnePlace DotsCT.Block DotsLift.CrossPrime.Triad.Artin DotsLift.CrossPrime.Triad.Relative
open DotsCurve.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {m D:K} {a b n l h d:ℕ}
  {ξ ζ:Γ K→*Digit h} {R:Window (Γ K)}
variable {I:Set (Γ K)} {F:K→+*ℚ_[2]}

open DotsCT.Repair (placed TopOdd odd_nhds)
theorem odd_rows [CharZero K] (ht:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (x:Soc m D (project ξ) (project ζ) I F a b n)
    {g:Γ K} (hg:g∈TopOdd (Γ K))
    (he:(orbit ξ ζ ht hn g:EndSlot m D a b n)=1) : x.val.val g=0 := by
  obtain ⟨_,hh,_,_⟩:=(straight ξ ζ ht hn x.val).property
  let f:=asSlot ξ ζ x.val
  have hl:Loc f:=(straight ξ ζ ht hn x.val).property.1
  have ha (s t:Γ K) : f (s*t)=f s+orbit ξ ζ ht hn s (f t):=hh s t
  have h0:f 1=0:=by
    have h0:=ha 1 1
    rw [one_mul,map_one,one_apply_eq_self] at h0
    exact (add_left_cancel ((add_zero _).trans h0)).symm
  have hpow (r:ℕ) : f (g^r)=r • f g:=by
    induction r with
    | zero => rw [pow_zero,h0,zero_smul]
    | succ j ih => rw [pow_succ',ha,he,one_apply_eq_self,ih,add_smul,one_smul,add_comm]
  obtain ⟨r,⟨k,hk⟩,hr⟩:=odd_nhds hg (hl 1)
  have h2:(2:ℕ) • f g=0:=by
    rw [two_smul]
    apply Subtype.ext
    funext i j
    exact two x g i j
  rw [hpow,hk,add_smul,one_smul,mul_comm 2,mul_smul,h2,smul_zero,zero_add,h0] at hr
  have eg:=congrArg Subtype.val hr
  exact eg

theorem placed_rows [CharZero K] (ht:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (hA:Admits (placed I F) (orbit (m:=m) (D:=D) ξ ζ ht hn))
    (x:Soc m D (project ξ) (project ζ) I F a b n) :
    (∀g∈(placed I F).strict,x.val.val g=0) ∧ (∀g∈(placed I F).outside,x.val.val g=0) := by
  obtain ⟨_,_,_,hi,hf,_⟩:=x.val.property
  constructor
  · rintro _ ⟨σ,rfl⟩
    exact hf σ
  rintro g (hg|hg)
  · exact hi g hg
  exact odd_rows ht hn x hg (hA.fixed g (Or.inr hg))

theorem placement [CharZero K] (hm:m≠0) (hl:m≠D) (hd:D≠0)
    (hx:Continuous ξ) (hy:Continuous ζ)
    (ht:a+(b+1)≤h) (hn:a+(n+1)≤h)
    (hi:∀g∈I,(orbit ξ ζ ht hn g:EndSlot m D a b n)=1) :
    Admits (placed I F) (orbit (m:=m) (D:=D) ξ ζ ht hn) :=
  ⟨fun g hg=>Or.elim hg (hi g) (odd_orbit hm hl hd hx hy ht hn),
    orbit_local ξ ζ ht hn hx hy⟩

#print axioms DotsLift.CrossPrime.Triad.Repair.odd_rows
#print axioms DotsLift.CrossPrime.Triad.Repair.placed_rows
#print axioms DotsLift.CrossPrime.Triad.Repair.placement
end DotsLift.CrossPrime.Triad.Repair
end
