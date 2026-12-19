import ReciprocalSums.PrimeSelection.CrossPFreeOdd
import ReciprocalSums.PrimeSelection.CrossPCeiling
import ReciprocalSums.DescentCohomology.CTPortage
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad Cuts resGal)
open Artin (act act_zero act_one act_mul)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups
open Filter ReciprocalSums.DescentCohomology.Tame
open NumberField ReciprocalSums.DescentCohomology.Repair ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.Bank (real_zero toll reached)
open scoped Pointwise Classical Topology ReciprocalSums.EllipticCurves.Center.System
variable {α β:ℚ} {χ:Quad ℚ} {e r c p ℓ:ℕ} {S:Finset ℕ}

structure Portage (α β:ℚ) (χ:Quad ℚ) (S:Finset ℕ) (r e:ℕ) (y:GI→Geom α β) : Prop where
  zero : ∀σ,χ σ≠1→y σ=0
  sum : ∀σ∈cutGroup χ,∀τ∈cutGroup χ,y (σ*τ)=act α β σ (y τ)+y σ
  seen : Loc y
  cap : ∀σ,(2:ℕ)^e • y σ=0
  away : ∀σ∈cutGroup χ,Off (2*(r:ZI)) σ→(∀q∈S,¬AtInertia q σ)→y σ=0

variable {y:GI→Geom α β}

theorem Portage.one (h:Portage α β χ S r e y) : y 1=0:=by
  have h0:=h.sum 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
  rw [one_mul,act_one] at h0
  exact add_left_cancel (h0.symm.trans (add_zero (y 1)).symm)

theorem Portage.off_prime [hp:Fact p.Prime] (h:Portage α β χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (ho:p≠2) (hn:p∉S) (hr:¬p∣r)
    {x:GI} (hx:x∈cutGroup χ) (hi:AtInertia p x) : y x=0:=by
  obtain ⟨Q,hQ,hq,hx'⟩:=hi
  have hp2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hnr:(2:ZI)*r∉Q:=by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_mul,map_ofNat,map_natCast]
    exact mul_ne_zero (by simpa using mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p 2).mp hp2)
      (mt (CharP.cast_eq_zero_iff (ZI ⧸ Q) p r).mp hr)
  by_cases ha:∀q∈S,¬AtInertia q x
  · exact h.away _ hx ⟨Q,hQ,hnr,hx'⟩ ha
  push Not at ha
  obtain ⟨l,hl,hl'⟩:=ha
  obtain ⟨v,s,hv,hs,hw⟩:=turn_prime ho Q hρ
  have eq {g:GI} {q:ℕ} (aq:q∈S) (ag:AtInertia q g) : g • v=v :=
    prime_away (p:=p) (hS q aq).1 (fun hq=>hn (hq ▸ aq)) ag hv
  have cut (g:GI) (hg:g∈cutGroup χ) (hy:InQ Q g) (hb:g • v≠v) : y g=0:=
    h.away g hg ⟨Q,hQ,hnr,hy⟩ (fun _ hk hky=>hb (eq hk hky))
  have hm:(ρ s).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ s).property
  have hz:=cut _ ((cutGroup χ).mul_mem hm hx) (atInertia_mul Q hs hx')
    (by rw [mul_smul,eq hl hl'];exact hw)
  rw [h.sum _ hm _ hx,cut _ hm hs hw,add_zero] at hz
  have hz':=congrArg (act α β (ρ s).val⁻¹) hz
  rw [←act_mul,inv_mul_cancel,act_one,show act α β (ρ s).val⁻¹ 0=0 from map_zero (G5.CTSk.actHom (stable α β) (ρ s).val⁻¹)] at hz'
  exact hz'


theorem Portage.odd_branch [hp:Fact p.Prime] [Fact r.Prime]
    (sm:RadicalFrame α β) (h:Portage α β χ S r e y)
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup} (hρ:Function.Surjective ρ)
    (hS:∀q∈S,q.Prime ∧ ¬q∣2) (hB:divisors (Geometry.bad α β)⊆S)
    (hc:Ceiling α β χ S r c) (ho:p≠2) (a:GI) :
    ∃P:Geom (α:ℚ_[p]) (β:ℚ_[p]), ∀σ:Γ ℚ_[p],χ (resGal (Rat.castHom ℚ_[p]) σ)=1→
      act (α:ℚ_[p]) (β:ℚ_[p]) σ P-P=
        (diagram α β).r (vertex p)
          (act α β a ((toll c • y) (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*a))) := by
  let A:=a⁻¹
  let U:Subgroup (Γ ℚ_[p]):=(cutGroup χ).comap (atVertex p A).toMonoidHom
  have ou:IsOpen (U:Set (Γ ℚ_[p])):=(cut_open χ).preimage (atVertex p A).continuous
  let z:Γ ℚ_[p]→Geom α β:=fun g=>y (atVertex p A g)
  have hz (g:Γ ℚ_[p]) (hg:g∈U) (f:Γ ℚ_[p]) (hf:f∈U) :
      z (g*f)=z g+act α β (atVertex p A g) (z f):=by
    dsimp only [z]
    rw [map_mul,h.sum (atVertex p A g) hg (atVertex p A f) hf,add_comm]
  have hl:Loc z:=fun g=>((atVertex p A).continuous.tendsto g).eventually (h.seen _)
  have hU (σ:Γ ℚ_[p]) (hs:χ (resGal (Rat.castHom ℚ_[p]) σ)=1):σ∈U:=by
    change χ (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*(a⁻¹)⁻¹)=1
    rw [inv_inv,System.conj_sign,hs]
  have heq (σ:Γ ℚ_[p]) : toll c • put α β p A (z σ)=
      (diagram α β).r (vertex p)
        (act α β a ((toll c • y) (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*a))) := by
    rw [←map_nsmul]
    change (diagram α β).r (vertex p)
      (act α β (a⁻¹)⁻¹ (toll c • y (a⁻¹*resGal (Rat.castHom ℚ_[p]) σ*(a⁻¹)⁻¹)))=_
    rw [inv_inv]
    rfl
  by_cases hh:p∈S ∨ p=r
  · have ha:(α:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr (sm.pos.trans sm.lt).ne'
    have hm:(β:ℚ_[p])≠0:=Rat.cast_ne_zero.mpr sm.pos.ne'
    have hl':(α:ℚ_[p])≠(β:ℚ_[p]):=Rat.cast_injective.ne sm.lt.ne.symm
    have hw:=open_price p ho ou ha hm hl' (hc p hh ho A e)
    obtain ⟨P,_,hP⟩:=hw (fun g=>put α β p A (z g))
      (fun g hg f hf=>by
        rw [hz _ hg _ hf,map_add]
        exact congrArg (fun T => put α β p A (z g) + T) (put_act A g (z f)))
      (fun g _=>by rw [←map_nsmul,show (2:ℕ)^e • z g=0 from h.cap _,map_zero])
      (fun g=>(hl g).mono fun _ hv=>congrArg (put α β p A) hv)
    exact ⟨P,fun σ hs=>(hP σ (hU σ hs)).trans (heq σ)⟩
  push Not at hh
  have hr:¬p∣r:=mt (Nat.prime_dvd_prime_iff_eq hp.out Fact.out).mp hh.2
  have h2:¬p∣2:=mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  have hb:¬p∣Geometry.bad α β:=fun hv=>hh.1 (hB (Finset.mem_erase.mpr
    ⟨ho,Nat.mem_primeFactors.mpr ⟨hp.out,hv,Geometry.bad_ne sm⟩⟩))
  obtain ⟨d,hd⟩:=constant_place sm χ p ho
  obtain ⟨P,hP⟩:=unramified (e:=e) sm h2 hb ou A (hd A) (fun g:U=>z g.val)
    (fun g f=>hz g.val g.property f.val f.property)
    (fun _=>h.cap _)
    (fun g=> (continuous_subtype_val.tendsto g).eventually (hl g.val))
    (fun g hg=>h.off_prime hρ hS ho hh.1 hr g.property hg)
  refine ⟨toll c • P,fun σ hs=>?_⟩
  rw [←heq,←hP ⟨σ,hU σ hs⟩,smul_sub]
  exact congrArg (fun T=>T-toll c • P) (map_nsmul (G5.CTSk.actHom (stable (α:ℚ_[p]) (β:ℚ_[p])) σ) (toll c) P)


end ReciprocalSums.CrossPrime.Triad.Bank
end
