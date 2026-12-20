import ReciprocalSums.DescentCohomology.CTTone
import ReciprocalSums.DescentCohomology.CTPortage
import ReciprocalSums.DescentCohomology.CTLocalPrice
import ReciprocalSums.DescentCohomology.CTPhase
import ReciprocalSums.Descent.SplitPrimes.Board
import ReciprocalSums.Descent.SplitPrimes.Convolution

/-!
# A single signed clock at both the geometric and global addresses
The vertical address is reversed before division. Its action on the
geometric table and on both dyadic branches is proved, not transferred
from an abstract isomorphic group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver CM.AxisPair ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {h r e n K:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F:cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {ξ:cutGroup χ→*Digit h}

def inverse_address (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (ψ:(cutField χ).fixingSubgroup→*Digit h) :
    Γ (cutField χ)→*Digit h:=(ψ.comp ρ)⁻¹

theorem direct_near (hρ:Continuous ρ) (hs:Signed r s ψ) :
    Loc (ψ.comp ρ):=by
  have h:IsLocallyConstant (ψ.comp ρ) :=
    fun U=>(hs.1.comp hρ).isOpen_preimage U (isOpen_discrete _)
  exact (IsLocallyConstant.iff_eventually_eq _).mp h

theorem inverse_near (hρ:Continuous ρ) (hs:Signed r s ψ) :
    Loc (inverse_address ρ ψ):=by
  intro σ
  exact (direct_near hρ hs σ).mono fun τ ht=>congrArg (fun x:Digit h=>x⁻¹) ht

theorem direct_dual (hρ:Continuous ρ) (hs:Signed r s ψ) (hh:e+n≤h) :
    Dual ⊤ (dial (ψ.comp ρ)) (dial (inverse_address ρ ψ)) n e:=by
  apply dual_pair (fun σ=>(ψ (ρ σ)).toAdd) hh
  · intro σ
    exact (direct_near hρ hs σ).mono fun τ ht=>congrArg Multiplicative.toAdd ht
  intro σ _ τ _
  rw [map_mul,map_mul]
  rfl

def local_axis (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup)
    (ψ:(cutField χ).fixingSubgroup→*Digit h)
    (F:cutField χ→+*k) : Γ k→*Digit h:=(ψ.comp ρ).comp (resGal F).toMonoidHom

theorem axis_near (hρ:Continuous ρ) (hs:Signed r s ψ) (F:cutField χ→+*k) :
    IsLocallyConstant (local_axis ρ ψ F) ∧ IsLocallyConstant ((local_axis ρ ψ F)⁻¹):=by
  have hc:Continuous (local_axis ρ ψ F):=
    (hs.1.comp hρ).comp (resGal F).continuous
  constructor
  · exact fun U=>hc.isOpen_preimage U (isOpen_discrete _)
  exact fun U=>hc.isOpen_preimage {z|z⁻¹∈U} (isOpen_discrete _)

theorem axis_tame (he:Intertwines i ρ) (ha:Aligned i F b₀)
    (hs:Signed r s ψ) (hr:Odd r) (σ:Γ k) (hσ:σ∈inertia) :
    local_axis ρ ψ F σ=1:=by
  apply hs.2.2.1
  have hg:AtInertia 2 (ρ (resGal F σ)).val:=by
    rw [←ha.restrict he σ]
    exact local_inertia b₀ hσ
  obtain ⟨Q,hQ,hc,hg⟩:=hg
  refine ⟨Q,hQ,?_,hg⟩
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast,CharP.cast_eq_zero_iff _ 2]
  obtain ⟨a,ha⟩:=hr
  omega

theorem axis_at (he:Intertwines i ρ) (ha:Aligned i F b₀)
    (hχ:LocalTwo.Splits χ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y) :
    local_axis ρ ψ F=branchMap hχ b₀ ξ:=by
  apply MonoidHom.ext
  intro σ
  exact hv (ρ (resGal F σ)) ⟨_,cut_send hχ b₀ σ⟩ (ha.restrict he σ).symm

theorem outside_tone (sm:Sample K ε m) (he:Intertwines i ρ)
    (hb:divisors (Geometry.bad m)⊆S) (hs:Signed r s ψ)
    (d:Index h→Geom (m:cutField χ))
    (hd:∀σ j,act (m:cutField χ) σ (((2:ℕ)^e • d) j)=
       ((2:ℕ)^e • d) (j+(inverse_address ρ ψ σ).toAdd))
    (n:ℕ) (σ:Γ (cutField χ)) (hσ:σ∈outside ρ r S) :
    paint (m:cutField χ) (dial (inverse_address ρ ψ)) h n d σ=0:=by
  obtain ⟨Q,hQ,hv,hg⟩:=hσ.1
  have ht:ψ (ρ σ)=1:=hs.2.2.1 _ ⟨Q,hQ,fun w=>hv (Q.mul_mem_left _ w),hg⟩
  have ha:dial (inverse_address ρ ψ) σ=0:=by
    change ((ψ (ρ σ))⁻¹).toAdd.val=0
    rw [ht,inv_one]
    exact ZMod.val_zero
  have hz:charge (m:cutField χ) (dial (inverse_address ρ ψ)) h σ d=0:=by
    funext j
    have hv:=dial_kill hd σ j
    change (2:ℕ)^e • (act (m:cutField χ) σ (d (j-dial (inverse_address ρ ψ) σ))-d j)=0 at hv
    change act (m:cutField χ) σ (d (j-dial (inverse_address ρ ψ) σ))-d j=0
    rw [ha,Nat.cast_zero,sub_zero] at hv ⊢
    obtain ⟨P,hP⟩:=(here_exact i m).surjective (d j)
    rw [←hP,←here_act he,←map_sub] at hv ⊢
    have hd':(2:ℕ)^e • (act m (ρ σ).val P-P)=0:=
      (here_exact i m).injective (by rw [map_nsmul,hv,map_zero])
    rw [Clocks.off_difference sm hb hσ P hd',map_zero]
  change read n (charge (m:cutField χ) (dial (inverse_address ρ ψ)) h σ d)=0
  rw [hz,map_zero]

end ReciprocalSums.DescentCohomology.Bank.FiniteRow
end

/-! # The marked reverse table before taking its Kummer cocycle -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver CM.AxisPair ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary.Port ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.ResidualRepresentations ReciprocalSums.OnePlace
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m ε:ℚ} {h r e n K:ℕ} {S:Finset ℕ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F:cutField χ→+*k} {b₀:GI} {g:Γ k}
    {ψ:(cutField χ).fixingSubgroup→*Digit h} {s:(cutField χ).fixingSubgroup}
    {ξ:cutGroup χ→*Digit h}

variable {V:Index h→Geom m}

def tuned (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (a:Index h)
    (V:Index h→Geom m) : Index h→Geom (m:cutField χ):=
  here i m ∘ Solving.charge (table a) (fun j=>V (-j))

theorem tuned_shift (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act m w.val (V j)=V (j+(ξ w).toAdd))
    (a:Index h) (σ:Γ (cutField χ)) (j:Index h) :
    act (m:cutField χ) σ (tuned i a V j)=tuned i a V (j+(inverse_address ρ ψ σ).toAdd):=by
  let w:cutGroup χ:=⟨(ρ σ).val,by rw [←cut_fixing];exact (ρ σ).property⟩
  have hx:ψ (ρ σ)=ξ w:=hv _ _ rfl
  unfold tuned
  rw [Function.comp_apply,←here_act he]
  change here i m (actHom m w.val (Solving.charge (table a) (fun j=>V (-j)) j))=
    here i m (Solving.charge (table a) (fun j=>V (-j)) (j+(-(ψ (ρ σ)).toAdd)))
  rw [hx,Solving.charge_map]
  congr 1
  unfold Solving.charge
  apply Finset.sum_congr rfl
  intro l _
  change table a l • act m w.val (V (-(j-l)))=table a l • V (-(j+(-(ξ w).toAdd)-l))
  rw [hV,show -(j+(-(ξ w).toAdd)-l)=-(j-l)+(ξ w).toAdd by abel]

theorem tuned_at (he:Intertwines i ρ) (ha:Aligned i F b₀)
    (hχ:LocalTwo.Splits χ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act m w.val (V j)=V (j+(ξ w).toAdd)) (g:Γ k) :
    place m F ∘ tuned i (-(local_axis ρ ψ F g).toAdd) V=
      mark g ∘ (fun j=>branchAt m b₀ (V (-j))):=by
  have hr:∀w:cutGroup χ,∀j,act m w.val (V (-j))=V (-(j+((ξ⁻¹) w).toAdd)):=by
    intro w j
    change act m w.val (V (-j))=V (-(j+(-(ξ w).toAdd)))
    rw [hV,neg_add,neg_neg]
  rw [axis_at he ha hχ hv]
  have hx:=table_branch (u:=ξ⁻¹) (Y:=fun j=>V (-j)) hχ b₀ g hr
  funext j
  rw [Function.comp_apply,tuned,Function.comp_apply,←ha.point]
  exact congrFun hx j

theorem tuned_killed {a v:ℕ} (i:AA ≃ₐ[cutField χ] Ω (cutField χ))
    (d:Index h) (hx:a • ((2:ℕ)^v • ∑j,V j)=0) :
    a • ((2:ℕ)^v • ∑j,tuned i d V j)=0:=by
  have hn:(∑j:Index h,V (-j))=∑j,V j:=Equiv.sum_comp (Equiv.neg (Index h)) V
  simp only [tuned,Function.comp_apply]
  rw [←map_sum,Solving.charge_total,hn,←map_nsmul,←map_nsmul,
    smul_comm ((2:ℕ)^v) (∑j,table d j),smul_comm a (∑j,table d j),hx,smul_zero,map_zero]

theorem tuned_total (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act m w.val (V j)=V (j+(ξ w).toAdd))
    (a:Index h) (σ:Γ (cutField χ)) :
    act (m:cutField χ) σ (∑j,tuned i a V j)=∑j,tuned i a V j:=by
  change actHom (m:cutField χ) σ (∑j,tuned i a V j)=_
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun j _=>tuned_shift he hv hV a σ j)).trans
    (Equiv.sum_comp (Equiv.addRight (inverse_address ρ ψ σ).toAdd) (tuned i a V))

theorem lifted (sm:Sample K ε m) (e:ℕ) (Y:Index h→Geom (m:cutField χ)) :
    ∃d:Index h→Geom (m:cutField χ), (2:ℕ)^e • d=Y:=by
  have hm:(m:cutField χ)≠0:=by exact_mod_cast sm.gates.1.ne'
  have hl:(m:cutField χ)≠1:=by exact_mod_cast sm.gates.2.1.ne
  let f:=ReciprocalSums.Selmer.geometric_half hm hl
  exact ⟨fun j=>Integral.halves f (Y j) e,funext fun j=>Integral.many f (Y j) e⟩

theorem lifted_at {d:Index h→Geom (m:cutField χ)} (he:Intertwines i ρ)
    (hv:∀ (x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→ψ x=ξ y)
    (hV:∀w:cutGroup χ,∀j,act m w.val (V j)=V (j+(ξ w).toAdd))
    {a:Index h} (hd:(2:ℕ)^e • d=tuned i a V) (F:cutField χ→+*k) :
    Shift ((local_axis ρ ψ F)⁻¹) ((2:ℕ)^e • (place m F ∘ d)):=by
  intro σ j
  simp only [Pi.smul_apply,Function.comp_apply,←map_nsmul,←place_act]
  have hd':∀j,(2:ℕ)^e • d j=tuned i a V j:=fun j=>congrFun hd j
  rw [hd',hd',tuned_shift he hv hV]
  rfl

end ReciprocalSums.DescentCohomology.Bank.FiniteRow
end
