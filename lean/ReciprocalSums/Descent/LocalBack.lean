import ReciprocalSums.Descent.LocalPlaces
import ReciprocalSums.LocalOperators.CarryAll
import ReciprocalSums.DescentCohomology.CTScalar
import ReciprocalSums.RayClassGroups.Support

/-! Return from the cut-field clocks to the rational absolute group
without changing either chosen localization or its coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Port
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Carrier ReciprocalSums.WeilPairing.Clock
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups IntermediateField WeierstrassCurve Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {m:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F : cutField χ→+*k} {a:G} {n e:ℕ}
    {x:Row (m:cutField χ)} {s t:Γ (cutField χ)→ℕ}

structure Anchor (χ:Quad ℚ) (ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup) where
  pull : G→Γ (cutField χ)
  cont : Continuous pull
  on_cut : ∀g∈cutGroup χ,(ρ (pull g)).val=g
  back : ∀σ:Γ (cutField χ), pull (ρ σ).val=σ
  mul : ∀g∈cutGroup χ,∀u∈cutGroup χ,pull (g*u)=pull g*pull u

theorem anchor (he:Intertwines i ρ) (hc:Continuous ρ) : Nonempty (Anchor χ ρ):=by
  obtain ⟨u,hu,_,hr⟩:=change_cut he hc
  let p:=u ∘ pin (cutGroup χ)
  have hp (g:G) (hg:g∈cutGroup χ) : (ρ (p g)).val=g:=by
    rw [show p g=u (pin _ g) from rfl,pin_of _ g hg]
    exact hr ⟨g,hg⟩
  refine ⟨⟨p,hu.comp (near_pin _ (Center.cut_open χ)),hp,?_,?_⟩⟩
  · intro σ
    have h:(ρ σ).val∈cutGroup χ:=by rw [←cut_fixing];exact (ρ σ).property
    exact he.bijective.1 (Subtype.ext (hp _ h))
  intro g hg f hf
  apply he.bijective.1
  apply Subtype.ext
  rw [hp _ ((cutGroup χ).mul_mem hg hf),map_mul,Subgroup.coe_mul,hp g hg,hp f hf]

def abroad (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ) :
    Geom (m:cutField χ)→+Geom m:=
  pointHom i.symm.toRingHom (by simp)

theorem here_abroad (P:Geom (m:cutField χ)) : here i m (abroad i m P)=P:=by
  have h₁:i.toRingHom (ι ℚ m)=ι (cutField χ) (m:cutField χ):=by simp
  have h₂:i.symm.toRingHom (ι (cutField χ) (m:cutField χ))=ι ℚ m:=by simp
  change onPoints i.toRingHom h₁ (onPoints i.symm.toRingHom h₂ P)=P
  cases P with
  | zero=>rfl
  | some x y h=>
    rw [onPoints_some,onPoints_some,Affine.Point.some.injEq]
    exact ⟨i.apply_symm_apply x,i.apply_symm_apply y⟩

theorem abroad_act (he:Intertwines i ρ) (σ:Γ (cutField χ)) (P:Geom (m:cutField χ)) :
    abroad i m (act (m:cutField χ) σ P)=act m (ρ σ).val (abroad i m P):=by
  have h₂:i.symm.toRingHom (ι (cutField χ) (m:cutField χ))=ι ℚ m:=by simp
  have h (x:Ω (cutField χ)):i.symm (σ x)=(ρ σ).val (i.symm x):=by
    apply i.injective
    rw [he,i.apply_symm_apply,i.apply_symm_apply]
  change onPoints i.symm.toRingHom h₂ (act _ σ P)=act _ _ (onPoints i.symm.toRingHom h₂ P)
  cases P with
  | zero=>rfl
  | some x y _=>
    rw [act_some,onPoints_some,onPoints_some,act_some,Affine.Point.some.injEq]
    exact ⟨h x,h y⟩

variable (A:Anchor χ ρ)

def returnRow (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (m:ℚ)
    (A:Anchor χ ρ) (x:Row (m:cutField χ)) : Row m :=
  fun g j=>abroad i m (x (A.pull g) j)

theorem ready_home (he:Intertwines i ρ) (hx:Ready ⊤ t n e x) :
    Ready (cutGroup χ) (t ∘ A.pull) n e (returnRow i m A x):=by
  refine ⟨fun g _=>?_,fun j g=>?_,fun g hg f hf=>?_⟩
  · have h:=hx.support (A.pull g) (Subgroup.mem_top _)
    refine ⟨fun j hj=>?_,fun j=>?_⟩
    · exact (congrArg (abroad i m) (h.tail j hj)).trans (map_zero _)
    exact (map_nsmul (abroad i m) _ _).symm.trans
      ((congrArg (abroad i m) (h.kill j)).trans (map_zero _))
  · exact (A.cont.continuousAt.eventually (hx.loc j (A.pull g))).mono fun y h=>
      congrArg (abroad i m) h
  funext j
  unfold returnRow
  rw [A.mul g hg f hf,hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
    Pi.add_apply,map_add,Pi.add_apply]
  simp only [skew_apply,Function.comp_apply,map_sum,map_nsmul,abroad_act he,A.on_cut g hg]

theorem dual_home (hs:Dual ⊤ t s n e) :
    Dual (cutGroup χ) (t ∘ A.pull) (s ∘ A.pull) n e:=by
  refine ⟨hs.loc.pre A.cont,fun g _=>hs.opp _ (Subgroup.mem_top _),?_⟩
  intro g hg f hf
  simp only [Function.comp_apply,A.mul g hg f hf]
  exact hs.comp _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem Aligned.at_return (ha:Aligned i F a) (he:Intertwines i ρ) (σ:Γ k) :
    A.pull (twistedRes dyad a⁻¹ σ)=resGal F σ:=by
  change A.pull (a⁻¹*resGal (Rat.castHom k) σ*(a⁻¹)⁻¹)=_
  rw [inv_inv,ha.restrict he,A.back]

theorem Aligned.place_row (ha:Aligned i F a) (he:Intertwines i ρ)
    (x:Row (m:cutField χ)) :
    pass dyad a⁻¹ (returnRow i m A x)=locate m F x:=by
  funext σ j
  change mapGeom (Rat.castHom k) m (act m (a⁻¹)⁻¹ (abroad i m
    (x (A.pull (twistedRes dyad a⁻¹ σ)) j)))=place m F (x (resGal F σ) j)
  rw [ha.at_return A he σ,inv_inv]
  change branchAt m a (abroad i m (x (resGal F σ) j))=_
  rw [ha.point,here_abroad]

theorem Aligned.place_clock (ha:Aligned i F a) (he:Intertwines i ρ)
    (t:Γ (cutField χ)→ℕ) :
    ((t ∘ A.pull) ∘ twistedRes dyad a⁻¹)=t ∘ resGal F:=
  funext fun σ=>congrArg t (ha.at_return A he σ)

open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.OnePlace ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary
variable {d r:ℕ} {S:Finset ℕ}

lemma relation_zero (hx:Ready ⊤ t n e x) : x 1=0:=by
  have h:=hx.law 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
  rw [one_mul] at h
  have he:skew (m:cutField χ) t n 1 (x 1)=0:=(add_right_cancel (h.symm.trans (zero_add _).symm))
  have ht:=hx.support 1 (Subgroup.mem_top _)
  have hstep:∀j:ℕ,(∀l:ℕ,j<l→x 1 l=0)→x 1 j=0:=by
    intro j hj
    by_cases hnj:n≤j
    · exact ht.tail j hnj
    have h₀:=congrFun he j
    rw [skew_apply,Finset.sum_eq_single 0] at h₀
    · simpa only [Nat.choose_zero_right,one_smul,add_zero,act_one,Pi.zero_apply] using h₀
    · intro l _ hne
      rw [hj _ (by omega),act_one,smul_zero]
    · intro h₁;exact (h₁ (Finset.mem_range.mpr (by omega))).elim
  suffices h:∀b j:ℕ,n≤j+b→x 1 j=0 from funext fun j=>h n j (by omega)
  intro b
  induction b with
  | zero=>intro j hj;exact ht.tail j (by omega)
  | succ b ih=>intro j hj;exact hstep j fun l hl=>ih l (by omega)

theorem cut_neutral (hx:Ready ⊤ t n e x) :
    ∃V:Subgroup (Γ (cutField χ)),∀g,g∈V↔x g=0:=by
  refine ⟨{ carrier:={g|x g=0}, mul_mem':=?_, one_mem':=relation_zero hx, inv_mem':=?_ },fun _=>Iff.rfl⟩
  · intro g u hg hu
    change x g=0 at hg
    change x u=0 at hu
    change x (g*u)=0
    rw [hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),hg,hu,map_zero,add_zero]
  intro g hg
  change x g=0 at hg
  change x g⁻¹=0
  have h:=hx.law g⁻¹ (Subgroup.mem_top _) g (Subgroup.mem_top _)
  rwa [inv_mul_cancel,relation_zero hx,hg,map_zero,zero_add,eq_comm] at h

theorem silent (hχ:Cuts (-(d:ℚ)) χ) (he:Intertwines i ρ)
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hx:Ready ⊤ t n e x)
    (hz:∀g∈outside ρ r S,x g=0) :
    ∀g∈plain ρ r S,x g=0:=by
  have hδ:∃δ:ZI,δ^2= -(d:ZI):=by
    obtain ⟨w,_,hw,_⟩:=hχ
    have h:w^2= -(d:AA):=by rw [hw,map_neg,map_natCast]
    have hi:IsIntegral ℤ w:=IsIntegral.of_pow (show 0<2 by decide)
      (h.symm ▸ (show IsIntegral ℤ (-(d:AA)) from (isIntegral_natCast d).neg))
    refine ⟨⟨w,hi⟩,?_⟩
    apply Subtype.ext
    change (algebraMap ZI AA) ((⟨w,hi⟩:ZI)^2)=(algebraMap ZI AA) (-(d:ZI))
    exact (map_pow (algebraMap ZI AA) (⟨w,hi⟩:ZI) 2).trans (h.trans
      ((map_neg (algebraMap ZI AA) (d:ZI)).trans (congrArg Neg.neg (map_natCast _ d))).symm)
  obtain ⟨δ,hδ⟩:=hδ
  have hb:=(cut_fixing χ).trans (cut_base hχ hδ).symm
  obtain ⟨V,hV⟩:=cut_neutral hx
  exact fun g hg=>(hV g).mp (off_generates he.bijective hS hδ hb
    (V:=V) (r:=r) (fun σ hσ=>(hV σ).mpr (hz σ hσ)) hg)

theorem vanish (hχ:Cuts (-(d:ℚ)) χ) (he:Intertwines i ρ) [Fact r.Prime]
    (hS:∀p∈S,p.Prime ∧ ¬p∣2) (hx:Ready ⊤ t n e x)
    (hz:∀g∈outside ρ r S,x g=0) (p:ℕ) [hp:Fact p.Prime]
    (hp₂:p≠2) (hps:p∉S) (hpr:p≠r) (g:G) (hg:g∈cutGroup χ) (hi:AtInertia p g) :
    returnRow i m A x g=0:=by
  have hn:¬p∣2*r*∏q∈S,q:=by
    intro h
    rcases hp.out.dvd_mul.mp h with h|h
    · rcases hp.out.dvd_mul.mp h with h|h
      · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out (Fact.out:r.Prime)).mp h)
    obtain ⟨q,hq,hd⟩:=(hp.out.prime.dvd_finsetProd_iff (fun q:ℕ=>q)).mp h
    exact hps (((Nat.prime_dvd_prime_iff_eq hp.out (hS q hq).1).mp hd).symm ▸ hq)
  have ht:A.pull g∈plain ρ r S:=by
    change Off (2*(r:ZI)*↑(∏q∈S,q)) (ρ (A.pull g)).val
    rw [A.on_cut g hg]
    have hπ:2*(r:ZI)*↑(∏q∈S,q)∣((↑(2*r*∏q∈S,q):ZI)^1):=by
      simp only [pow_one,Nat.cast_mul,Nat.cast_ofNat,dvd_refl]
    exact inertia_off hn hπ hi
  funext j
  exact (congrArg (abroad i m) (congrFun (silent hχ he hS hx hz _ ht) j)).trans (map_zero _)

end ReciprocalSums.EllipticCurves.Tower.Binary.Port
