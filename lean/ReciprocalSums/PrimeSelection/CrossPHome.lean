import ReciprocalSums.PrimeSelection.CrossPAbroad
import ReciprocalSums.PrimeSelection.CrossPSetup
import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.Descent.LocalBack
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.CrossPrime.Triad.Bank
open ReciprocalSums.Selmer (Γ Ω Quad Cuts resGal)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary (dyad)
open ReciprocalSums.EllipticCurves.Tower.Binary.Port (Aligned Anchor)
open Artin (act act_one act_mul)
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.WeilPairing ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups IntermediateField Filter
open scoped Classical Topology
local notation "k" => ℚ_[2]
variable {χ:Quad ℚ} {α β:ℚ}
    {i:AA ≃ₐ[cutField χ] Ω (cutField χ)}
    {ρ:Γ (cutField χ)→*(cutField χ).fixingSubgroup}
    {F : cutField χ→+*k} {a:GI} {n e:ℕ}
    {x:Row (α:cutField χ) (β:cutField χ)} {s t:Γ (cutField χ)→ℕ}

variable (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ)

def returnRow (i:AA ≃ₐ[cutField χ] Ω (cutField χ)) (α β:ℚ)
    (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (x:Row (α:cutField χ) (β:cutField χ)) : Row α β :=
  fun g j=>abroad i α β (x (A.pull g) j)

theorem ready_home (he:Intertwines i ρ) (hx:Ready ⊤ t n e x) :
    Ready (cutGroup χ) (t ∘ A.pull) n e (returnRow i α β A x):=by
  refine ⟨fun g _=>?_,fun j g=>?_,fun g hg f hf=>?_⟩
  · have h:=hx.support (A.pull g) (Subgroup.mem_top _)
    refine ⟨fun j hj=>?_,fun j=>?_⟩
    · exact (congrArg (abroad i α β) (h.tail j hj)).trans (map_zero _)
    exact (map_nsmul (abroad i α β) _ _).symm.trans
      ((congrArg (abroad i α β) (h.kill j)).trans (map_zero _))
  · exact (A.cont.continuousAt.eventually (hx.loc j (A.pull g))).mono fun y h=>
      congrArg (abroad i α β) h
  funext j
  unfold returnRow
  rw [A.mul g hg f hf,hx.law _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),
    Pi.add_apply,map_add,Pi.add_apply]
  simp only [skew_apply,Function.comp_apply,map_sum,map_nsmul,abroad_act he,A.on_cut g hg]

theorem place_row (ha:Aligned i F a) (A:ReciprocalSums.EllipticCurves.Tower.Binary.Port.Anchor χ ρ) (he:Intertwines i ρ)
    (x:Row (α:cutField χ) (β:cutField χ)) :
    (fun σ:Γ k=>fun j:ℕ=>Triad.place α β dyad a⁻¹
      (returnRow i α β A x (twistedRes dyad a⁻¹ σ) j))=
    (fun σ:Γ k=>fun j:ℕ=>convertAt α β F (x (resGal F σ) j)):=by
  funext σ j
  change (diagram α β).r dyad (act α β (a⁻¹)⁻¹ (abroad i α β
    (x (A.pull (twistedRes dyad a⁻¹ σ)) j)))=_
  rw [ha.at_return A he σ,inv_inv]
  change branchAt α β a (abroad i α β (x (resGal F σ) j))=_
  rw [aligned_branch ha,here_abroad]

open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.OnePlace ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary
variable {d r:ℕ} {S:Finset ℕ}

lemma relation_zero (hx:Ready ⊤ t n e x) : x 1=0:=by
  have h:=hx.law 1 (Subgroup.mem_top _) 1 (Subgroup.mem_top _)
  rw [one_mul] at h
  have he:skew (α:cutField χ) (β:cutField χ) t n 1 (x 1)=0:=(add_right_cancel (h.symm.trans (zero_add _).symm))
  have ht:=hx.support 1 (Subgroup.mem_top _)
  have hstep:∀j:ℕ,(∀l:ℕ,j<l→x 1 l=0)→x 1 j=0:=by
    intro j hj
    by_cases hnj:n≤j
    · exact ht.tail j hnj
    have h₀:=congrFun he j
    rw [skew_apply,Finset.sum_eq_single 0] at h₀
    · simpa only [Nat.choose_zero_right,one_smul,add_zero,act_one,Pi.zero_apply] using h₀
    · intro l _ hne
      rw [hj (j+l) (by omega),act_one]
      simp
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
    ∀g∈ReciprocalSums.DescentCohomology.Wires.plain ρ r S,x g=0:=by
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
    (hp₂:p≠2) (hps:p∉S) (hpr:p≠r) (g:GI) (hg:g∈cutGroup χ) (hi:AtInertia p g) :
    returnRow i α β A x g=0:=by
  have hn:¬p∣2*r*∏q∈S,q:=by
    intro h
    rcases hp.out.dvd_mul.mp h with h|h
    · rcases hp.out.dvd_mul.mp h with h|h
      · exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
      exact hpr ((Nat.prime_dvd_prime_iff_eq hp.out (Fact.out:r.Prime)).mp h)
    obtain ⟨q,hq,hd⟩:=(hp.out.prime.dvd_finsetProd_iff (fun q:ℕ=>q)).mp h
    exact hps (((Nat.prime_dvd_prime_iff_eq hp.out (hS q hq).1).mp hd).symm ▸ hq)
  have ht:A.pull g∈ReciprocalSums.DescentCohomology.Wires.plain ρ r S:=by
    change Off (2*(r:ZI)*↑(∏q∈S,q)) (ρ (A.pull g)).val
    rw [A.on_cut g hg]
    have hπ:2*(r:ZI)*↑(∏q∈S,q)∣((↑(2*r*∏q∈S,q):ZI)^1):=by
      simp only [pow_one,Nat.cast_mul,Nat.cast_ofNat,dvd_refl]
    exact inertia_off hn hπ hi
  funext j
  exact (congrArg (abroad i α β) (congrFun (silent hχ he hS hx hz _ ht) j)).trans (map_zero _)

end ReciprocalSums.CrossPrime.Triad.Bank
end
