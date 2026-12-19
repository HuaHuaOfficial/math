import ReciprocalSums.PrimeSelection.CrossPGovern
import ReciprocalSums.CMForms.CMExclude
import ReciprocalSums.Frobenius.InertiaFlip

/-! Finite ramification for a locally constant scalar (or cochain
value), without demanding a homomorphism. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 550000

theorem unramified_bound {V : Type} {f : G → V} (hf : Loc f) :
    ∃ T:ℕ, ∀ q:ℕ, T<q → ∀ g:G, AtInertia q g → f g=f 1 := by
  let S : Set GI := {g | f g=f 1}
  have hs : S∈𝓝 (1:GI) := hf 1
  obtain ⟨K,hK,_,hu⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA S).mp hs
  let B := Module.finBasis ℚ K
  let E := Finset.univ.image (fun i => (B i:AA))
  obtain ⟨T,hT⟩ := ReciprocalSums.EllipticCurves.CM.finite_inertia E
  refine ⟨T,fun q hq g hg => hu ?_⟩
  obtain ⟨Q,hQ,hc,he⟩ := hg
  let _ : Q.IsPrime := hQ
  let _ : CharP (ZI ⧸ Q) q := hc
  let r := algebraMap (ZI ⧸ Q) (FractionRing (ZI ⧸ Q))
  have hw := hT q hq (FractionRing (ZI ⧸ Q)) (r.comp (Ideal.Quotient.mk Q)) g
    (fun x => congrArg r (he x))
  have hh (y:K) : g (K.val y)=K.val y := by
    have h := congrArg K.val (B.sum_repr y)
    rw [map_sum] at h
    rw [←h,map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have e : g (K.val (B i))=K.val (B i) := hw _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    rw [Algebra.smul_def,map_mul,K.val.commutes,map_mul,g.commutes,e]
  change g∈K.fixingSubgroup
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr (fun x hx => hh ⟨x,hx⟩)

end ReciprocalSums.CrossPrime.Govern
