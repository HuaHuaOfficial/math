import ReciprocalSums.PrincipalSeries.Signal
import ReciprocalSums.TateRepresentations.TateFiniteTest
import ReciprocalSums.CMForms.CMExclude

/-! A single moving prime excludes all old inertia readings simultaneously.
The bound can depend on the probe index (and the requested precision), but
not on the selected prime or on a choice of lift of inertia at that prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f:World χ I R→V O}

theorem inertial_neighborhood {P:cutGroup χ→Prop}
    (hp:∀ᶠ σ in 𝓝 (1:cutGroup χ), P σ) :
    ∃ b:ℕ, ∀ ℓ:ℕ, b<ℓ → ∀ σ:cutGroup χ, AtInertia ℓ σ.val → P σ := by
  let S := {x:GI | ∀ σ:cutGroup χ, σ.val=x → P σ}
  have hS:S ∈ 𝓝 1 := cut_test hp
  obtain ⟨L,hL,hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ AA S).mp hS
  let B := Module.finBasis ℚ L
  let T := Finset.univ.image (fun j => (B j:AA))
  obtain ⟨b,hb⟩:=ReciprocalSums.EllipticCurves.CM.finite_inertia T
  refine ⟨b,?_⟩
  rintro ℓ hl σ ⟨Q,hQ,hc,hσ⟩
  let k:=FractionRing (ZI ⧸ Q)
  have : CharP k ℓ:=charP_of_injective_ringHom (IsFractionRing.injective (ZI ⧸ Q) k) ℓ
  have h := hb ℓ hl k ((algebraMap (ZI ⧸ Q) k).comp (Ideal.Quotient.mk Q)) σ.val
    (fun x=>congrArg (algebraMap (ZI ⧸ Q) k) (hσ x))
  have he : σ.val.toLinearEquiv.toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap := by
    apply B.ext
    intro j
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hx : σ.val∈L.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff L σ.val).mpr
      (fun x hx => DFunLike.congr_fun he (⟨x,hx⟩:L))
  exact hsub hx σ rfl

theorem staged_still {ν:I→ℕ} (hν:Tendsto ν (u:Filter I) atTop)
    (hs:f∈staged χ R u) (v:R) :
    ∃ b:I→ℕ, ∀ (ℓ:I→ℕ) (σ:I→cutGroup χ),
      (∀i,b i<ℓ i) → (∀i,AtInertia (ℓ i) (σ i).val) → f (σ,v) = f (1,v) := by
  obtain ⟨g,hg,hlim⟩:=hs v
  let δ : I→ℝ := fun i => 1 / ((ν i:ℝ)+1)
  have hδ : Tendsto δ (u:Filter I) (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hν
  have hbr (i:I) : ∀ᶠ x in 𝓝 (1:cutGroup χ), dist (g i x) (g i 1) < δ i :=
    (Metric.tendsto_nhds.mp ((hg i).tendsto 1)) (δ i) (by dsimp [δ];positivity)
  choose b hb using fun i => inertial_neighborhood (hbr i)
  refine ⟨b, fun ℓ σ hl hσ => ?_⟩
  have hdist : Tendsto (fun i => dist (g i (σ i)) (g i 1)) (u:Filter I) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun i=>dist_nonneg) (fun i=>(hb i (ℓ i) (hl i) (σ i) (hσ i)).le)
  exact tendsto_nhds_unique ((hlim σ).congr_dist hdist) (hlim 1)

theorem origin_empty (he:f∈envelope U u lam0 N) (h1:lam0 1=1) (v:R) :
    f (1,v)=0 := by
  have h:=he.2.1 1 1 v
  rw [one_mul,h1,one_mul,map_one,Matrix.one_mulVec] at h
  exact add_left_cancel (show f (1,v)+f (1,v)=f (1,v)+0 by rw [add_zero]; exact h.symm)

theorem uniform_quiet (B:Module.Basis J O R)
    (Y:Submodule O (World χ I R→V O)) [Module.Finite O Y]
    (he:Y≤envelope U u lam0 N) (hs:Y≤ staged χ R u)
    (h1:lam0 1=1) {ν:I→ℕ} (hν:Tendsto ν (u:Filter I) atTop) :
    ∃ b:I→ℕ, ∀ (ℓ:I→ℕ) (σ:I→cutGroup χ),
      (∀i,b i<ℓ i) → (∀i,AtInertia (ℓ i) (σ i).val) →
      ∀ y∈Y,∀v:R,y (σ,v)=0 := by
  let A := Module.finBasis O Y
  choose b hb using fun (j:Fin (Module.finrank O Y)) (k:J) =>
    staged_still hν (hs (A j).property) (B k)
  let L (i:I) := Finset.univ.sup (fun j => Finset.univ.sup (fun k => b j k i))
  refine ⟨L, fun ℓ σ hl hσ => ?_⟩
  let E : Y →ₗ[O] (R→V O) :=
    { toFun := fun y v=>y.val (σ,v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE:E=0:=by
    apply A.ext
    intro j
    have hj:=he (A j).property
    let F:R→ₗ[O] V O :=
      { toFun := fun v=>(A j).val (σ,v)
        map_add' := hj.1 σ
        map_smul' := fun c v => row_scale hj σ v c }
    have hF:F=0:=by
      apply B.ext
      intro k
      have hb':∀i,b j k i < ℓ i:=by
        intro i
        refine lt_of_le_of_lt ?_ (hl i)
        exact (Finset.le_sup (f:=fun k => b j k i) (Finset.mem_univ k)).trans
          (Finset.le_sup (f:=fun j => Finset.univ.sup (fun k=>b j k i)) (Finset.mem_univ j))
      exact (hb j k ℓ σ hb' hσ).trans (origin_empty hj h1 (B k))
    funext v
    exact DFunLike.congr_fun hF v
  intro y hy v
  exact congrFun (DFunLike.congr_fun hE ⟨y,hy⟩) v

end ReciprocalSums.DescentCohomology.Shore
end
