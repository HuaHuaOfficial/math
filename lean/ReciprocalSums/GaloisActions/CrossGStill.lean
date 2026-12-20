import ReciprocalSums.Modularity.QuietB
import ReciprocalSums.Cohomology.CrossMSwitch
/-! A single moving prime excludes all old inertia readings simultaneously.
The bound can depend on the probe index (and the requested precision), but
not on the selected prime or on a choice of lift of inertia at that prime. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.CrossPrime.Triad.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι)
open ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open ReciprocalSums.Frobenius
open scoped Classical Topology
local notation "O" => ℤ_[2]
variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {α β:ℚ} {U:Axes (Geom α β)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {f:World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O}

open ReciprocalSums.DescentCohomology.Shore (staged_still)
theorem origin_empty (he:f∈envelope U u lam0 N) (h1:lam0 1=1) (v:R) :
    f (1,v)=0 := by
  have h:=he.2.1 1 1 v
  rw [one_mul,h1,one_mul,map_one,Matrix.one_mulVec] at h
  exact add_left_cancel (show f (1,v)+f (1,v)=f (1,v)+0 by rw [add_zero]; exact h.symm)

theorem uniform_quiet (B:Module.Basis J O R)
    (Y:Submodule O (World χ I R→ReciprocalSums.EllipticCurves.Evaluation.V O)) [Module.Finite O Y]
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
  let E : Y →ₗ[O] (R→ReciprocalSums.EllipticCurves.Evaluation.V O) :=
    { toFun := fun y v=>y.val (σ,v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hE:E=0:=by
    apply A.ext
    intro j
    have hj:=he (A j).property
    let F:R→ₗ[O] ReciprocalSums.EllipticCurves.Evaluation.V O :=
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

end ReciprocalSums.CrossPrime.Triad.Shore
end
