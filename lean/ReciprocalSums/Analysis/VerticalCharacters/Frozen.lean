import ReciprocalSums.Analysis.VerticalCharacters.Prefix
import Conjectures.Erdos.ProgressionsPort.G0091
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold ReciprocalSums.Analysis.ShortIntervals Module OAI.Erdos3.NilpotentLieBCHGroup
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.Analysis.VerticalCharacters
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4500

/-- Realization on the full integer line. No cyclicity assumption. -/
def Realized (s : ℕ) (p : ℝ) (f : (Unit → ℤ) → ℂ) : Prop :=
  ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
    (_ : TopologicalSpace (ℝ ⊗[ℚ] L)) (_ : IsTopologicalAddGroup (ℝ ⊗[ℚ] L))
    (_ : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)) (_ : T2Space (ℝ ⊗[ℚ] L))
    (d : ℕ) (D : RationalFilteredNilmanifold L s d) (S : Test D),
    S.normBound = 1 ∧ S.ComplexityLE p ∧ ∀ x, S.eval x = f x

def quotientCost (s : ℕ) (p : ℝ) : ℝ :=
  let C := Classical.choose (exists_topInvariant_niltest_budget.{0,0} s)
  ((p+3)^11 + C)^C

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L (s+1) d}

theorem drop_top (T : Test D) {p : ℝ} (hp : 0 ≤ p) (hc : T.ComplexityLE p)
    (h1 : T.normBound = 1)
    (hinv : ∀ z ∈ D.filtration.realification.subgroup (s+1), ∀ x,
      T.observable (z • x) = T.observable x) :
    Realized s (quotientCost s p) T.eval := by
  obtain ⟨n, _, Q, hQF, hQL, hQgeom, hQmap, _, _⟩ :=
    D.exists_controlled_top_quotient hp hc.1
  let _ : TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s+1))) := moduleTopology ℝ _
  let _ : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s+1))) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let _ : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s+1))) := inferInstance
  let _ : T2Space (ℝ ⊗[ℚ] (L ⧸ D.filtration.layerIdeal (s+1))) :=
    realification_moduleTopology_t2 Q.basis
  have hle : p ≤ (p+3)^11 := (show p ≤ p+3 by linarith).trans
    (le_self_pow₀ (by linarith) (by decide))
  have h5 : (p+3)^5 ≤ (p+3)^11 := pow_le_pow_right₀ (by linarith) (by decide)
  obtain ⟨S, _, hn, hc', he⟩ := (Classical.choose_spec (exists_topInvariant_niltest_budget.{0,0} s)).2 D Q hQF hQL T ((p+3)^11) (hp.trans hle)
    (hc.mono hle) hQgeom (fun i l => (hQmap l i).trans h5) hinv
  exact ⟨_,_,_,_,_,_,_,n,Q,S,hn.trans h1,hc',he⟩

variable {g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group}
  {η : L →ₗ[ℚ] ℚ} {A : Unit → ℝ} {p : ℝ}
  (R : NativePolynomialOrbitFactors D g η A p)
  [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  [T2Space (ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra R.subalgebra)]
  {a r : D.RealGroup} {b : ℝ} (M : R.FrozenMiddleRealization a r b)

theorem frozen_invariant (T : Test D) (hv : Vert T η) (hcap : ∀ x, ‖T.observable x‖ ≤ 1)
    (z : M.model.RealGroup) (hz : z ∈ M.model.filtration.realification.subgroup (s+1))
    (x : M.model.Space) :
    (M.pullTest T hcap).observable (z • x) = (M.pullTest T hcap).observable x := by
  let φ := realificationMap (hnil := M.model.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot)
    (D.filtration.gradedRefiltrationSubalgebra R.subalgebra).incl
  have htop : φ z ∈ D.filtration.realification.subgroup (s+1) :=
    D.filtration.realGradedRefiltrationLayer_le R.subalgebra _ (M.inclusion_mem_top z hz)
  have he : realifyFunctional η (φ z).coord = 0 :=
    R.kills_top _ (M.inclusion_mem_top z hz)
  change T.observable (M.spaceMap (z • x)) = T.observable (M.spaceMap x)
  rw [M.spaceMap_top_smul z hz]
  exact (hv (φ z) htop _).trans (by rw [he,AddCircle.coe_zero,CircleFourier.character_zero,one_mul])

include M in
theorem frozen_drop (T : Test D) (hv : Vert T η) (hcap : ∀ x, ‖T.observable x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hc : T.ComplexityLE t) :
    Realized s (quotientCost s (t+b+4))
      (fun x => T.observable (QuotientGroup.mk (R.frozenMiddleValue a r x))) := by
  have h := drop_top (M.pullTest T hcap) (by positivity : 0 ≤ t+b+4)
    (M.pullTest_complexity T hcap ht hb hc) rfl (frozen_invariant R M T hv hcap)
  have eq : (M.pullTest T hcap).eval =
      fun x => T.observable (QuotientGroup.mk (R.frozenMiddleValue a r x)) :=
    funext (M.pullTest_eval T hcap)
  rwa [eq] at h

end ReciprocalSums.Analysis.VerticalCharacters
