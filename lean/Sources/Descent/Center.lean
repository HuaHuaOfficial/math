import ReceiverTower

/-! The actual obstruction of an arbitrary nonzero rationalized centre,
not an assumed global point. All statements are conditional on genuine
arithmetic evidence. -/
noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}
  {F : Type*} [Field F] [Algebra ℤ_[2] F] [Module.Flat ℤ_[2] F]

scoped instance shaAction (m : ℚ) : Module ℤ_[2] (ShaPrimary m) :=
  primaryModule (sha_primary m)

abbrev Line (F : Type*) [Field F] [Algebra ℤ_[2] F] (m : ℚ) (χ : Quad ℚ) :=
  RationalTate F ((ordinary m).HSel χ)

/-- The image in T₂ Sha(E/ℚ), tensored over ℤ₂, of the actual trace
from the quadratic group. No auxiliary isomorphism is chosen. -/
def obstruction (hσ : χ σ ≠ 1) :
    Line F m χ →ₗ[F] RationalTate F (ShaPrimary m) :=
  (rationalMap F (toShaPrimary m)).comp ((rationalMap F (traceSel m χ)).comp
    ((ordinary m).shapiroRational χ F hσ).symm.toLinearMap)

theorem obstruction_iff (s : Sample K ε m) (hσ : χ σ ≠ 1)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {x : Line F m χ} (hx : x ≠ 0) :
    obstruction hσ x = 0 ↔ Test m χ := by
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-,-,hr,-⟩ := s.gates
  constructor
  · intro he
    by_contra hn
    have tor (T : Points m) : IsOfFinAddOrder T := by
      by_contra hne
      exact hn ((test_iff_rank s hσ ht).mpr (hr.mpr ⟨T,hne⟩))
    have hi := rationalMap_injective F (toShaPrimary m) (n:=1) (by decide) (by
      intro y hy
      obtain ⟨u,rfl⟩ := (inSelmer_exact hp.ne' hq.ne y).mp hy
      clear hy
      have hu : u = 0 := by
        induction u using TensorProduct.inductionOn with
        | tmul P z => exact (all_tensors_zero P).mpr (tor P) z
        | add _ _ ha hb => rw [ha,hb,zero_add]
      rw [hu,map_zero,smul_zero])
    have inj : Function.Injective (obstruction (m:=m) (F:=F) hσ) :=
      hi.comp ((trace_rational_injective F ht).comp
        ((ordinary m).shapiroRational χ F hσ).symm.injective)
    exact hx (inj (he.trans (map_zero _).symm))
  intro h
  have hs := (test_iff_sha s hσ ht).mp h
  suffices ∀ y : RationalTate F (ShaPrimary m), y = 0 from this _
  intro y
  induction y using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [ha,hb,zero_add]
  | tmul a b =>
    have hb : b = 0 := AddMonoidHom.ext fun z => hs.elim _ _
    rw [hb,TensorProduct.tmul_zero]

theorem line_bound (F : Type*) [Field F] [Algebra ℤ_[2] F] [Module.Flat ℤ_[2] F]
    (s : Sample K ε m) (hσ : χ σ ≠ 1) (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    FiniteDimensional F (Line F m χ) ∧ finrank F (Line F m χ) ≤ 1 := by
  let j := (rationalMap F (traceSel m χ)).comp
    ((ordinary m).shapiroRational χ F hσ).symm.toLinearMap
  have hi : Function.Injective j := (trace_rational_injective F ht).comp
    ((ordinary m).shapiroRational χ F hσ).symm.injective
  obtain ⟨hf,-,hr⟩ := sample_rational_tate F s
  exact ⟨Module.Finite.of_injective j hi,(LinearMap.finrank_le_finrank_of_injective hi).trans hr⟩

/-- The same centre lies on a genuine rational-point Kummer line.
It is not asserted equal to a point, since the coefficients are in F. -/
theorem Test.align [FaithfulSMul ℤ_[2] F] (h : Test m χ) (s : Sample K ε m)
    (hσ : χ σ ≠ 1) (ht : Subsingleton (Tate (twistSystem m χ).Sel))
    {x : Line F m χ} (hx : x ≠ 0) :
    ∃ (T : Points m) (g : Tate ((ordinary m).HSel χ)) (b : F), ¬IsOfFinAddOrder T ∧
      (ordinary m).HKummer χ (base m T) g ∧ b ≠ 0 ∧ x = b • ((1:F) ⊗ₜ[ℤ_[2]] g) := by
  obtain ⟨T,hT⟩ := h.nontorsion s hσ ht
  obtain ⟨g,hg,hk⟩ := quadratic_of_rational s hσ hT
  let _ := tate_regular (S:=(ordinary m).HSel χ)
  let q := TensorProduct.mk ℤ_[2] F (Tate ((ordinary m).HSel χ)) 1
  have hq := Module.Flat.tensorProduct_mk_injective ℤ_[2] (Tate ((ordinary m).HSel χ)) F
  have hne : q g ≠ 0 := fun he => hg (hq (he.trans (map_zero q).symm))
  obtain ⟨hf,hr⟩ := line_bound F s hσ ht
  let _ : Nontrivial (Line F m χ) := ⟨_,_,hx⟩
  have h1 := le_antisymm hr (show 0 < finrank F (Line F m χ) from finrank_pos)
  obtain ⟨b,hb⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).mp h1 x
  exact ⟨T,g,b,hT,hk,fun h0 => hx (by rw [←hb,h0,zero_smul]),hb.symm⟩

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.obstruction_iff
#print axioms DotsCurve.Center.Receiver.line_bound
#print axioms DotsCurve.Center.Receiver.Test.align