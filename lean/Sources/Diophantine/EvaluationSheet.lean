import DotsEvaluationLimit
import DotsHighSpecialization

/-! CP208. A concrete integral coefficient lattice for limiting
evaluation matrices: a finite list of elements of Z₂[[u]][[t]].
Its product topology and specialization are the actual ones. -/
noncomputable section
namespace DotsCurve.Evaluation
open Horizontal PowerSeries Filter Topology
open scoped Classical PowerSeries.WithPiTopology

theorem pi_na (J D : Type*) [AddCommGroup D] [TopologicalSpace D]
    [NonarchimedeanAddGroup D] : NonarchimedeanAddGroup (J → D) where
  is_nonarchimedean S hS := by
    rw [nhds_pi,Filter.mem_pi] at hS
    obtain ⟨I,hI,t,ht,hs⟩ := hS
    choose V hv using fun i => NonarchimedeanAddGroup.is_nonarchimedean (t i) (ht i)
    let U : OpenAddSubgroup (J → D) :=
      { carrier := I.pi (fun i => (V i:Set D))
        zero_mem' := fun i _ => zero_mem (V i)
        add_mem' := fun ha hb i hi => (V i).add_mem (ha i hi) (hb i hi)
        neg_mem' := fun ha i hi => (V i).neg_mem (ha i hi)
        isOpen' := isOpen_set_pi hI (fun i _ => (V i).isOpen) }
    exact ⟨U,fun _ hx => hs (fun i hi => hv i (hx i hi))⟩

abbrev IntegralSheet := Sheet ℤ_[2]
abbrev Index := Unit →₀ ℕ

theorem compact_sheet : CompactSpace IntegralSheet :=
  inferInstanceAs (CompactSpace (Index → Index → ℤ_[2]))

theorem countable_sheet : FirstCountableTopology IntegralSheet :=
  inferInstanceAs (FirstCountableTopology (Index → Index → ℤ_[2]))

theorem na_sheet : NonarchimedeanAddGroup IntegralSheet := by
  let _ := pi_na Index ℤ_[2]
  exact pi_na Index (Index → ℤ_[2])

attribute [local instance] compact_sheet countable_sheet na_sheet

variable {k : Type*} [Field k] {n : ℕ}

def atHeight (π : ArithmeticFiber n →+* k) : IntegralSheet →+* k :=
  π.comp ((bounded _).comp (tame (specialize (two_mem two_adic_irreducible) n)))

theorem height_coeff (π : ArithmeticFiber n →+* k) (a : ℤ_[2]) :
    atHeight π (algebraMap ℤ_[2] IntegralSheet a) = coeffTo π a := by
  have h : swapVars ℤ_[2] (C (C a))=C (C a) := by
    apply PowerSeries.ext
    intro i
    apply PowerSeries.ext
    intro j
    change coeff j (coeff i (Horizontal.flip (C (C a)))) = _
    rw [coeff_flip]
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [coeff_C,hi,hj]
  have he := specialize_polynomial (two_mem two_adic_irreducible) n (Polynomial.C a)
  rw [Polynomial.coe_C] at he
  have hc : algebraMap ℤ_[2] IntegralSheet a = C (C a) := by
    exact PowerSeries.algebraMap_apply (R:=ℤ_[2]) (A:=PowerSeries ℤ_[2]) (r:=a)
  rw [hc]
  change π (bounded _ (PowerSeries.map (specialize (two_mem two_adic_irreducible) n)
    (swapVars ℤ_[2] (C (C a))))) = _
  rw [h,map_C,he]
  rfl

variable {I G : Type*} [TopologicalSpace G] {J : Type} [Finite J]
    {u : Ultrafilter I} {z : (I → G) → V k}

theorem MatrixLimit.of_sheet
    (π : ArithmeticFiber n →+* k) (f : I → G → J → IntegralSheet)
    (L : (J → IntegralSheet) →ₛₗ[atHeight π] V k)
    (hc : ∀ i, Continuous (f i))
    (he : ∀ x, L (atU u (fun i => f i (x i)))=z x) :
    MatrixLimit u (coeffTo π) z := by
  let _ := pi_na J IntegralSheet
  apply MatrixLimit.of_finite (atHeight π) f L hc _ he
  intro a d
  rw [←algebraMap_smul IntegralSheet a d,L.map_smulₛₗ,height_coeff]

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.height_coeff
#print axioms DotsCurve.Evaluation.MatrixLimit.of_sheet