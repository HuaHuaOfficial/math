import DotsEvaluationTest

/-! CP207. Provenance for the evaluation of a specialized cochain.
The individual entries need only be continuous stage functions, not
cocycles and not classes. A closed kernel is automatic for linear
readout from a finite module over a compact Noetherian ring. -/
noncomputable section
namespace DotsCurve.Evaluation
open Filter Topology
open scoped Classical

variable {I G k : Type*} [Group G] [TopologicalSpace G] [Field k]
    {u : Ultrafilter I} {ι : ℤ_[2] →+* k} {z : (I → G) → V k}

def MatrixLimit (u : Ultrafilter I) (ι : ℤ_[2] →+* k)
    (z : (I → G) → V k) : Prop :=
  ∃ (D : Type) (_ : AddCommGroup D) (_ : TopologicalSpace D) (_ : CompactSpace D)
    (_ : T2Space D) (_ : FirstCountableTopology D) (_ : NonarchimedeanAddGroup D)
    (_ : Module ℤ_[2] D) (_ : ContinuousSMul ℤ_[2] D) (f : I → G → D) (L : D →+ V k),
    (∀ i, Continuous (f i)) ∧ IsClosed (L.ker : Set D) ∧
    (∀ (a : ℤ_[2]) d, L (a • d)=ι a • L d) ∧
    ∀ x, L (atU u (fun i => f i (x i)))=z x

omit [Group G] in
theorem MatrixLimit.of_finite
    {R D : Type} [CommRing R] [TopologicalSpace R] [CompactSpace R]
    [AddCommGroup D] [TopologicalSpace D] [CompactSpace D] [T2Space D]
    [FirstCountableTopology D] [NonarchimedeanAddGroup D]
    [Module ℤ_[2] D] [ContinuousSMul ℤ_[2] D]
    [Module R D] [ContinuousSMul R D] [IsNoetherian R D]
    (π : R →+* k) (f : I → G → D) (L : D →ₛₗ[π] V k)
    (hc : ∀ i, Continuous (f i)) (ha : ∀ (a : ℤ_[2]) d, L (a • d)=ι a • L d)
    (he : ∀ x, L (atU u (fun i => f i (x i)))=z x) : MatrixLimit u ι z := by
  refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,f,L.toAddMonoidHom,hc,?_,ha,he⟩
  exact (Submodule.isCompact_of_fg (IsNoetherian.noetherian (LinearMap.ker L))).isClosed

theorem MatrixLimit.odd_eval (h : MatrixLimit u ι z)
    {ρ : (I → G) →* M k} (hz : Cross ρ z)
    {x : I → G} (hx : ∀ n, ρ (powers x n)=1) (j : I → ℕ) :
    z (powers x (fun i => 2*j i+1)) = ι (oddUnit u j) • z x := by
  obtain ⟨D,ad,top,comp,sep,ct,na,md,cs,f,L,_,hL,hι,hf⟩ := h
  exact varying_power hz f L hL hι hf hx _

theorem MatrixLimit.modulus [CompactSpace G] [IsTopologicalGroup G] (h : MatrixLimit u ι z)
    {ν : I → ℕ} (hν : Tendsto ν (u:Filter I) atTop) :
    ∃ Q : I → G → Prop, (∀ i, ∀ᶠ g in 𝓝 1, Q i g) ∧
      ∀ x y : I → G, (∀ i, Q i ((x i)⁻¹*y i)) → z y=z x := by
  obtain ⟨D,ad,top,comp,sep,ct,na,md,cs,f,L,hc,_,_,hf⟩ := h
  obtain ⟨Q,hQ,hxy⟩ := diagonal_test hν f hc
  exact ⟨Q,hQ,fun x y h => by rw [←hf,←hf x,hxy x y h]⟩

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.MatrixLimit.of_finite
#print axioms DotsCurve.Evaluation.MatrixLimit.odd_eval
#print axioms DotsCurve.Evaluation.MatrixLimit.modulus