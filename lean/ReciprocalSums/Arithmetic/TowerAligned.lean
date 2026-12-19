import ReciprocalSums.Arithmetic.Restriction

/-!
# Compatibility of restriction maps along a tower, up to one conjugacy

The maps on absolute Galois groups use independent choices of embeddings
of algebraic closures. A single element of the bottom Galois group
intertwines the two restrictions on the entire top Galois group.
-/
noncomputable section
namespace ReciprocalSums.Selmer
variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [Algebra L M]
    [Algebra K M] [IsScalarTower K L M] [Algebra.IsAlgebraic K M]

theorem align_embeddings (i j : Ω K →+* Ω M)
    (hi : ∀ x, i (ι K x)=ι M (algebraMap K M x))
    (hj : ∀ x, j (ι K x)=ι M (algebraMap K M x)) :
    ∃ a : Γ K, ∀ x, i (a x)=j x := by
  let k : Ω M →ₐ[K] Ω K := IsAlgClosed.lift
  let u : Ω K →ₐ[K] Ω K :=
    { k.toRingHom.comp i with
      commutes' := fun x => by
        change k (i (ι K x))=_
        rw [hi]
        exact k.commutes x }
  let v : Ω K →ₐ[K] Ω K :=
    { k.toRingHom.comp j with
      commutes' := fun x => by
        change k (j (ι K x))=_
        rw [hj]
        exact k.commutes x }
  let u' := AlgEquiv.ofBijective u (Algebra.IsAlgebraic.algHom_bijective u)
  let v' := AlgEquiv.ofBijective v (Algebra.IsAlgebraic.algHom_bijective v)
  refine ⟨v'.trans u'.symm,fun x => k.injective ?_⟩
  exact u'.apply_symm_apply (v' x)

theorem tower_aligned (K L M : Type) [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M] [Algebra.IsAlgebraic K M] :
    ∃ a : Γ K, ∀ σ : Γ M,
      resGal (algebraMap K M) σ * a =
      a * resGal (algebraMap K L) (resGal (algebraMap L M) σ) := by
  obtain ⟨i,hi,hi'⟩ := compatible (algebraMap K M)
  obtain ⟨j,hj,hj'⟩ := compatible (algebraMap K L)
  obtain ⟨k,hk,hk'⟩ := compatible (algebraMap L M)
  have ht (x : K) : (k.comp j) (ι K x)=ι M (algebraMap K M x) := by
    rw [RingHom.comp_apply,hj,hk,←IsScalarTower.algebraMap_apply K L M]
  obtain ⟨a,ha⟩ := align_embeddings i (k.comp j) hi ht
  refine ⟨a,fun σ => ?_⟩
  apply AlgEquiv.ext
  intro x
  apply i.injective
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hi',ha,ha,RingHom.comp_apply,
    RingHom.comp_apply,hj',hk']

end ReciprocalSums.Selmer
