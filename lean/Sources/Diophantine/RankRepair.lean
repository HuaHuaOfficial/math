import DotsMinimalCenter

/-! CP99: over a local ring, a square matrix with special nullity at most one
admits a rank-one repair which is invertible over the ring itself.
In particular the complex need not be minimal. -/
noncomputable section
namespace DotsCurve.Center
open Module Matrix IsLocalRing
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem outer_apply {R : Type*} [CommRing R] (v w x : I → R) :
    vecMulVec v w *ᵥ x = (w ⬝ᵥ x) • v := by
  rw [vecMulVec_mulVec]
  ext i
  exact mul_comm _ _

theorem fix_over_field {k : Type*} [Field k] {A : Matrix I I k}
    (h : finrank k (Matrix.toLin' A).ker ≤ 1) :
    ∃ v w : I → k, IsUnit (A + vecMulVec v w).det := by
  by_cases hi : Function.Injective (Matrix.toLin' A)
  · refine ⟨0,0,?_⟩
    have he : A + vecMulVec (0 : I → k) (0 : I → k) = A := by
      ext i j
      simp [vecMulVec]
    rw [he, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    exact hi
  have hn : (Matrix.toLin' A).ker ≠ ⊥ := mt LinearMap.ker_eq_bot.mp hi
  obtain ⟨y,hy,hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hdim : finrank k (Matrix.toLin' A).ker = 1 := by
    have hpos := mt (Submodule.finrank_eq_zero (S := (Matrix.toLin' A).ker)).mp hn
    omega
  obtain ⟨i,hi'⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy0
  have hn' := mt LinearMap.injective_iff_surjective.mpr hi
  obtain ⟨v,hv⟩ : ∃ v, v ∉ (Matrix.toLin' A).range := by
    by_contra! he
    exact hn' he
  refine ⟨v,Pi.single i 1,?_⟩
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  change Function.Injective (Matrix.toLin' (A + vecMulVec v (Pi.single i 1)))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  rw [Matrix.toLin'_apply,add_mulVec,outer_apply,single_dotProduct,one_mul] at hx
  have hxi : x i = 0 := by
    by_contra hne
    apply hv
    apply ((Matrix.toLin' A).range.smul_mem_iff hne).mp
    rw [show x i • v = -(A *ᵥ x) from eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hx)]
    exact (Matrix.toLin' A).range.neg_mem ⟨x,rfl⟩
  rw [hxi, zero_smul, add_zero] at hx
  let Y : (Matrix.toLin' A).ker := ⟨y,hy⟩
  have hY : Y ≠ 0 := fun e => hy0 (congrArg Subtype.val e)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' Y hY).mp hdim ⟨x,hx⟩
  have hc' : c • y = x := congrArg Subtype.val hc
  rw [← hc', Pi.smul_apply, smul_eq_mul] at hxi
  rw [← hc', (mul_eq_zero.mp hxi).resolve_right hi', zero_smul]

theorem unit_repair {R : Type*} [CommRing R] [IsLocalRing R] {A : Matrix I I R}
    (h : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1) :
    ∃ v w : I → R, IsUnit (A + vecMulVec v w).det := by
  obtain ⟨v,w,hu⟩ := fix_over_field (A := A.map (residue R)) h
  choose x hx using fun i => residue_surjective (v i)
  choose y hy using fun i => residue_surjective (w i)
  refine ⟨x,y,?_⟩
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]
  have he : (residue R).mapMatrix (A + vecMulVec x y) =
      A.map (residue R) + vecMulVec v w := by
    ext i j
    simp [RingHom.mapMatrix_apply,vecMulVec,hx,hy]
  rw [he]
  exact hu.ne_zero

end DotsCurve.Center
#print axioms DotsCurve.Center.fix_over_field
#print axioms DotsCurve.Center.unit_repair
