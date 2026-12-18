import AstraDyadicObstruction
import AstraInertiaDelta

/-! The fixed field of the stabilizer of δ admits an actual dyadic embedding. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLocalTwo
open AstraFrob NumberField IntermediateField Polynomial

variable {d : ℕ} {δ : ZI}

theorem fixed_le_simple (δ : ZI) :
    fixedField (base δ) ≤ adjoin ℚ {(δ:AA)} := by
  let K := adjoin ℚ {(δ:AA)}
  change fixedField (base δ) ≤ K
  conv_rhs => rw [←InfiniteGalois.fixedField_fixingSubgroup K]
  intro x hx
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  apply (mem_fixedField_iff _ _).mp hx g
  change g • δ=δ
  apply RingOfIntegers.ext
  exact (IntermediateField.mem_fixingSubgroup_iff K g).mp hg _ (mem_adjoin_simple_self ℚ _)

theorem minpoly_neg {F : Type} [Field F] [CharZero F] (hd : d.Prime)
    {x : F} (hx : x^2= -(d:F)) :
    minpoly ℚ x = X^2-C (-(d:ℚ)) := by
  symm
  apply minpoly.eq_of_irreducible_of_monic
  · apply irreducible_X_pow_sub_C_of_prime Nat.prime_two
    intro t
    have : 0 < (d:ℚ) := by exact_mod_cast hd.pos
    exact ne_of_gt ((neg_neg_of_pos this).trans_le (sq_nonneg t))
  · rw [map_sub,map_pow,aeval_X,aeval_C,map_neg,map_natCast,hx,sub_self]
  exact monic_X_pow_sub_C _ (by decide)

theorem fixed_embedding (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI)) :
    Nonempty (fixedField (base δ) →ₐ[ℚ] ℚ_[2]) := by
  obtain ⟨t,ht⟩ := minus_square hm
  have hs : (δ:AA)^2= -(d:AA) := by
    have hh := congrArg (algebraMap ZI AA) hr
    rw [map_pow,map_neg,map_natCast] at hh
    exact hh
  have he : aeval t (minpoly ℚ (δ:AA))=0 := by
    rw [minpoly_neg hd hs,map_sub,map_pow,aeval_X,aeval_C,map_neg,map_natCast,ht,sub_self]
  let h : IsIntegral ℚ (δ:AA) := Algebra.IsIntegral.isIntegral _
  let f := (adjoinRootEquivAdjoin ℚ h).symm.toAlgHom
  let g : AdjoinRoot (minpoly ℚ (δ:AA)) →ₐ[ℚ] ℚ_[2] :=
    AdjoinRoot.liftAlgHom (minpoly ℚ (δ:AA)) (Algebra.ofId ℚ ℚ_[2]) t he
  exact ⟨g.comp (f.comp (IntermediateField.inclusion (fixed_le_simple δ)))⟩

theorem no_fixed_two_squares (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI))
    {x y : AA} (hx : ∀ g : base δ, g.val x=x) (hy : ∀ g : base δ, g.val y=y)
    (h : x^2+y^2= -1) : False := by
  let K := fixedField (base δ)
  let X : K := ⟨x,(mem_fixedField_iff _ _).mpr fun g hg => hx ⟨g,hg⟩⟩
  let Y : K := ⟨y,(mem_fixedField_iff _ _).mpr fun g hg => hy ⟨g,hg⟩⟩
  have he : X^2+Y^2= -1 := by
    apply K.val.injective
    rw [map_add,map_pow,map_pow,map_neg,map_one]
    exact h
  obtain ⟨f⟩ := fixed_embedding hd hm hr
  exact no_two_squares (x:=f X) (y:=f Y) (by
    rw [←map_pow,←map_pow,←map_add,he,map_neg,map_one])

end G5.AstraLocalTwo
#check G5.AstraLocalTwo.no_fixed_two_squares
#print axioms G5.AstraLocalTwo.fixed_le_simple
#print axioms G5.AstraLocalTwo.minpoly_neg
#print axioms G5.AstraLocalTwo.fixed_embedding
#print axioms G5.AstraLocalTwo.no_fixed_two_squares
