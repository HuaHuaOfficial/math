import DotsCorank

/-! The actual Mordell–Weil tensor term at p = 2. Torsion tensors to zero
against ℚ₂/ℤ₂. The isomorphism keeps track of every pure tensor. -/
noncomputable section
namespace DotsCurve
open DotsCover AddCommGroup TensorProduct
open scoped TensorProduct
variable {G : Type} [AddCommGroup G]

abbrev FreeTensor (G : Type) [AddCommGroup G] := G ⊗[ℤ] Dyadic

theorem kill_torsion {x : G} (h : IsOfFinAddOrder x) (u : Dyadic) :
    x ⊗ₜ[ℤ] u = 0 := by
  obtain ⟨n,hn,ht⟩ := h.exists_nsmul_eq_zero
  let _ : DivisibleBy ℚ_[2] ℕ := AddGroup.divisibleByNatOfDivisibleByInt _
  obtain ⟨w,hw⟩ : ∃ w : Dyadic, n • w = u := ⟨_,DivisibleBy.div_cancel u hn.ne'⟩
  rw [← hw,← TensorProduct.smul_tmul,ht,zero_tmul]

abbrev torsionModule (G : Type) [AddCommGroup G] := AddSubgroup.toIntSubmodule (torsion G)

theorem tensor_range_zero (G : Type) [AddCommGroup G] :
    LinearMap.range (TensorProduct.map (torsionModule G).subtype
      (LinearMap.id : Dyadic →ₗ[ℤ] Dyadic)) = ⊥ := by
  rw [LinearMap.range_eq_bot]
  ext x u
  exact kill_torsion ((mem_torsion _).mp x.property) u

def freeTensorEquiv (G : Type) [AddCommGroup G] :
    FreeTensor G ≃ₗ[ℤ] (freePart G ⊗[ℤ] Dyadic) :=
  (Submodule.quotEquivOfEqBot _ (tensor_range_zero G)).symm.trans
    (TensorProduct.quotientTensorEquiv Dyadic (torsionModule G)).symm

theorem freeTensorEquiv_tmul (x : G) (u : Dyadic) :
    freeTensorEquiv G (x ⊗ₜ[ℤ] u) =
      (QuotientAddGroup.mk x : freePart G) ⊗ₜ[ℤ] u := rfl

variable [AddGroup.FG G]

def freeCoordinates (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    freePart G ≃ₗ[ℤ] (Fin (Module.finrank ℤ G) → ℤ) :=
  (Module.finBasisOfFinrankEq ℤ (freePart G) free_rank).equivFun

def tensorEquiv (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    FreeTensor G ≃ₗ[ℤ] (Fin (Module.finrank ℤ G) → Dyadic) :=
  (freeTensorEquiv G).trans <| (TensorProduct.comm _ _ _).trans <|
    (TensorProduct.congr (LinearEquiv.refl ℤ Dyadic) (freeCoordinates G)).trans <|
      TensorProduct.piScalarRight ℤ ℤ Dyadic _

theorem tensorEquiv_tmul (x : G) (u : Dyadic) :
    tensorEquiv G (x ⊗ₜ[ℤ] u) =
      fun i => freeCoordinates G (QuotientAddGroup.mk x) i • u := by
  exact TensorProduct.piScalarRightHom_tmul ℤ ℤ Dyadic _ u
    (freeCoordinates G (QuotientAddGroup.mk x))

def tensorTwoEquiv (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    (byTwo (FreeTensor G)).ker ≃+ (byTwo (Fin (Module.finrank ℤ G) → Dyadic)).ker where
  toFun x := ⟨tensorEquiv G x.val,by
    change (2:ℕ) • tensorEquiv G x.val=0
    rw [← map_nsmul,show (2:ℕ) • x.val=0 from x.property,map_zero]⟩
  invFun x := ⟨(tensorEquiv G).symm x.val,by
    change (2:ℕ) • (tensorEquiv G).symm x.val=0
    rw [← map_nsmul,show (2:ℕ) • x.val=0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext ((tensorEquiv G).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((tensorEquiv G).apply_symm_apply x.val)
  map_add' _ _ := Subtype.ext (map_add (tensorEquiv G) _ _)

theorem tensor_two_card (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    Nat.card (byTwo (FreeTensor G)).ker=2^Module.finrank ℤ G := by
  rw [Nat.card_congr (tensorTwoEquiv G).toEquiv,dyadic_power_card]

end DotsCurve
#print axioms DotsCurve.kill_torsion
#print axioms DotsCurve.freeTensorEquiv
#print axioms DotsCurve.tensorEquiv
#print axioms DotsCurve.tensorEquiv_tmul
#print axioms DotsCurve.tensor_two_card
