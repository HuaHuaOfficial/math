import DotsCovariant
import DotsStageProjection

/-! CP107. The actual Kummer class of a rational point in covariant Tate
coordinates. Evaluation at 1/2ⁿ is the image of the n-th stage Kummer class. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer AddCommGroup TensorProduct
open scoped TensorProduct Classical

theorem all_tensors_zero {G : Type} [AddCommGroup G] [AddGroup.FG G] (x : G) :
    (∀ u : Dyadic, x ⊗ₜ[ℤ] u = 0) ↔ IsOfFinAddOrder x := by
  refine ⟨?_,fun h => kill_torsion h⟩
  intro h
  apply (mem_torsion _).mp
  apply (QuotientAddGroup.eq_zero_iff _).mp
  apply (freeCoordinates G).injective
  rw [map_zero]
  funext i
  let z := freeCoordinates G (QuotientAddGroup.mk x) i
  have hd (u : Dyadic) : z • u = 0 := by
    have he := congrArg (tensorEquiv G) (h u)
    rw [tensorEquiv_tmul,map_zero] at he
    exact congrFun he i
  have hzero : (z:ℤ_[2]) = 0 := by
    apply dyadic_faithful
    intro u
    obtain ⟨w,rfl⟩ := dyadicModuleEquiv.surjective u
    rw [Int.cast_smul_eq_zsmul,←map_zsmul,hd,map_zero]
  exact Int.cast_injective (α:=ℤ_[2]) (hzero.trans (Int.cast_zero.symm))

variable {m : ℚ} [AddGroup.FG (Points m)] (hm : m≠0) (hl : m≠1)

def pointTate : Points m →+ Tate (SelInf m) where
  toFun P := (inSelmer hm hl).comp
    (((TensorProduct.mk ℤ (Points m) Dyadic P).toAddMonoidHom).comp
      dyadicModuleEquiv.symm.toAddMonoidHom)
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    change inSelmer hm hl ((0 : Points m) ⊗ₜ[ℤ] dyadicModuleEquiv.symm x)=0
    rw [zero_tmul,map_zero]
  map_add' P Q := by
    apply AddMonoidHom.ext
    intro x
    change inSelmer hm hl ((P+Q) ⊗ₜ[ℤ] dyadicModuleEquiv.symm x)=_
    rw [add_tmul,map_add]
    rfl

theorem pointTate_apply (P : Points m) (u : Dyadic) :
    pointTate hm hl P (dyadicModuleEquiv u) = inSelmer hm hl (P ⊗ₜ[ℤ] u) := by
  change inSelmer hm hl (P ⊗ₜ[ℤ] dyadicModuleEquiv.symm (dyadicModuleEquiv u))=_
  rw [AddEquiv.symm_apply_apply]

theorem pointTate_level (P : Points m) (n : ℕ) :
    pointTate hm hl P (dyadicModuleEquiv (denominator n)) =
    atSelmer m n (stageKummer hm hl n P) := by
  rw [pointTate_apply, stageKummer_tensor]
  rfl

theorem pointTate_zero (P : Points m) :
    pointTate hm hl P = 0 ↔ IsOfFinAddOrder P := by
  rw [← all_tensors_zero]
  constructor
  · intro h u
    apply inSelmer_injective hm hl
    rw [←pointTate_apply,h,map_zero];rfl
  intro h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨u,rfl⟩ := dyadicModuleEquiv.surjective x
  rw [pointTate_apply,h,map_zero]; rfl

variable (F : Type*) [Field F] [Algebra ℤ_[2] F]

def pointClass : Points m →+ RationalTate F (SelInf m) :=
  (TensorProduct.mk ℤ_[2] F (Tate (SelInf m)) 1).toAddMonoidHom.comp (pointTate hm hl)

theorem pointClass_zero [FaithfulSMul ℤ_[2] F] (P : Points m) :
    pointClass hm hl F P = 0 ↔ IsOfFinAddOrder P := by
  let _ := tate_regular (S:=SelInf m)
  rw [←pointTate_zero hm hl P]
  let q := TensorProduct.mk ℤ_[2] F (Tate (SelInf m)) 1
  have hi := Module.Flat.tensorProduct_mk_injective ℤ_[2] (Tate (SelInf m)) F
  change q (pointTate hm hl P) = 0 ↔ _
  rw [← map_zero q, hi.eq_iff]

end DotsCurve.Center
#print axioms DotsCurve.Center.all_tensors_zero
#print axioms DotsCurve.Center.pointTate_level
#print axioms DotsCurve.Center.pointTate_zero
#print axioms DotsCurve.Center.pointClass_zero
