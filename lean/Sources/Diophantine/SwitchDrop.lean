import DotsSwitchPivot

/-! CP168. Rank-two evaluation and reciprocity force an exact drop
of two in the special fiber. A surjective evaluation is not inferred
from nonzero evaluation on the given integral class. -/
noncomputable section
namespace DotsCurve.Switch
open Matrix Module

variable {I R k : Type*} [Fintype I] [DecidableEq I] [CommRing R] [Field k]
  {M N : Matrix I I k} {i j : I}

omit [Fintype I] [DecidableEq I] in
theorem Twins.residue {A B : Matrix I I R} (h : Twins A B i j) (ρ : R →+* k) :
    Twins (A.map ρ) (B.map ρ) i j := fun t hi hj r => congrArg ρ (h t hi hj r)

omit [DecidableEq I] in
theorem Twins.same_action (h : Twins M N i j) {x : I → k}
    (hi : x i = 0) (hj : x j = 0) : M *ᵥ x = N *ᵥ x := by
  ext r
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a=i
  · rw [ha,hi,mul_zero,mul_zero]
  by_cases hb : a=j
  · rw [hb,hj,mul_zero,mul_zero]
  exact congrArg (· * x a) (h a ha hb r)

def plane (M : Matrix I I k) (i j : I) :
    (Matrix.toLin' M).ker →ₗ[k] k × k where
  toFun x := (x.val i,x.val j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Reciprocity (M N : Matrix I I k) (i j : I) : Prop :=
  ∀ (x : (Matrix.toLin' M).ker) (z : (Matrix.toLin' N).ker),
    x.val i * z.val j = x.val j * z.val i

theorem Reciprocity.zero (h : Reciprocity M N i j) (hf : Function.Surjective (plane M i j))
    (z : (Matrix.toLin' N).ker) : z.val i = 0 ∧ z.val j = 0 := by
  obtain ⟨x,hx⟩ := hf (1,0)
  obtain ⟨y,hy⟩ := hf (0,1)
  change (x.val i,x.val j) = _ at hx
  change (y.val i,y.val j) = _ at hy
  have h₁ := h x z
  have h₂ := h y z
  rw [(Prod.mk.inj hx).1,(Prod.mk.inj hx).2,one_mul,zero_mul] at h₁
  rw [(Prod.mk.inj hy).1,(Prod.mk.inj hy).2,one_mul,zero_mul] at h₂
  exact ⟨h₂.symm,h₁⟩

def squareKernel (hs : Twins M N i j) (h : Reciprocity M N i j)
    (hf : Function.Surjective (plane M i j)) :
    (Matrix.toLin' N).ker ≃ₗ[k] (plane M i j).ker where
  toFun z := by
    obtain ⟨hi,hj⟩ := h.zero hf z
    exact ⟨⟨z.val,(hs.same_action hi hj).trans z.property⟩, Prod.ext hi hj⟩
  invFun x := by
    have h0 : (x.val.val i,x.val.val j) = (0,0) := x.property
    exact ⟨x.val.val,(hs.same_action (Prod.mk.inj h0).1 (Prod.mk.inj h0).2).symm.trans
      x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem square_drop (hs : Twins M N i j) (h : Reciprocity M N i j)
    (hf : Function.Surjective (plane M i j)) :
    finrank k (Matrix.toLin' N).ker + 2 = finrank k (Matrix.toLin' M).ker := by
  have he := (plane M i j).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_prod,finrank_self,one_add_one_eq_two,
    ←(squareKernel hs h hf).finrank_eq,add_comm] at he
  exact he

end DotsCurve.Switch
#print axioms DotsCurve.Switch.squareKernel
#print axioms DotsCurve.Switch.square_drop