import DotsPulseTransfer

/-! CP3436–3443. Relative lower bound for a true extension. Restrict the
  packing map to a fixed obstruction in the middle term, so the other
  outer term needs no Euler hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCT.Block
open DotsCurve.Tower Filter
open scoped Classical Topology
variable {Γ X Y Z:Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {D:Window Γ} {A:Action Γ X} {B:Action Γ Y} {C:Action Γ Z}

theorem Short.lower (E:Short A B C) (hB:Admits D B) (hA:Euler D A)
    (hC:Finite (First D C)) : Nonempty (First D C ↪ First D B):=by
  let _ : Finite (First D A):=hA.finite
  let _ : Finite (First D C):=hC
  let _ : Finite (First D B):=E.finiteness hA.finite hC
  obtain ⟨u⟩:=hA.label
  let c:Classes D B:=label (D:=D) (A:=B) ⟨_,One.delta_two hB (One.zero D (X:=Y))⟩
  let f:=fun q:First D C × First D A=>
    let t:=E.pack hB ((c,q.1),q.2)
    (u t.1.2,t.2)
  have hf:Function.Injective f:=by
    intro x y h
    have h₂:=congrArg Prod.snd h
    have he:E.pack hB ((c,x.1),x.2)=E.pack hB ((c,y.1),y.2):=
      Prod.ext (Prod.ext rfl (u.injective (congrArg Prod.fst h))) h₂
    have vv:=E.pack_inj hB he
    have h₃:=congrArg Prod.snd vv
    exact Prod.ext (congrArg (fun z=>z.1.2) vv) h₃
  let _:=Fintype.ofFinite (First D A)
  let _:=Fintype.ofFinite (First D C)
  let _:=Fintype.ofFinite (First D B)
  have hl:=Fintype.card_le_of_injective _ hf
  rw [Fintype.card_prod,Fintype.card_prod,mul_comm (Fintype.card (First D A))] at hl
  exact Function.Embedding.nonempty_of_card_le ((Nat.mul_le_mul_right_iff Fintype.card_pos).mp hl)

variable (P:AddSubgroup X) (h:∀g:Γ,∀x∈P,A g x∈P)

def limited (A:Action Γ X) (P:AddSubgroup X) (h:∀g:Γ,∀x∈P,A g x∈P):Action Γ P where
  toFun g :=
    { toFun := fun x=>⟨A g x.val,h g _ x.property⟩
      map_add' := fun x y=>Subtype.ext (map_add (A g) x.val y.val)
      map_smul' := fun a x=>Subtype.ext (map_smul (A g) a x.val) }
  map_one' := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun f:Module.End ℤ X=>f x.val) (map_one A))
  map_mul' := by
    intro g k
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun f:Module.End ℤ X=>f x.val) (map_mul A g k))

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
theorem limited_apply (g:Γ) (x:P) : (limited A P h g x).val=A g x.val:=rfl

omit [IsTopologicalGroup Γ] in
theorem Admits.limited (hA:Admits D A):Admits D (Block.limited A P h):=by
  constructor
  · intro g hg
    apply LinearMap.ext
    intro x
    exact Subtype.ext (congrArg (fun f:Module.End ℤ X=>f x.val) (hA.fixed g hg))
  · intro x g
    filter_upwards [hA.near x.val g] with t ht
    exact Subtype.ext ht

#print axioms Short.lower
#print axioms limited_apply
#print axioms Admits.limited
end DotsCT.Block
end
