import PrimeCubeProbability

noncomputable section
open Finset
open scoped BigOperators Classical
namespace DotsCubeDensity
variable {I J : Type*} [Fintype I] [Fintype J]

def cubeCRT (p : J→ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j))) :
    (ZMod (∏ j, p j) × (I → ZMod (∏ j,p j))) ≃
      ((j : J) → ZMod (p j) × (I→ZMod (p j))) := by
  let e := ZMod.prodEquivPi p hp
  refine
    { toFun := fun x j => (e x.1 j, fun i => e (x.2 i) j)
      invFun := fun u => (e.symm (fun j => (u j).1), fun i => e.symm (fun j => (u j).2 i))
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨a,b⟩
    apply Prod.ext
    · exact e.symm_apply_apply a
    · funext i
      exact e.symm_apply_apply (b i)
  · intro u
    funext j
    apply Prod.ext
    · exact congrFun (e.apply_symm_apply (fun i => (u i).1)) j
    · funext i
      exact congrFun (e.apply_symm_apply (fun j => (u j).2 i)) j

theorem crt_int_cast (p : J→ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (a : ℤ) (h : I→ℤ) (j : J) :
    cubeCRT p hp (a,fun i => (h i : ZMod (∏ j,p j))) j =
      ((a:ZMod (p j)),fun i => (h i:ZMod (p j))) := by
  apply Prod.ext
  · change ZMod.prodEquivPi p hp (a:ZMod (∏ j,p j)) j = _
    rw [ZMod.prodEquivPi_apply,map_intCast]
  · funext i
    change ZMod.prodEquivPi p hp (h i:ZMod (∏ j,p j)) j = _
    rw [ZMod.prodEquivPi_apply,map_intCast]

theorem crt_eval (p : J→ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j))) (v : I→Bool)
    (x : ZMod (∏ j,p j) × (I→ZMod (∏ j,p j))) (j : J) :
    eval v (cubeCRT p hp x j) = (ZMod.prodEquivPi p hp) (eval v x) j := by
  let e := ZMod.prodEquivPi p hp
  let f : ZMod (∏ j,p j) →+* ZMod (p j) :=
    (Pi.evalRingHom (fun j => ZMod (p j)) j).comp e.toRingHom
  change f x.1 + (∑ i, if v i then f (x.2 i) else 0) =
    f (x.1 + ∑ i, if v i then x.2 i else 0)
  rw [map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  cases v i <;> simp

def crtFilteredEquiv (p : J→ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (Good : ∀ j, ZMod (p j) × (I→ZMod (p j)) → Prop) :
    {x // ∀ j, Good j (cubeCRT p hp x j)} ≃ (∀ j, Subtype (Good j)) where
  toFun x j := ⟨cubeCRT p hp x.val j,x.property j⟩
  invFun u := ⟨(cubeCRT p hp).symm (fun j => (u j).val),by
    intro j
    rw [(cubeCRT p hp).apply_symm_apply]
    exact (u j).property⟩
  left_inv x := Subtype.ext ((cubeCRT p hp).symm_apply_apply x.val)
  right_inv u := by
    funext j
    apply Subtype.ext
    exact congrFun ((cubeCRT p hp).apply_symm_apply (fun i => (u i).val)) j

theorem crtFilteredCard (p : J→ℕ) (hp : Pairwise (fun i j => (p i).Coprime (p j)))
    (Good : ∀ j, ZMod (p j) × (I→ZMod (p j)) → Prop) :
    Nat.card {x // ∀ j, Good j (cubeCRT p hp x j)} =
      ∏ j, Nat.card (Subtype (Good j)) := by
  rw [Nat.card_congr (crtFilteredEquiv p hp Good),Nat.card_pi]

#print axioms crt_int_cast
#print axioms crt_eval
#print axioms crtFilteredCard
end DotsCubeDensity
