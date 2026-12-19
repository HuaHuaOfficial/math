import ReciprocalSums.Cohomology.CrossMProduct
import ReciprocalSums.LevelStructures.CrossKReduction

/-! An adjacent pair specializes to the same Frobenius in the two-root model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Ω Γ ι Quad)
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.EllipticCurves.Center Filter Finset
open scoped Classical Topology
open ReciprocalSums.Frobenius (ZI)
open ReciprocalSums.EllipticCurves.Good (Inertia)
open ReciprocalSums.EllipticCurves.Derivative (Place)
variable {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {α β : ℚ} {χ : Quad ℚ} {f : Geom α β →+ fiber α β ℓ k} {σ : cutGroup χ}
    {X X' Y Y' : Geom α β}

structure Coupled (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    (f : Geom α β →+ fiber α β ℓ k) (σ : cutGroup χ) (X Y : Geom α β) : Prop where
  old : AbelianAt χ X
  new : AbelianAt χ Y
  period : move α β (σ^(ℓ+1)) Y=Y
  norm : orbitTrace σ (ℓ+1) Y=Series.pointTrace (E α β) ℓ • X
  reduction : ∀ t : cutGroup χ, f (move α β t Y)=Series.power k (muBar α ℓ) (muBar β ℓ) (f (move α β t X))

theorem Coupled.move_both (h : Coupled ℓ f σ X Y) (t : cutGroup χ) :
    Coupled ℓ f σ (move α β t X) (move α β t Y) := by
  refine ⟨h.old.transport t,h.new.transport t,by rw [h.new.commute,h.period],?_,?_⟩
  · rw [←map_zsmul,←h.norm,orbitTrace,orbitTrace,map_sum]
    exact sum_congr rfl fun j _ => h.new.commute _ _
  · intro a
    rw [←move_mul,←move_mul,h.reduction]

theorem Coupled.add (h : Coupled ℓ f σ X Y) (g : Coupled ℓ f σ X' Y') :
    Coupled ℓ f σ (X+X') (Y+Y') := by
  refine ⟨h.old.add g.old,h.new.add g.new,by rw [map_add,h.period,g.period],?_,?_⟩
  · rw [smul_add,←h.norm,←g.norm]
    simp only [orbitTrace,map_add,sum_add_distrib]
  · intro t
    rw [map_add,map_add,map_add,map_add,map_add,h.reduction,g.reduction]

theorem Coupled.zero (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [CharP k ℓ]
    (f : Geom α β →+ fiber α β ℓ k) (σ : cutGroup χ) :
    Coupled ℓ f σ 0 0 :=
  ⟨abelian_zero χ,abelian_zero χ,map_zero _,by simp [orbitTrace],by simp⟩

theorem Coupled.nsmul (h : Coupled ℓ f σ X Y) (n : ℕ) :
    Coupled ℓ f σ (n • X) (n • Y) := by
  induction n with
  | zero => rw [zero_smul,zero_smul];exact Coupled.zero ℓ f σ
  | succ n ih => rw [succ_nsmul,succ_nsmul];exact ih.add h

theorem Coupled.sum {I : Type*} (t : Finset I) (x y : I → Geom α β)
    (h : ∀ i ∈ t, Coupled ℓ f σ (x i) (y i)) :
    Coupled ℓ f σ (∑ i ∈ t,x i) (∑ i ∈ t,y i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Coupled.zero ℓ f σ
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Coupled.product (h : Coupled ℓ f σ X Y) (l : List (Place χ)) :
    Coupled ℓ f σ (Triad.product l X) (Triad.product l Y) := by
  induction l with
  | nil => exact h
  | cons p l ih =>
    rw [Triad.product,Triad.product,diffPoint,diffPoint]
    exact Coupled.sum _ _ _ fun j _ => (ih.move_both _).nsmul j

def Adjacent (j : Place χ) (X Y : Geom α β) : Prop :=
  move α β j.inertia X=X ∧
    ∃ (_ : Fact j.q.Prime) (k : Type) (_h : Field k) (_ : CharP k j.q) (_ : IsAlgClosed k)
      (ρ : ZI →+* k) (f : Geom α β →+ fiber α β j.q k),
      Reduction α β j.q ρ j.frob f ∧ Inertia ρ j.inertia.val ∧ Coupled j.q f j.inertia X Y

end ReciprocalSums.CrossPrime.Triad
