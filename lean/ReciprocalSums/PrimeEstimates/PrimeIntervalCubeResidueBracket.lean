import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeResidue

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.IntervalCube
variable {I : Type*} [DecidableEq I] [Fintype I]

abbrev BoundedCube (I : Type*) [DecidableEq I] [Fintype I] (l u : ℤ) :=
  {p : ℤ × (I→ℤ) // Between l u p}

def boundedEquiv (l u : ℤ) : BoundedCube I l u ≃ IntCube I (u-l+1) where
  toFun p := ⟨(p.val.1-l+1,p.val.2),fun S => by
    have h := p.property S
    simp only [atVertex] at h ⊢
    constructor <;> omega⟩
  invFun p := ⟨(p.val.1+l-1,p.val.2),fun S => by
    have h := p.property S
    simp only [atVertex]
    constructor <;> omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change p.val.1-l+1+l-1=p.val.1
      omega
    · rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change p.val.1+l-1-l+1=p.val.1
      omega
    · rfl

theorem boundedFinite (l u : ℤ) : Finite (BoundedCube I l u) := by
  let N := u-l+1
  let M := 2*N.natAbs+1
  let _ : NeZero M := ⟨by simp [M]⟩
  have hm : 2*N<(M:ℤ) := by
    have hN : N≤(N.natAbs:ℤ) := (Int.le_natAbs (a:=N))
    dsimp [M]
    omega
  let _ : Finite (CyclicCube I N M) := by unfold CyclicCube; infer_instance
  exact Finite.of_injective _ ((boundedEquiv l u).trans (cubeEquiv hm)).injective

theorem bounded_count_split {l u l' u' : ℤ} (hl : l≤l') (hu : u'≤u) :
    Nat.card (BoundedCube I l u)=
      Nat.card (BoundedCube I l' u')+Nat.card (Boundary I l u l' u') := by
  classical
  let X := BoundedCube I l u
  let P : X→Prop := fun p => Between l' u' p.val
  let e₁ : Subtype P ≃ BoundedCube I l' u' :=
    { toFun := fun p => ⟨p.val.val,p.property⟩
      invFun := fun p => ⟨⟨p.val,fun S => ⟨hl.trans (p.property S).1,(p.property S).2.trans hu⟩⟩,
        p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {p : X // ¬P p} ≃ Boundary I l u l' u' :=
    { toFun := fun p => ⟨p.val.val,⟨p.val.property,p.property⟩⟩
      invFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Finite X := boundedFinite l u
  have h := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,Nat.card_congr e₁,Nat.card_congr e₂] at h
  exact h.symm

/-- The count for any residue class is in the same interval of length
O_r((1+H/d)^r), derived before averaging against any good-residue set. -/
theorem residue_count_bracket {d H : ℤ} (hd : 0<d)
    (hH : (Fintype.card I:ℤ)+2≤H/d)
    (r : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    let C : ℤ := (Fintype.card I:ℤ)+1
    let L := H/d
    let U := ((2*(L+C)).toNat+1)^(Fintype.card I) * (2*C+1).toNat
    Nat.card (BoundedCube I 1 (L-C)) ≤ Nat.card (ResidueSlice d H r) ∧
    Nat.card (ResidueSlice d H r) ≤ Nat.card (BoundedCube I 1 (L-C))+
      2^(Fintype.card I)*U := by
  intro C L U
  let Out := BoundedCube I (-C) L
  let Inn := BoundedCube I 1 (L-C)
  have hC : 0≤C := by dsimp [C]; positivity
  have hnest₁ : -C≤1 := by omega
  have hnest₂ : 1≤L-C := by dsimp [C,L]; omega
  have hnest₃ : L-C≤L := by omega
  have houter (p : ChartFiber d H r) : Between (-C) L p.val :=
    (remainder_chart_sandwich hd r p.val hr).2 p.property
  have hinner (p : Inn) : Between 1 H (scaleTranslate d r p.val) :=
    (remainder_chart_sandwich hd r p.val hr).1 p.property
  let io : ChartFiber d H r → Out := fun p => ⟨p.val,houter p⟩
  let ii : Inn → ChartFiber d H r := fun p => ⟨p.val,hinner p⟩
  have hio : Function.Injective io := fun _ _ h => Subtype.ext (congrArg (fun y => y.val) h)
  have hii : Function.Injective ii := fun _ _ h => Subtype.ext (congrArg (fun y => y.val) h)
  let _ : Finite Out := boundedFinite (-C) L
  let _ : Finite (ChartFiber d H r) := Finite.of_injective io hio
  rw [← residue_slice_count hd r hr]
  constructor
  · exact Nat.card_le_card_of_injective ii hii
  · refine (Nat.card_le_card_of_injective io hio).trans ?_
    change Nat.card (BoundedCube I (-C) L) ≤ _
    rw [bounded_count_split (I:=I) hnest₁ hnest₃]
    apply Nat.add_le_add_left
    have hb := cube_boundary_count (I:=I) hnest₁ hnest₂ hnest₃
    have hfinish : (1+C) + (L-(L-C)) = 2*C+1 := by ring
    simpa only [sub_neg_eq_add,hfinish,U] using hb

end ReciprocalSums.Diophantine.IntervalCube
