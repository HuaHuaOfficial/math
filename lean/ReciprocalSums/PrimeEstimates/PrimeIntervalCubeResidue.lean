import ReciprocalSums.PrimeEstimates.PrimeIntervalCubeChart

noncomputable section
open Finset
open scoped BigOperators Classical
namespace ReciprocalSums.Diophantine.IntervalCube
variable {I : Type*}

def residue (d : ℤ) (p : ℤ × (I→ℤ)) : ℤ × (I→ℤ) :=
  (p.1%d,fun i => p.2 i%d)

def quotient (d : ℤ) (p : ℤ × (I→ℤ)) : ℤ × (I→ℤ) :=
  (p.1/d,fun i => p.2 i/d)

theorem reconstruct (d : ℤ) (p : ℤ × (I→ℤ)) :
    scaleTranslate d (residue d p) (quotient d p)=p := by
  apply Prod.ext
  · change p.1%d+d*(p.1/d)=p.1
    rw [mul_comm d]
    exact Int.emod_add_ediv_mul _ _
  · funext i
    change p.2 i%d+d*(p.2 i/d)=p.2 i
    rw [mul_comm d]
    exact Int.emod_add_ediv_mul _ _

theorem residue_after_scale {d : ℤ} (r p : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    residue d (scaleTranslate d r p)=r := by
  apply Prod.ext
  · change (r.1+d*p.1)%d=r.1
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hr.1.1 hr.1.2]
  · funext i
    change (r.2 i+d*p.2 i)%d=r.2 i
    rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (hr.2 i).1 (hr.2 i).2]

theorem quotient_after_scale {d : ℤ} (hd : 0<d) (r p : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    quotient d (scaleTranslate d r p)=p := by
  apply Prod.ext
  · change (r.1+d*p.1)/d=p.1
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt hd),Int.ediv_eq_zero_of_lt hr.1.1 hr.1.2,zero_add]
  · funext i
    change (r.2 i+d*p.2 i)/d=p.2 i
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt hd),Int.ediv_eq_zero_of_lt (hr.2 i).1 (hr.2 i).2,zero_add]

def ChartFiber (d H : ℤ) (r : ℤ × (I→ℤ)) :=
  {p : ℤ × (I→ℤ) // Between 1 H (scaleTranslate d r p)}

def ResidueSlice (d H : ℤ) (r : ℤ × (I→ℤ)) :=
  {p : ℤ × (I→ℤ) // Between 1 H p ∧ residue d p=r}

def residue_slice_equiv {d H : ℤ} (hd : 0<d) (r : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    ChartFiber d H r ≃ ResidueSlice d H r where
  toFun p := ⟨scaleTranslate d r p.val,⟨p.property,residue_after_scale r p.val hr⟩⟩
  invFun p := ⟨quotient d p.val,by
    have h := (congrArg (fun z => scaleTranslate d z (quotient d p.val)) p.property.2.symm).trans
      (reconstruct d p.val)
    exact (congrArg (Between 1 H) h).mpr p.property.1⟩
  left_inv p := Subtype.ext (quotient_after_scale hd r p.val hr)
  right_inv p := by
    apply Subtype.ext
    change scaleTranslate d r (quotient d p.val)=p.val
    exact (congrArg (fun z => scaleTranslate d z (quotient d p.val)) p.property.2.symm).trans
      (reconstruct d p.val)

theorem residue_slice_count {d H : ℤ} (hd : 0<d) (r : ℤ × (I→ℤ)) (hr : SmallRemainder d r) :
    Nat.card (ChartFiber d H r) = Nat.card (ResidueSlice d H r) :=
  Nat.card_congr (residue_slice_equiv hd r hr)

end ReciprocalSums.Diophantine.IntervalCube
