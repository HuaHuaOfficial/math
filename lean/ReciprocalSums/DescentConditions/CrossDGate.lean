import ReciprocalSums.DescentConditions.CrossDBill
import ReciprocalSums.DescentCohomology.CTJoint

/-! Integral split gate, with the point-independent odd price outside it. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair CM.AxisPair.Solving
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {m:ℚ} {g:G} {J:ℕ}
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.Frobenius Finset
local notation "O" => ℤ_[2]
variable {v:ℕ→L} {r:ℕ→ℕ→k} {h:ℕ} {δ:ℚ}
variable {Z:Points (m:C)→+C} {u:O}
variable {t:G→*Multiplicative (I h)} {V:I h→Geom (m:k)} {Y:I h→C}

def gate (d i:I h) : O :=
  (if i=0 then 32 else 0) - (if i= -d then 16 else 0)

theorem gate_total (d:I h) : (∑i,gate d i)=16 := by
  simp only [gate,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  norm_num

theorem gate_spec (d:I h) (η:AddChar (I h) C) :
    hear CM.Tate.incl η (gate d)=16*(2-η (-d)) := by
  have ht (i:I h) : η i * CM.Tate.incl (gate d i) =
      (if i=0 then η i*32 else 0)-(if i= -d then η i*16 else 0) := by
    unfold gate
    rw [map_sub]
    split_ifs <;> simp only [map_ofNat,map_zero] <;> ring
  simp only [hear,ht,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,AddChar.map_zero_eq_one]
  ring

theorem weighted_charge (hv:Shift t V)
    (hcmp:∀i,Z (local_view m (V i))=CM.Tate.incl u*(δ:C)*Y i)
    {c:I h→k} {x:L} (he:SplitBill (m:=m) g x h t Z V c)
    (η:AddChar (I h) C) :
    let d:=(t g).toAdd
    phase g x (2^h) (η d) * weighted η id (pulse c) =
      hear CM.Tate.incl η (gate d) *
      ((price (grade m):C)*CM.Tate.incl u*(δ:C))*weighted η id Y := by
  intro d
  have row (i:I h) : toC (weave g x (2^h) d c i)=
      (16*(price (grade m):C))*(CM.Tate.incl u*(δ:C)*(Y i+Y i-Y (i+d))) := by
    have hi : toC (weave g x (2^h) d c i)=
        Z (local_view m (markP g (V i))) := he i
    rw [hi,markP,strike,hv g i]
    simp only [map_nsmul,map_sub,map_add,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,hcmp]
    dsimp only [d]
    ring
  rw [←weave_weight,gate_spec]
  have e : 16*(2-η (-d)) * ((price (grade m):C)*CM.Tate.incl u*(δ:C))*weighted η id Y =
      (16*(price (grade m):C))*(CM.Tate.incl u*(δ:C)*
        (weighted η id Y+weighted η id Y-weighted η id (Y ∘ Equiv.addRight d))) := by
    rw [relabel η id Y (Equiv.addRight d) d (fun _=>rfl)]
    ring
  rw [e]
  unfold weighted
  rw [←sum_add_distrib,←sum_sub_distrib,mul_sum,mul_sum]
  refine sum_congr rfl fun i _=>?_
  rw [Function.comp_apply,row,Function.comp_apply,Equiv.coe_addRight]
  ring

end ReciprocalSums.CrossDyad.Node
end
