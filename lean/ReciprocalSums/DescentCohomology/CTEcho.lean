import ReciprocalSums.DescentCohomology.CTJoint
import ReciprocalSums.DescentCohomology.CTRotate

/-!
# Simultaneously normalize both addresses of the Gauss pair

The same unramified trace correction works when the Frobenius shift has
a ramified component.  The involution below reflects *both* coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver.CM AxisPair
open ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Ink PowerSeries Finset IsLocalRing
open ReciprocalSums.Frobenius ReciprocalSums.Selmer
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]
variable {n h N:ℕ} {g:G} {v:ℕ→L} {r:ℕ→ℕ→k}

def Corrects.both (e:Corrects g v r) (d:I N×I h) (j:I N×I h) : O :=
  ∑i∈range (2^h),if i•d=j then e.entry h i else 0

theorem Corrects.both_sum (e:Corrects g v r) (d:I N×I h) :
    ∑j,e.both d j=1 := by
  unfold both
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true]
  apply PadicInt.ext
  rw [PadicInt.coe_sum,PadicInt.coe_one]
  exact e.center _

def beam (u:Oˣ) (x:I N×I h→O) (j:I N×I h) :=
  x ((ReciprocalSums.DescentCohomology.Ink.relabel N h u).symm j)

def reverseBoth (x:I N×I h→O) (j:I N×I h) := x (-j)

def facet (x:I N×I h→O) (θ:Pulse.Test N) (η:Pulse.Test h) :=
  weighted (Pulse.duplex θ η) id (pulse (fun i=>(x i:k)))

theorem facet_eq (x:I N×I h→O) (θ:Pulse.Test N) (η:Pulse.Test h) :
    facet x θ η=∑j:I N×I h,θ j.1*η j.2*Tate.incl (x j) := by
  simp only [incl_scalar]
  rfl

theorem facet_reverse (x:I N×I h→O) (θ:Pulse.Test N) (η:Pulse.Test h) :
    facet (reverseBoth x) θ η=facet x θ⁻¹ η⁻¹ := by
  rw [facet_eq,facet_eq]
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.neg (I N×I h))]
  simp only [Equiv.neg_apply,reverseBoth,neg_neg,Prod.fst_neg,Prod.snd_neg,AddChar.inv_apply]

theorem facet_beam (u:Oˣ) (x:I N×I h→O) (θ:Pulse.Test N) (η:Pulse.Test h) :
    facet (beam u x) θ η=facet x (inverseTest u θ) η := by
  rw [facet_eq,facet_eq]
  conv_lhs=>rw [←Equiv.sum_comp (ReciprocalSums.DescentCohomology.Ink.relabel N h u)]
  simp only [beam,Equiv.symm_apply_apply]
  rfl

theorem Corrects.both_phase (e:Corrects g v r) (d:I N×I h) (hd:(2:ℕ)^h•d=0)
    (θ:Pulse.Test N) (η:Pulse.Test h) :
    facet (e.both d) θ η=phase g (v h) (2^h) (Pulse.duplex θ η d)⁻¹*
      phase g (v h) (2^h) (Pulse.duplex θ η d) := by
  let α:=Pulse.duplex θ η
  have hz:α d^(2^h:ℕ)=1:=by rw [←AddChar.map_nsmul_eq_pow,hd,AddChar.map_zero_eq_one]
  change facet (e.both d) θ η=phase g (v h) _ (α d)⁻¹ * phase g (v h) _ (α d)
  rw [←(e.tested h _ hz (char_finite α d).2).1,facet_eq]
  change (∑j,α j*Tate.incl (e.both d j))=_
  simp only [both,map_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw [sum_eq_single (i•d)]
  · rw [ite_eq_left rfl,AddChar.map_nsmul_eq_pow,incl_scalar,mul_comm]
    rfl
  · intro j _ hj
    rw [ite_eq_right (Ne.symm hj),map_zero,mul_zero]
  · simp

theorem hear_facet (h₂:(2:O)∈maximalIdeal O)
    {θ:Pulse.Test (n+1)} {π:RootRing O n→+*K₂} (hπ:Ray.Positioned π θ)
    (x:I (n+1)×I h→O) (η:Pulse.Test h) :
    hear π η (harvest h₂ n x)=facet x θ η := by
  rw [facet_eq]
  exact read_harvest h₂ (RingHom.id _) hπ η x

theorem phase_read (h₂:(2:O)∈maximalIdeal O)
    {θ:Pulse.Test (n+1)} {π:RootRing O n→+*K₂} (hπ:Ray.Positioned π θ)
    (e:Corrects g v r) (d:I (n+1)×I h) (hd:(2:ℕ)^h•d=0)
    (u:Oˣ) (η:Pulse.Test h) :
    let z:=Pulse.duplex (inverseTest u θ) η d
    hear π η (harvest h₂ n (beam u (e.both d)))=
      phase g (v h) (2^h) z⁻¹ * phase g (v h) (2^h) z := by
  rw [hear_facet h₂ hπ,facet_beam,e.both_phase d hd]

theorem beam_top (x:I N×I h→O) (u:Oˣ) :
    constantCoeff (constantCoeff (press (beam u x)))=∑j,x j := by
  rw [press_zero,stamp_aug,sum_comm,←Fintype.sum_prod_type (beam u x)]
  exact Equiv.sum_comp (ReciprocalSums.DescentCohomology.Ink.relabel N h u).symm x

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
