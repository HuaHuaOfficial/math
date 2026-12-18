import ReceiverDigit
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Compactness.Compact
import DotsRamWire

/-! CP1052–1060. Integral descent without a normalized field trace:
on a finitely generated free lattice a primitive vector has an odd
coordinate. Compactness patches the additive maps on *all* finite
sublattices simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical

theorem odd_coord {V:Type} [AddCommGroup V] [Module.Free ℤ V]
    [Module.Finite ℤ V] (v:V) (hv:∀y:V,(2:ℤ) • y≠v) :
    ∃f:V→+ℤ_[2],f v=1:=by
  let B:=Module.Free.chooseBasis ℤ V
  have hi:∃i,¬(2:ℤ)∣B.repr v i:=by
    by_contra! h
    choose a ha using h
    apply hv (∑i,a i • B i)
    rw [Finset.smul_sum]
    refine Eq.trans ?_ (B.sum_repr v)
    exact Finset.sum_congr rfl fun i _=>by rw [ha,smul_smul]
  obtain ⟨i,hi⟩:=hi
  have he:IsUnit ((B.repr v i:ℤ):ℤ_[2]):=by
    apply unit_at_top (n:=1) le_rfl
    rw [map_intCast]
    change IsUnit (↑(B.repr v i):ZMod 2)
    apply isUnit_iff_ne_zero.mpr
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using hi
  let u:=he.unit
  let f:V→+ℤ_[2]:=
    {toFun:=fun y=>(u⁻¹:ℤ_[2]ˣ).val*((B.repr y i:ℤ):ℤ_[2])
     map_zero':=by simp
     map_add':=by intro y z;simp [mul_add]}
  exact ⟨f,show (u⁻¹:ℤ_[2]ˣ).val*u.val=1 from Units.inv_mul u⟩

theorem retract_all {V:Type} [AddCommGroup V] [Module.IsTorsionFree ℤ V]
    (v:V) (hv:∀y:V,(2:ℤ) • y≠v) : ∃f:V→+ℤ_[2],f v=1:=by
  let C (E:Finset V) : Set (V→ℤ_[2]) :=
    {f|f v=1} ∩ ⋂ x∈E, ⋂ y∈E,{f|f (x+y)=f x+f y}
  have hc (E:Finset V) : IsClosed (C E):=by
    apply IsClosed.inter
    · exact isClosed_eq (continuous_apply _) continuous_const
    exact isClosed_iInter fun x=>isClosed_iInter fun _=>isClosed_iInter fun y=>
      isClosed_iInter fun _=>isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  have hn (E:Finset V) : (C E).Nonempty:=by
    let L:=Submodule.span ℤ ((insert v E:Finset V):Set V)
    have hl (x:V) (hx:x∈E):x∈L:=Submodule.subset_span (Finset.mem_insert_of_mem hx)
    have hu:v∈L:=Submodule.subset_span (Finset.mem_insert_self _ _)
    have : Module.Finite ℤ L:=by unfold L;infer_instance
    obtain ⟨φ,hφ⟩:=odd_coord (⟨v,hu⟩:L) (fun y hy=>hv y.val (congrArg Subtype.val hy))
    let f:V→ℤ_[2]:=fun x=>if hx:x∈L then φ ⟨x,hx⟩ else 0
    refine ⟨f,?_,?_⟩
    · change f v=1
      rw [show f v=φ ⟨v,hu⟩ from dite_eq_left hu,hφ]
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    intro x hx y hy
    simp only [f,dite_eq_left (hl x hx),dite_eq_left (hl y hy),dite_eq_left (L.add_mem (hl x hx) (hl y hy))]
    exact map_add φ (⟨x,hl x hx⟩:L) ⟨y,hl y hy⟩
  have hm {E D:Finset V} (h:E⊆D):C D⊆C E:=by
    simp only [C,Set.subset_def,Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter]
    exact fun _ hf=>⟨hf.1,fun x hx y hy=>hf.2 x (h hx) y (h hy)⟩
  have hd:Directed (· ⊇ ·) C:=by
    intro E D
    exact ⟨E∪D,hm Finset.subset_union_left,hm Finset.subset_union_right⟩
  obtain ⟨f,hf⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd hn (fun E=>(hc E).isCompact) hc
  have ha (x y:V):f (x+y)=f x+f y:=by
    have h:=(Set.mem_iInter.mp hf {x,y}).2
    simp only [Set.mem_iInter,Set.mem_ofPred_eq] at h
    exact h x (by simp) y (by simp)
  have h₀:f 0=0:=add_left_cancel (show f 0+f 0=f 0+0 by rw [←ha,add_zero,add_zero])
  exact ⟨{toFun:=f,map_zero':=h₀,map_add':=ha},(Set.mem_iInter.mp hf ∅).1⟩

#print axioms odd_coord
#print axioms retract_all
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end

/-! CP1061–1071. The coefficient clock may move with the conductor.
Nevertheless one additive integral projection respects every finite
rational congruence, at *any* clock. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire IsUltrametricDist
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

theorem half_clock {x:D} (h:x∈coeffs) (i:ℤ) :
    ‖x i‖≤1/2 ↔ ‖x (i+1)‖≤1/2:=by
  have hx:=Wire.first h i
  constructor
  · intro hi
    rw [←sub_add_cancel (x (i+1)) (x i^2)]
    refine add_norm_le hx ?_
    rw [norm_pow,sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Wire.bound h i)).trans hi
  intro hi
  apply Wire.discrete h
  have hs:‖x i^2‖≤1/2:=by
    have h' : ‖x i^2-x (i+1)‖≤1/2:=by rwa [norm_sub_rev]
    rw [←sub_add_cancel (x i^2) (x (i+1))]
    exact add_norm_le h' hi
  rw [norm_pow] at hs
  nlinarith

theorem shift_half {x:D} (h:x∈coeffs) {i:ℤ} (h₀:‖x i‖≤1/2) (j:ℤ) :
    ‖x j‖≤1/2:=by
  have ht (k:ℤ) : ‖x (i+k)‖≤1/2:=by
    induction k using Int.induction_on with
    | zero => simpa using h₀
    | succ n ih => rw [←add_assoc];exact (half_clock h _).mp ih
    | pred n ih =>
      apply (half_clock h _).mpr
      rwa [show i+(-(n:ℤ)-1)+1=i+ -(n:ℤ) by ring]
  simpa using ht (j-i)

theorem projection :
    ∃f:coeffs→+ℤ_[2],f 1=1:=by
  have : Module.IsTorsionFree ℤ coeffs:=by
    constructor
    intro n hn u v h
    apply Subtype.ext
    funext i
    have h₀:n≠0:=isRegular_iff_ne_zero.mp hn
    have he:n • u.val i=n • v.val i:=congrFun (congrArg Subtype.val h) i
    rw [zsmul_eq_mul,zsmul_eq_mul] at he
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr h₀) he
  apply retract_all
  intro y hy
  have e: (2:K₂)*y.val 0=1:=by
    rw [zsmul_eq_mul,Int.cast_ofNat] at hy
    exact congrFun (congrArg Subtype.val hy) 0
  have hb:=Wire.bound y.property 0
  have hh:=congrArg norm e
  rw [norm_mul,two_norm,norm_one] at hh
  linarith

theorem clock_zero (f:coeffs→+ℤ_[2]) (i:ℤ) (k:ℕ) (x:coeffs)
    (hx:‖x.val i‖≤(1/2:ℝ)^k) : red k (f x)=0:=by
  rw [red_zero]
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hu:‖x.val i‖≤1/2:=hx.trans
      (pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k))
    let y:coeffs:=⟨Wire.half x.val,Wire.halve x.property (shift_half x.property hu)⟩
    have he:x=(2:ℤ) • y:=by
      rw [zsmul_eq_mul,Int.cast_ofNat]
      exact Subtype.ext (Wire.two_half x.val).symm
    have hy:‖y.val i‖≤(1/2:ℝ)^k:=by
      change ‖x.val i/2‖≤_
      rw [norm_div,two_norm,div_le_iff₀ (by norm_num),←pow_succ]
      exact hx
    rw [he,map_zsmul,zsmul_eq_mul,Int.cast_ofNat,pow_succ']
    exact mul_dvd_mul_left _ (ih y hy)

theorem red_close (x y:ℤ_[2]) (k:ℕ) (he:red k x=red k y) :
    ‖incl x-incl y‖≤(1/2:ℝ)^k:=by
  rw [←sub_eq_zero,←map_sub,red_zero] at he
  obtain ⟨a,ha⟩:=he
  rw [←map_sub,ha,map_mul,map_pow,map_ofNat,norm_mul,norm_pow,two_norm,incl_norm]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem clock_read (f:coeffs→+ℤ_[2]) (hf:f 1=1) (i:ℤ) (k:ℕ) (x:coeffs)
    (y:ℤ_[2]) (hx:‖x.val i-incl y‖≤(1/2:ℝ)^k) : red k (f x)=red k y:=by
  let v:ℕ:=(red k y).val
  have hv:red k (v:ℤ_[2])=red k y:=by rw [map_natCast];exact ZMod.natCast_zmod_val _
  have hh:‖(x-(v:coeffs)).val i‖≤(1/2:ℝ)^k:=by
    have he:=red_close y v k hv.symm
    rw [map_natCast] at he
    change ‖(x.val-(v:D)) i‖≤_ 
    rw [Pi.sub_apply,Pi.natCast_apply,←sub_add_sub_cancel (x.val i) (incl y) (v:K₂)]
    exact add_norm_le hx he
  have hz:=clock_zero f i k _ hh
  have hm:f (v:coeffs)=(v:ℤ_[2]):=by
    simpa only [nsmul_eq_mul,mul_one,hf] using map_nsmul f v (1:coeffs)
  rwa [map_sub,hm,map_sub,hv,sub_eq_zero] at hz

#print axioms half_clock
#print axioms shift_half
#print axioms projection
#print axioms clock_zero
#print axioms red_close
#print axioms clock_read
end DotsCurve.Center.Receiver.CM.AxisPair.Pulse
end