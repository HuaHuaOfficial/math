import DotsCTPrint
import DotsCMPulseExact

/-!
# Entire tame-table recovery, not just primitive values on that axis

Every theta is fixed before this lemma.  The second axis must be read
at every eta; one cannot replace these by just the top conductor.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace DotsCT.Ink
open PowerSeries Finset
open DotsCurve.Center.Receiver.CM
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {R:Type} [CommRing R] {h n N:ℕ}

def hear (φ:R→+*K₂) (η:AddChar (I h) K₂) (f:I h→R) :=
  ∑i:I h,η i*φ (f i)

theorem heard {φ:R→+*K₂} (hp:Function.Injective φ) {f g:I h→R}
    (hf:∀η:AddChar (I h) K₂,hear φ η f=hear φ η g) : f=g := by
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^h)
  obtain ⟨ψ,hψ⟩ : ∃ψ:AddChar (I h) K₂,ψ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  funext t
  apply hp
  have recov (u:I h→R) : (∑x:I h,hear φ (ψ.mulShift x) u * ψ (-(x*t))) =
      (Fintype.card (I h):K₂)*φ (u t) := by
    simp only [hear,AddChar.mulShift_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _=∑j:I h,(if j=t then (Fintype.card (I h):K₂)*φ (u j) else 0) := by
        refine Finset.sum_congr rfl (fun j _=>?_)
        simp_rw [mul_right_comm (ψ _) (φ (u j)),←AddChar.map_add_eq_mul,←sub_eq_add_neg,←mul_sub]
        rw [←Finset.sum_mul,AddChar.sum_mulShift _ hψ]
        simp [sub_eq_zero]
      _=_:=by simp
  have hn:(Fintype.card (I h):K₂)≠0:=by
    exact_mod_cast (Fintype.card_pos (α:=I h)).ne'
  apply mul_left_cancel₀ hn
  rw [←recov,←recov]
  exact sum_congr rfl fun i _=>congrArg (fun z=>z*ψ (-(i*t))) (hf _)

theorem hear_pair (φ:R→+*K₂) (η:AddChar (I h) K₂) (f g:I h→R) :
    hear φ η (pair f g)=hear φ η f*hear φ η g := by
  simp only [hear,pair,map_sum,map_mul]
  conv_lhs=>simp only [mul_sum]
  rw [sum_comm]
  conv_rhs=>rw [sum_mul]
  refine sum_congr rfl fun i _=>?_
  rw [mul_sum]
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.addRight i)]
  refine sum_congr rfl fun j _=>?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,AddChar.map_add_eq_mul]
  ring

theorem hear_neg (φ:R→+*K₂) (η:AddChar (I h) K₂) (f:I h→R) :
    hear φ η (fun i=>f (-i))=hear φ η⁻¹ f := by
  unfold hear
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.neg (I h))]
  refine sum_congr rfl fun i _=>?_
  simp only [Equiv.neg_apply,neg_neg,AddChar.inv_apply]

theorem hear_scale (φ:R→+*K₂) (η:AddChar (I h) K₂) (c:R) (f:I h→R) :
    hear φ η (fun i=>c*f i)=φ c*hear φ η f := by
  simp only [hear,mul_sum,map_mul]
  exact sum_congr rfl fun i _=>mul_left_comm _ _ _

theorem stamp_scale (c:R) (f:I h→R) :
    stamp (fun i=>c*f i)=C c*stamp f := by
  simp only [stamp,mul_sum,map_mul,mul_assoc]

def echo (h n:ℕ) (d:I h) (c:ℕ→R) (i:I h) :=
  ∑j∈range n, if j•d=i then c j else 0

theorem echo_total (n:ℕ) (d:I h) (c:ℕ→R) :
    ∑i:I h,echo h n d c i=∑j∈range n,c j := by
  unfold echo
  rw [sum_comm]
  simp

theorem hear_echo (φ:R→+*K₂) (η:AddChar (I h) K₂) (n:ℕ) (d:I h) (c:ℕ→R) :
    hear φ η (echo h n d c)=∑j∈range n,φ (c j)*(η d)^j := by
  simp only [hear,echo,map_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _=>?_
  rw [sum_eq_single (j•d)]
  · rw [ite_eq_left rfl,AddChar.map_nsmul_eq_pow,mul_comm]
  · intro i _ hi
    rw [ite_eq_right (Ne.symm hi),map_zero,mul_zero]
  · simp

theorem ink_injective : Function.Injective Tate.incl := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [←Tate.incl_norm,map_sub,hxy,sub_self,norm_zero]

theorem copy_of_center (c:I h→O) (f:I N×I h→O)
    (r:∀η:AddChar (I h) K₂,hear Tate.incl η c=
      ∑t:I N×I h,η t.2*Tate.incl (f t)) :
    stamp c=constantCoeff (press f) := by
  rw [press_zero]
  exact congrArg stamp (heard ink_injective (fun η=>(r η).trans (read_center η f).symm))

end DotsCT.Ink
#print axioms DotsCT.Ink.heard
#print axioms DotsCT.Ink.hear_pair
#print axioms DotsCT.Ink.hear_neg
#print axioms DotsCT.Ink.hear_echo
#print axioms DotsCT.Ink.copy_of_center
end

/-!
# A finite paired identity in the actual integral period quotient

The phase product is left explicit; only in a later step is its
augmentation used to conclude it is a unit.  No division by the
number of characters or by the height of a tame quotient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace DotsCT.Ink
open PowerSeries Finset
open DotsCurve.Center.Receiver.CM
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {h:ℕ}

def circle (f:I h→O) := pair f (fun i=>f (-i))

theorem hear_circle (η:AddChar (I h) K₂) (f:I h→O) :
    hear Tate.incl η (circle f)=hear Tate.incl η f*hear Tate.incl η⁻¹ f := by
  rw [circle,hear_pair,hear_neg]

structure FinitePair (den num:O) (phase gate value wave:I h→O) : Prop where
  unit_part : ∑j,phase j=1
  cost : ∑j,gate j=16
  balance : (fun j=>den^2 * pair phase (circle value) j)=
    fun j=>num^2 * pair (circle gate) wave j

theorem obtain_pair {den num:O} {phase gate value wave:I h→O}
    (δ:K₂) (α y:AddChar (I h) K₂→K₂)
    (hδ:Tate.incl den*δ=Tate.incl num)
    (hp:∑j,phase j=1) (hg:∑j,gate j=16)
    (hc:∀η,hear Tate.incl η phase=α η⁻¹*α η)
    (hv:∀η,α η*hear Tate.incl η value=hear Tate.incl η gate*δ*y η)
    (hw:∀η,hear Tate.incl η wave=y η*y η⁻¹) :
    FinitePair den num phase gate value wave := by
  refine ⟨hp,hg,heard ink_injective ?_⟩
  intro η
  rw [hear_scale,hear_scale,hear_pair,hear_pair,hear_circle,hear_circle,
      map_pow,map_pow,hc,hw,←hδ]
  calc
    _=Tate.incl den^2*((α η*hear Tate.incl η value)*(α η⁻¹*hear Tate.incl η⁻¹ value)):=by ring
    _=_:=by rw [hv,hv]; ring

theorem FinitePair.balanced {den num:O} {phase gate value wave:I h→O}
    (z:FinitePair den num phase gate value wave) :
    wrap h ∣ C den^2*(stamp phase*(stamp value*stamp (fun i=>value (-i))))-
      C num^2*((stamp gate*stamp (fun i=>gate (-i)))*stamp wave) := by
  have hm (a b:I h→O):reduce O h (stamp (pair a b))=
      reduce O h (stamp a)*reduce O h (stamp b):=by
    rw [←map_mul,reduce_iff]
    exact stamp_mul _ _
  have e:=congrArg (fun f:I h→O=>reduce O h (stamp f)) z.balance
  rw [←reduce_iff]
  simpa only [stamp_scale,map_mul,map_pow,circle,hm] using e

end DotsCT.Ink
#print axioms DotsCT.Ink.hear_circle
#print axioms DotsCT.Ink.obtain_pair
#print axioms DotsCT.Ink.FinitePair.balanced
end

/-!
# One finite arithmetic sheet, using the actual two-coordinate Pulse API

The function Y is the numerator (hence the explicit power of 2).
No division in a root ring; normalized pair equalities are cancelled
in the actual comparison field before applying the injective map.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace DotsCT.Ink
open PowerSeries Finset DotsCurve.Horizontal
open DotsCurve.Center.Receiver.CM
open AxisPair.Ray IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "Test" => AxisPair.Pulse.Test
variable {a h N n:ℕ} {Y:∀n:ℕ,Test n→Test h→K₂} {Z:Test h→K₂}

structure SheetAt (a N h:ℕ) (Z:Test h→K₂) (Y:∀n:ℕ,Test n→Test h→K₂)
    (R:Sheet O) : Prop where
  base : ∃c:I h→O, constantCoeff R=stamp c ∧ ∀η:Test h,
     (∑j:I h,η j*Tate.incl (c j))=Z η
  layers : ∀n:ℕ,a≤n+1→n+1≤N→∀h₂:(2:O)∈maximalIdeal O,
    ∃v:I h→RootRing O n,tame (specialize h₂ n) R=stamp v ∧
      ∀(θ:Test (n+1)),θ.IsPrimitive→∀{π:RootRing O n→+*K₂},Positioned π θ→
        ((∀η:Test h,(2:K₂)^((n+1)+2)*(∑j:I h,η j*π (v j))=Y (n+1) θ η) ∧
        (2:K₂)^((n+1)+2)*π (specialize h₂ n (edge R))=Y (n+1) θ 0)

theorem finite_sheet (hf:AxisPair.Pulse.FiniteSheet a N h Z Y) :
    ∃R:Sheet O,SheetAt a N h Z Y R := by
  obtain ⟨f,hz,ht⟩:=hf
  refine ⟨press f,⟨⟨_,press_zero f,fun η=>(read_center η f).trans (hz η)⟩,?_⟩⟩
  intro n hn hn' h₂
  let p:I N→+*I (n+1) := ZMod.castHom (pow_dvd_pow 2 hn') (I (n+1))
  refine ⟨harvest h₂ n f,tame_stamp _ _,?_⟩
  intro θ hθ π hπ
  have he:=simultaneous h₂ p hπ f
  have e (η:Test h) : (2:K₂)^((n+1)+2)*spectrum p θ η f=Y (n+1) θ η :=
    ht (n+1) hn hn' θ η hθ
  exact ⟨fun η=>(congrArg ((2:K₂)^((n+1)+2)*·) (he.2.1 η)).trans (e η),
    (congrArg ((2:K₂)^((n+1)+2)*·) he.2.2.1).trans (e 0)⟩

theorem SheetAt.edge_value {R:Sheet O} (e:SheetAt a N h Z Y R)
    (hn:a≤n+1) (hn':n+1≤N) (h₂:(2:O)∈maximalIdeal O)
    {θ:Test (n+1)} (hθ:θ.IsPrimitive) {π:RootRing O n→+*K₂} (hπ:Positioned π θ)
    (B:PowerSeries O)
    (hv:Y (n+1) θ 0=(2:K₂)^((n+1)+2)*π (specialize h₂ n B)) :
    specialize h₂ n (edge R)=specialize h₂ n B := by
  obtain ⟨v,_,ht⟩:=e.layers n hn hn' h₂
  exact hπ.1 (mul_left_cancel₀ (show (2:K₂)^((n+1)+2)≠0 from pow_ne_zero _ (by norm_num : (2:K₂)≠0))
    ((ht θ hθ hπ).2.trans hv))

theorem SheetAt.unique_rows {R R':Sheet O} (e:SheetAt a N h Z Y R)
    (e':SheetAt a N h Z Y R') (hn:a≤n+1) (hn':n+1≤N)
    (h₂:(2:O)∈maximalIdeal O) :
    constantCoeff R=constantCoeff R' ∧
      tame (specialize h₂ n) R=tame (specialize h₂ n) R' := by
  obtain ⟨c,hc,ht⟩:=e.base
  obtain ⟨c',hc',ht'⟩:=e'.base
  obtain ⟨v,hv,hw⟩:=e.layers n hn hn' h₂
  obtain ⟨v',hv',hw'⟩:=e'.layers n hn hn' h₂
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^(n+1))
  obtain ⟨θ,hθ⟩ : ∃θ:Test (n+1),θ.IsPrimitive :=
    ⟨_,AddChar.zmodChar_primitive_of_primitive_root _ hζ⟩
  obtain ⟨π,hπ⟩:=positioned hθ
  rw [hc,hc',hv,hv']
  refine ⟨congrArg stamp (heard ink_injective (fun η=>(ht η).trans (ht' η).symm)),
    congrArg stamp (heard hπ.1 ?_)⟩
  intro η
  exact mul_left_cancel₀ (show (2:K₂)^((n+1)+2)≠0 from pow_ne_zero _ (by norm_num : (2:K₂)≠0))
    (((hw θ hθ hπ).1 η).trans ((hw' θ hθ hπ).1 η).symm)

end DotsCT.Ink
#print axioms DotsCT.Ink.finite_sheet
#print axioms DotsCT.Ink.SheetAt.edge_value
#print axioms DotsCT.Ink.SheetAt.unique_rows
end