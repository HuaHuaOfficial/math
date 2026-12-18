import DotsCTFrobChord
import AstraTameLocalRing

/-!
# Extracting the actual arithmetic Frobenius by odd Fourier inversion

On any finite orbit of an odd root of unity, an equivariant integral
row has integral rational moments.  Their reduction modulo the ideal
(2), not just modulo the maximal ideal, is fixed by squaring.  Inverse
Fourier on the full odd cyclic group therefore both forces the squared
root to lie in the orbit and determines the precision of its action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCT.LocalTwo.Unram
open DotsCurve DotsCurve.Center.Receiver
open DotsCurve.Center.Receiver.CM.Tate (incl incl_norm add_norm_le)
open DotsCurve.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist AstraSelmer Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
abbrev evaluate2 : A →+* C := algebraMap A C

theorem evaluate2_norm (x:A) : ‖evaluate2 x‖=‖x‖ := PadicComplex.norm_extends 2 x
theorem gal_norm (σ:G) (x:A) : ‖evaluate2 (σ x)‖=‖evaluate2 x‖ := by
  rw [evaluate2_norm,evaluate2_norm]
  exact (spectralNorm_eq_of_equiv σ x).symm

def Pair (u v:C) : Prop := ∃ a:B, Sat u a ∧ Sat v (a^2)
namespace Pair
variable {u v x y:C}

theorem close (h:Pair u v) : ‖v-u^2‖≤1/2 := by
  obtain ⟨a,ha,hb⟩:=h
  exact hb.close (ha.pow 2) rfl

theorem add (h:Pair u v) (h':Pair x y) : Pair (u+x) (v+y) := by
  obtain ⟨a,ha,hb⟩:=h
  obtain ⟨b,hc,hd⟩:=h'
  exact ⟨a+b,ha.add hc,by rw [add_sq,two,zero_mul,zero_mul,add_zero];exact hb.add hd⟩

theorem mul (h:Pair u v) (h':Pair x y) : Pair (u*x) (v*y) := by
  obtain ⟨a,ha,hb⟩:=h
  obtain ⟨b,hc,hd⟩:=h'
  exact ⟨a*b,ha.mul hc,by rw [mul_pow];exact hb.mul hd⟩

theorem sum {ι:Type*} (s:Finset ι) {f g:ι→C}
    (h:∀i∈s,Pair (f i) (g i)) : Pair (∑i∈s,f i) (∑i∈s,g i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨0,Sat.zero,by rw [zero_pow (by decide : 2≠0)];exact Sat.zero⟩
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj=>h j (mem_insert_of_mem hj))

theorem sq (hu:‖u‖≤1) : Pair u (u^2) := by
  obtain ⟨a,ha⟩:=Sat.exists_of hu
  exact ⟨a,ha,ha.pow 2⟩

theorem ground (x : A) (h:∀σ:G,σ x=x) (hx:‖evaluate2 x‖≤1) :
    Pair (evaluate2 x) (evaluate2 x) := by
  obtain ⟨c,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ_[2]) x).mpr h
  let z:ℤ_[2] := ⟨c,by rw [evaluate2_norm] at hx; exact (PadicAlgCl.norm_extends 2 c).symm.trans_le hx⟩
  change Pair (incl z) (incl z)
  obtain ⟨a,ha⟩:=Sat.exists_of (show ‖incl z‖≤1 from hx)
  refine ⟨a,ha,(ha.pow 2).move ?_⟩
  rw [←map_pow,←map_sub]
  apply CM.QSeries.even_norm
  rw [map_sub,map_pow]
  exact (show ∀a:ZMod 2,a-a^2=0 by decide) _

theorem odd_cast {n:ℕ} (hn:Odd n) : Sat (n:C) 1 := by
  have h:(n:B)=1 := by
    obtain ⟨k,rfl⟩:=hn
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,Nat.cast_one,zero_add]
  exact h ▸ Sat.nat n

theorem cancel {n:ℕ} (hn:Odd n) (hx:‖u‖≤1) (hy:‖v‖≤1)
    (h:Pair ((n:C)*u) ((n:C)*v)) : Pair u v := by
  obtain ⟨a,ha,hb⟩:=h
  obtain ⟨b,hb'⟩:=Sat.exists_of hx
  obtain ⟨c,hc⟩:=Sat.exists_of hy
  have hu := ha.unique ((odd_cast hn).mul hb')
  have hv := hb.unique ((odd_cast hn).mul hc)
  rw [one_mul] at hu hv
  exact ⟨a,hu.symm ▸ hb',hv.symm ▸ hc⟩

end Pair
variable {ζ x:A} {n:ℕ}

theorem root_one (hn:Odd n) (hz:ζ^n=1) : ‖evaluate2 ζ‖=1 := by
  have h:‖evaluate2 ζ‖^n=1 := by rw [←norm_pow,←map_pow,hz,map_one,norm_one]
  have hn' : n≠0 := by obtain ⟨i,hi⟩:=hn;omega
  rcases lt_trichotomy ‖evaluate2 ζ‖ 1 with hl|he|hg
  · exact ((pow_lt_one₀ (norm_nonneg _) hl hn').ne h).elim
  · exact he
  · exact ((one_lt_pow₀ hg hn').ne' h).elim

structure OrbitRow (ζ x:A) (n:ℕ) where
  s : Finset A
  b : A→A
  mem : ∀z:A, z∈s ↔ ∃g:G,g ζ=z
  root : ∀z∈s,z^n=1
  shift : ∀g:G,b (g ζ)=g x
  away : ∀z∉s,b z=0

theorem row (hn:Odd n) (hz:IsPrimitiveRoot ζ n)
    (hx:∀g:G,g ζ=ζ → g x=x) : Nonempty (OrbitRow ζ x n) := by
  have h0 : n≠0 := by obtain ⟨i,hi⟩:=hn;omega
  have : NeZero n:=⟨h0⟩
  let S := Set.range (fun g:G=>g ζ)
  have he (z:A) (h:z∈S) : z^n=1 := by
    obtain ⟨g,rfl⟩:=h
    rw [←map_pow,hz.pow_eq_one,map_one]
  have hf : S.Finite := by
    apply (Set.finite_range (fun i:Fin n=>ζ^i.val)).subset
    intro z h
    obtain ⟨j,hj,hj'⟩:=hz.eq_pow_of_pow_eq_one (he z h)
    exact ⟨⟨j,hj⟩,hj'⟩
  let b : A→A := fun z=>if h:z∈S then (Classical.choose h) x else 0
  refine ⟨⟨hf.toFinset,b,fun z=>hf.mem_toFinset,fun z h=>he z (hf.mem_toFinset.mp h),?_,?_⟩⟩
  · intro g
    have hg:g ζ∈S:=⟨g,rfl⟩
    rw [show b (g ζ) = (Classical.choose hg) x from dite_eq_left hg]
    have hh := hx (g⁻¹ * Classical.choose hg) (by
      rw [AlgEquiv.mul_apply,show (Classical.choose hg) ζ=g ζ from Classical.choose_spec hg]
      exact g.symm_apply_apply _)
    exact (g.symm.injective (hh.trans (g.symm_apply_apply _).symm))
  · intro z h
    exact dite_eq_right (mt hf.mem_toFinset.mpr h)

namespace OrbitRow
variable (R:OrbitRow ζ x n)

def moment (j:ℕ) := ∑z∈R.s,R.b z * z^j

theorem fixed (j:ℕ) (σ:G) : σ (R.moment j)=R.moment j := by
  have hi : R.s.image σ = R.s := by
    ext z
    rw [mem_image,R.mem]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨g,rfl⟩:=(R.mem w).mp hw
      exact ⟨σ*g,rfl⟩
    rintro ⟨g,rfl⟩
    exact ⟨(σ⁻¹*g) ζ,(R.mem _).mpr ⟨_,rfl⟩,σ.apply_symm_apply (g ζ)⟩
  unfold moment
  rw [map_sum]
  conv_rhs => rw [←hi,Finset.sum_image σ.injective.injOn]
  refine sum_congr rfl ?_
  intro z hz
  obtain ⟨g,rfl⟩:=(R.mem z).mp hz
  rw [map_mul,map_pow,R.shift,show σ (g ζ)=(σ*g) ζ from rfl,R.shift,AlgEquiv.mul_apply σ g x]

theorem bound (hx:‖evaluate2 x‖≤1) (z:A) : ‖evaluate2 (R.b z)‖≤1 := by
  by_cases h:z∈R.s
  · obtain ⟨g,rfl⟩:=(R.mem z).mp h
    rw [R.shift,gal_norm]
    exact hx
  rw [R.away _ h,map_zero,norm_zero];norm_num

theorem rational (hn:Odd n) (hx:‖evaluate2 x‖≤1) (j:ℕ) :
    Pair (evaluate2 (R.moment j)) (evaluate2 (R.moment j)) := by
  apply Pair.ground _ (R.fixed j)
  unfold moment
  rw [map_sum]
  suffices ∀s:Finset A, s⊆R.s → ‖∑z∈s,evaluate2 (R.b z*z^j)‖≤1 from this R.s (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert z s h ih =>
    intro hs
    rw [sum_insert h]
    apply add_norm_le _ (ih fun t ht=>hs (mem_insert_of_mem ht))
    rw [map_mul,map_pow,norm_mul,norm_pow,root_one hn (R.root z (hs (mem_insert_self ..))),
      one_pow,mul_one]
    exact R.bound hx _

theorem inverse (hn:Odd n) (t:A) (ht:t^n=1) :
    ∑j∈range n,R.moment j * t⁻¹^j = n * R.b t := by
  have ht0 : t≠0 := by
    intro h
    have hn':n≠0:=by obtain ⟨i,hi⟩:=hn;omega
    rw [h,zero_pow hn'] at ht
    exact zero_ne_one ht
  unfold moment
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have miss (z:A) (hz:z∈R.s) (ha:z≠t) :
      ∑j∈range n,R.b z*z^j*t⁻¹^j=0 := by
    have h : z*t⁻¹≠1 := by
      rw [←div_eq_mul_inv]
      exact mt (div_eq_one_iff_eq ht0).mp ha
    simp only [mul_assoc,←mul_pow,←Finset.mul_sum]
    rw [geom_sum_eq h,mul_pow,R.root z hz,inv_pow,ht,inv_one,mul_one,sub_self,
      zero_div,mul_zero]
  by_cases h:t∈R.s
  · rw [sum_eq_single_of_mem t h (fun z hz ha=>miss z hz ha)]
    simp only [mul_assoc,←mul_pow,mul_inv_cancel₀ ht0,one_pow,mul_one,sum_const,
      card_range,nsmul_eq_mul]
  rw [sum_eq_zero fun z hz=>miss z hz (fun he=>h (he ▸ hz)),R.away _ h,mul_zero]

theorem square_pair (hn:Odd n) (hz:ζ^n=1) (hx:‖evaluate2 x‖≤1) :
    Pair (evaluate2 x) (evaluate2 (R.b (ζ^2))) := by
  have h₀:R.b ζ=x := R.shift 1
  apply Pair.cancel hn hx (R.bound hx _)
  have hz':(ζ^2)^n=1 := by rw [←pow_mul,mul_comm,pow_mul,hz,one_pow]
  have he := R.inverse hn ζ hz
  rw [h₀] at he
  rw [←map_natCast evaluate2,←map_mul,←map_mul,←he,←R.inverse hn (ζ^2) hz',map_sum,map_sum]
  refine Pair.sum _ ?_
  intro j _
  rw [map_mul,map_mul]
  apply (R.rational hn hx j).mul
  rw [map_pow,map_inv₀,map_pow,map_inv₀,map_pow,←inv_pow,←pow_mul,mul_comm,pow_mul]
  exact Pair.sq (by rw [norm_pow,norm_inv,root_one hn hz,inv_one,one_pow])

end OrbitRow

theorem finite_frob (hn:Odd n) : ∃σ:G,∀ζ:A,ζ^n=1→σ ζ=ζ^2 := by
  have h0:n≠0 := by obtain ⟨i,hi⟩:=hn;omega
  have : NeZero n:=⟨h0⟩
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A n
  obtain ⟨R⟩:=row (x:=1) hn hζ (fun g _=>map_one g)
  have he:ζ^2∈R.s := by
    by_contra h
    have H:=(R.square_pair hn hζ.pow_eq_one (by simp)).close
    rw [R.away _ h,map_zero,map_one,one_pow,zero_sub,norm_neg,norm_one] at H
    norm_num at H
  obtain ⟨g,hg⟩:=(R.mem _).mp he
  refine ⟨g,?_⟩
  intro t ht
  obtain ⟨k,_,rfl⟩:=hζ.eq_pow_of_pow_eq_one ht
  rw [map_pow,hg,←pow_mul,mul_comm,pow_mul]

end DotsCT.LocalTwo.Unram
#print axioms DotsCT.LocalTwo.Unram.Pair.ground
#print axioms DotsCT.LocalTwo.Unram.row
#print axioms DotsCT.LocalTwo.Unram.OrbitRow.inverse
#print axioms DotsCT.LocalTwo.Unram.OrbitRow.square_pair
#print axioms DotsCT.LocalTwo.Unram.finite_frob
end