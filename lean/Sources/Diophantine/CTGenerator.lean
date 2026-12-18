import DotsCTFrobField

/-!
# Trace-one normal generators for the actual unramified dyadic tower

For h>0, Fourier projection on μ_(2^h−1) extracts the coefficient of
the first Frobenius power. Hence at least one odd root has unit trace.
At each binary step we divide only by a unit and arrange the true
relative trace, not merely its reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le)
open IsUltrametricDist AstraSelmer Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "G" => Γ ℚ_[2]
local notation "A" => PadicAlgCl 2
variable {g:G} {x:L} {h:ℕ}

def atStep (g:G) (j:ℕ) : L→+*L := run (g^j)

def total (g:G) (h:ℕ) (x:L) : L := ∑i∈range h,atStep g i x

theorem zero_step (g:G) (x:L) : atStep g 0 x=x:=by
  rw [atStep,pow_zero];rfl

theorem through (g:G) (a b:ℕ) (x:L) : atStep g a (atStep g b x)=atStep g (a+b) x := by
  unfold atStep
  rw [pow_add]
  rfl

theorem preserve (g:G) (a:ℕ) (x:L) : ‖toC (atStep g a x)‖=‖toC x‖ :=
  gal_norm _ _

theorem total_double (g:G) (h:ℕ) (x:L) :
    total g (h+h) x=total g h (x+atStep g h x) := by
  unfold total
  simp only [sum_range_add,map_add,sum_add_distrib,through]
  congr 1
  refine sum_congr rfl fun i hi=>?_
  rw [add_comm i h]

theorem norm_fin {ι:Type*} (s:Finset ι) (f:ι→L) {r:ℝ} (hr:0≤r)
    (h:∀i∈s,‖toC (f i)‖≤r) : ‖toC (∑i∈s,f i)‖≤r := by
  rw [map_sum]
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact add_norm_le (h a (mem_insert_self ..)) (ih fun i hi=>h i (mem_insert_of_mem hi))

theorem total_le (g:G) (h:ℕ) (x:L) : ‖toC (total g h x)‖≤‖toC x‖ :=
  norm_fin (range h) (fun j=>atStep g j x) (norm_nonneg _) (fun j _=>(preserve g j x).le)

theorem power_root (hg:cyclo 2 g) {m:ℕ} (hm:Odd m) (hx:x^m=1) (j:ℕ) :
    atStep g j x=x^(2^j:ℕ) := by
  have h:x.val^m=1:=congrArg (fun u:L=>u.val) hx
  have he: atStep g 1 x=x^2:=by
    rw [atStep,pow_one]
    exact Subtype.ext (hg m hm _ h)
  induction j with
  | zero => rw [zero_step,pow_zero,pow_one]
  | succ j ih => rw [←through g j 1,he,map_pow,ih,←pow_mul,pow_succ (2:ℕ) j]

theorem origin (h:ℕ) (hh:0<h) (m:ℕ) (hm:m+1=2^h) (hm':Odd m)
    (hg:cyclo 2 g) {ζ:L} (hp:IsPrimitiveRoot ζ m) :
    ∑i∈range m,total g h (ζ^i)*ζ⁻¹^i = m := by
  have hm0:m≠0:= by obtain ⟨t,ht⟩:=hm';omega
  have hz : ζ≠0:=hp.ne_zero hm0
  have hmζ (i:ℕ) : (ζ^i)^m=1:=by rw [←pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
  have combine (i j:ℕ) :
      atStep g j (ζ^i)*ζ⁻¹^i=(ζ^(2^j:ℕ)*ζ⁻¹)^i := by
    rw [power_root hg hm' (hmζ i),mul_pow,←pow_mul,←pow_mul,mul_comm i]
  unfold total
  simp only [sum_mul,combine]
  rw [sum_comm]
  have vanish (j:ℕ) (hj:j∈range h) (hj0:j≠0) :
      ∑i∈range m,(ζ^(2^j:ℕ)*ζ⁻¹)^i=0:=by
    have hj₁:1<2^j:=one_lt_pow₀ (by norm_num) hj0
    have hj₂:(2:ℕ)^j<2^h:=pow_lt_pow_right₀ (by norm_num) (mem_range.mp hj)
    have hne:ζ^(2^j:ℕ)*ζ⁻¹ ≠1:=by
      have eq : ζ^(2^j:ℕ)*ζ⁻¹=ζ^(2^j-1:ℕ) := by
        conv_lhs => rw [show (2:ℕ)^j=(2^j-1)+1 by omega,pow_succ,mul_assoc,mul_inv_cancel₀ hz,mul_one]
      rw [eq]
      exact hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    rw [geom_sum_eq hne,mul_pow,hmζ,inv_pow,hp.pow_eq_one,inv_one,mul_one,sub_self,zero_div]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hh) vanish]
  simp [mul_inv_cancel₀ hz]

theorem seed (hg:cyclo 2 g) (h:ℕ) (hh:0<h) :
    ∃x:L,atStep g h x=x ∧ ‖toC x‖=1 ∧ ‖toC (total g h x)‖=1 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hh.ne'
  let m:ℕ:=2^(k+1)-1
  have hk:0<(2:ℕ)^k:=by positivity
  have hm:m+1=2^(k+1):=by unfold m;rw [pow_succ];omega
  have hmo:Odd m:=⟨2^k-1,by rw [pow_succ] at hm;omega⟩
  have : NeZero m:=⟨by obtain ⟨_,h⟩:=hmo;omega⟩
  obtain ⟨a,ha⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot A m
  let ζ:L:=⟨a,in_L.mpr (fun σ hσ=>hσ m hmo a ha.pow_eq_one)⟩
  have hp:IsPrimitiveRoot ζ m:=by
    refine ⟨Subtype.ext ha.pow_eq_one,fun i hi=>ha.dvd_of_pow_eq_one _ ?_⟩
    exact congrArg (fun u:L=>u.val) hi
  have hz:‖toC ζ‖=1:=root_one hmo ha.pow_eq_one
  by_contra h
  have small (i:ℕ) : ‖toC (total g (k+1) (ζ^i))‖≤1/2 := by
    have h₁:‖toC (ζ^i)‖=1:=by rw [map_pow,norm_pow,hz,one_pow]
    have h₂:atStep g (k+1) (ζ^i)=ζ^i := by
      rw [map_pow,power_root hg hmo hp.pow_eq_one,←hm,pow_succ,hp.pow_eq_one,one_mul]
    apply (real_lift hg).small
    exact lt_of_le_of_ne ((total_le _ _ _).trans h₁.le) (fun ht=>h ⟨_,h₂,h₁,ht⟩)
  have he:‖toC (∑i∈range m,total g (k+1) (ζ^i)*ζ⁻¹^i)‖≤1/2:=by
    apply norm_fin _ _ (by norm_num)
    intro i hi
    rw [map_mul,map_pow,map_inv₀,norm_mul,norm_pow,norm_inv,hz,inv_one,one_pow,mul_one]
    exact small i
  rw [origin (k+1) hh m hm hmo hg hp,map_natCast] at he
  have ho:‖(m:C)‖=1:=(Pair.odd_cast hmo).unit Sat.one (one_mul _)
  rw [ho] at he
  norm_num at he

structure Normal (g:G) (h:ℕ) (x:L) : Prop where
  fixed : atStep g h x=x
  unit : ‖toC x‖=1
  trace : total g h x=1

theorem one (g:G) : Normal g 1 1 := by
  constructor
  · rw [map_one]
  · rw [map_one,norm_one]
  · simp [total]

theorem extend (hg:cyclo 2 g) (hh:0<h) (hx:Normal g h x) :
    ∃y:L,Normal g (h+h) y ∧ y+atStep g h y=x := by
  obtain ⟨z,hz,hn,ht⟩:=seed hg (h+h) (by omega)
  let w:=z+atStep g h z
  have hw:atStep g h w=w:=by unfold w;rw [map_add,through,hz,add_comm]
  have hu:‖toC w‖=1:=by
    rw [total_double] at ht
    refine le_antisymm ?_ (ht.symm.le.trans (total_le _ _ _))
    rw [show w=z+atStep g h z by rfl,map_add]
    exact add_norm_le hn.le (by rw [preserve,hn])
  have hw0:w≠0:=by intro he;rw [he,map_zero,norm_zero] at hu;norm_num at hu
  let y:=x*z/w
  have hy:y+atStep g h y=x:=by
    unfold y
    rw [map_div₀,map_mul,hx.fixed,hw,←add_div,←mul_add]
    exact mul_div_cancel_right₀ _ hw0
  refine ⟨y,⟨?_,?_,?_⟩,hy⟩
  · unfold y
    rw [map_div₀,map_mul,hz,←through,hx.fixed,hx.fixed,←through,hw,hw]
  · unfold y
    rw [map_div₀,map_mul,norm_div,norm_mul,hx.unit,hn,hu,one_mul,div_one]
  rw [total_double,hy,hx.trace]

theorem tower (hg:cyclo 2 g) : ∃v:ℕ→L,
    v 0=1 ∧ ∀n,Normal g (2^n) (v n) ∧
      v (n+1)+atStep g (2^n) (v (n+1))=v n := by
  let E (n:ℕ):={x:L//Normal g (2^n) x}
  have next (n:ℕ) (x:E n) : ∃y:E (n+1),y.val+atStep g (2^n) y.val=x.val:=by
    obtain ⟨y,hy,he⟩:=extend hg (by positivity) x.property
    rw [←mul_two,←pow_succ] at hy
    exact ⟨⟨y,hy⟩,he⟩
  choose f hf using next
  let v : ∀n,E n := Nat.rec ⟨1,by rw [pow_zero];exact one g⟩ f
  exact ⟨fun n=>(v n).val,rfl,fun n=>⟨(v n).property,hf n (v n)⟩⟩

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.origin
#print axioms DotsCT.LocalTwo.Unram.Generator.seed
#print axioms DotsCT.LocalTwo.Unram.Generator.extend
#print axioms DotsCT.LocalTwo.Unram.Generator.tower
end