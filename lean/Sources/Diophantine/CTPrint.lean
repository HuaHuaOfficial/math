import DotsCTCredit
import DotsCTMeter

/-!
# From a genuine two-coordinate finite row to a simultaneous arithmetic sheet

T is the first (dyadic) coordinate, U the second (tame) coordinate.
The hypotheses below expect an actual integral table, not just
unrelated values assigned to primitive characters.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsCT.Ink
open PowerSeries Finset DotsCurve.Horizontal
open scoped Classical
abbrev I (n:ℕ) := ZMod (2^n)
variable {O R:Type} [CommRing O] [CommRing R] {n b h N:ℕ}

def stamp (f:I h→O) : PowerSeries O :=
  ∑i:I h,C (f i)*(1+X)^i.val

def press (f:I N×I h→O) : Sheet O :=
  stamp fun i:I N=>stamp fun j:I h=>f (i,j)

def wrap (n:ℕ) : PowerSeries O := (1+X)^(2^n:ℕ)-1

def well (O:Type) [CommRing O] (n:ℕ) :=
  Ideal.span ({wrap n}:Set (PowerSeries O))

def reduce (O:Type) [CommRing O] (n:ℕ) := Ideal.Quotient.mk (well O n)

theorem reduce_iff (n:ℕ) (x y:PowerSeries O) :
    reduce O n x=reduce O n y ↔ wrap n ∣ x-y := by
  rw [←sub_eq_zero,←map_sub,reduce,Ideal.Quotient.eq_zero_iff_mem,well,
    Ideal.mem_span_singleton]

theorem repeat_power (n:ℕ) :
    (reduce O n (1+X))^(2^n:ℕ)=1 := by
  rw [←map_pow,←map_one (reduce O n),reduce_iff]
  exact dvd_refl _

theorem representative {x:R} (hx:x^(2^n:ℕ)=1) (i:ℕ) :
    x^(i:I n).val=x^i := by
  rw [ZMod.val_natCast]
  conv_rhs=>rw [←Nat.mod_add_div i (2^n),pow_add,pow_mul,hx,one_pow,mul_one]

theorem power_add {x:R} (hx:x^(2^h:ℕ)=1) (i j:I h) :
    x^(i+j).val=x^i.val*x^j.val := by
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val,pow_add] using
    representative hx (i.val+j.val)

theorem stamp_aug (f:I h→O) : constantCoeff (stamp f)=∑i,f i := by
  simp only [stamp,map_sum,map_mul,map_add,map_pow,constantCoeff_C,constantCoeff_X,
    map_one,add_zero,one_pow,mul_one]

theorem press_zero (f:I N×I h→O) :
    constantCoeff (press f)=stamp (fun j:I h=>∑i:I N,f (i,j)) := by
  rw [press,stamp_aug]
  simp only [stamp,map_sum,sum_mul]
  rw [sum_comm]

theorem press_edge [IsLocalRing O] (f:I N×I h→O) :
    edge (press f)=stamp (fun i:I N=>∑j:I h,f (i,j)) := by
  simp only [edge,press,stamp,map_sum,map_mul,map_pow,map_add,map_one,
    PowerSeries.map_X,PowerSeries.map_C,constantCoeff_C,constantCoeff_X,
    map_zero,add_zero,one_pow,mul_one]

def fold (p:I N→+*I b) (f:I N→O) (j:I b) := ∑i:I N,if p i=j then f i else 0

theorem stamped (p:I N→+*I b) (f:I N→O) :
    wrap b ∣ stamp f-stamp (fold p f) := by
  rw [←reduce_iff]
  simp only [stamp,fold,map_sum,apply_ite C,map_zero,sum_mul,map_mul,map_pow]
  conv_rhs=>rw [sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw [sum_eq_single (p i)]
  · rw [ite_eq_left rfl]
    have he:p i=(i.val:I b):=by rw [←map_natCast p,ZMod.natCast_zmod_val]
    rw [he,representative (repeat_power b)]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

def pair (f g:I h→O) (j:I h) := ∑i:I h, f i*g (j-i)

theorem stamp_mul (f g:I h→O) :
    wrap h ∣ stamp (pair f g)-stamp f*stamp g := by
  rw [←reduce_iff]
  simp only [pair,stamp,map_sum,map_mul,map_pow,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _=>?_
  rw [mul_sum]
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.addRight i)]
  refine sum_congr rfl fun j _=>?_
  rw [Equiv.coe_addRight,add_sub_cancel_right,power_add (repeat_power h)]
  ring

theorem swap_c (a:O) : swapVars O (C (C a))=C (C a) := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  change coeff j (coeff i (DotsCurve.Horizontal.flip (C (C a))))=_
  rw [coeff_flip]
  by_cases hi:i=0 <;> by_cases hj:j=0 <;> simp [coeff_C,hi,hj]

theorem swap_u : swapVars O (C X)=X := by
  rw [←swap_X]
  exact DotsCurve.Horizontal.flip_flip (X:Sheet O)

theorem swapped (f:I N×I h→O) :
    swapVars O (press f)=press (fun ij:I h×I N=>f (ij.2,ij.1)) := by
  simp only [press,stamp,map_sum,map_mul,map_pow,map_add,map_one,swap_c,
    swap_X,swap_u,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _=>sum_congr rfl fun i _=>?_
  ring

theorem tame_stamp (e:PowerSeries O→+*R) (f:I N×I h→O) :
    tame e (press f)=stamp (fun j:I h=>e (stamp (fun i:I N=>f (i,j)))) := by
  change PowerSeries.map e (swapVars O (press f))=_
  rw [swapped]
  unfold press
  simp only [stamp,map_sum,map_mul,map_pow,map_add,map_one,PowerSeries.map_C,PowerSeries.map_X]

end DotsCT.Ink
#print axioms DotsCT.Ink.stamped
#print axioms DotsCT.Ink.stamp_mul
#print axioms DotsCT.Ink.press_zero
#print axioms DotsCT.Ink.press_edge
#print axioms DotsCT.Ink.swapped
#print axioms DotsCT.Ink.tame_stamp
end

/-!
# Reading the primitive T row by every U character, with the very same π

The row in the root ring is retained.  Fourier equality is output for
all U characters, without a separate root lift for each T,U coefficient.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsCT.Ink
open PowerSeries Finset DotsCurve.Horizontal
open DotsCurve.Center.Receiver.CM
open AxisPair.Ray IsLocalRing
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
variable {n N h:ℕ} {θ:AddChar (I (n+1)) K₂} {π:RootRing O n→+*K₂}

def harvest (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (f:I N×I h→O) (j:I h) :=
  specialize h₂ n (stamp (fun i:I N=>f (i,j)))

def spectrum (p:I N→+*I (n+1)) (θ:AddChar (I (n+1)) K₂)
    (η:AddChar (I h) K₂) (f:I N×I h→O) : K₂ :=
  ∑t:I N×I h,θ (p t.1)*η t.2*Tate.incl (f t)

theorem read_stamp (h₂:(2:O)∈maximalIdeal O) (p:I N→+*I (n+1))
    (hπ:Positioned π θ) (f:I N→O) :
    π (specialize h₂ n (stamp f))=∑i:I N,θ (p i)*Tate.incl (f i) := by
  rw [stamp,map_sum,map_sum]
  refine sum_congr rfl fun i _=>?_
  have hx:=specialize_polynomial h₂ n (Polynomial.C (f i))
  rw [Polynomial.coe_C] at hx
  have he:p i=(i.val:I (n+1)):=by
    rw [←map_natCast p,ZMod.natCast_zmod_val]
  rw [map_mul,map_mul,map_pow,specialize_generator,map_pow,hπ.2.2,hx,
    ←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one,he,mul_comm]
  exact congrArg (fun x=>θ (i.val:I (n+1))*x) (hπ.2.1 _)

theorem read_harvest (h₂:(2:O)∈maximalIdeal O) (p:I N→+*I (n+1))
    (hπ:Positioned π θ) (η:AddChar (I h) K₂) (f:I N×I h→O) :
    (∑j:I h,η j*π (harvest h₂ n f j))=spectrum p θ η f := by
  simp only [harvest,read_stamp h₂ p hπ,mul_sum]
  rw [spectrum,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
  ring

theorem read_edge (h₂:(2:O)∈maximalIdeal O) (p:I N→+*I (n+1))
    (hπ:Positioned π θ) (f:I N×I h→O) :
    π (specialize h₂ n (edge (press f)))=spectrum p θ 0 f := by
  rw [press_edge,read_stamp h₂ p hπ,spectrum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _=>?_
  simp only [map_sum,mul_sum,AddChar.zero_apply,mul_one]

theorem read_center (η:AddChar (I h) K₂) (f:I N×I h→O) :
    (∑j:I h,η j*Tate.incl (∑i:I N,f (i,j)))=
      ∑t:I N×I h,η t.2*Tate.incl (f t) := by
  simp only [map_sum,mul_sum,Fintype.sum_prod_type]
  rw [sum_comm]

theorem simultaneous (h₂:(2:O)∈maximalIdeal O) (p:I N→+*I (n+1))
    (hπ:Positioned π θ) (f:I N×I h→O) :
    tame (specialize h₂ n) (press f)=stamp (harvest h₂ n f) ∧
    (∀η:AddChar (I h) K₂, (∑j:I h,η j*π (harvest h₂ n f j))=spectrum p θ η f) ∧
    π (specialize h₂ n (edge (press f)))=spectrum p θ 0 f ∧
    constantCoeff (press f)=stamp (fun j:I h=>∑i:I N,f (i,j)) ∧
    (∀η:AddChar (I h) K₂, (∑j:I h,η j*Tate.incl (∑i:I N,f (i,j)))=
      ∑t:I N×I h,η t.2*Tate.incl (f t)) := by
  exact ⟨tame_stamp _ _,fun η=>read_harvest h₂ p hπ η f,read_edge h₂ p hπ f,
    press_zero f,fun η=>read_center η f⟩

end DotsCT.Ink
#print axioms DotsCT.Ink.read_stamp
#print axioms DotsCT.Ink.read_harvest
#print axioms DotsCT.Ink.read_edge
#print axioms DotsCT.Ink.read_center
#print axioms DotsCT.Ink.simultaneous
end