import ReciprocalSums.Descent.QuadraticForms.Units
import ReciprocalSums.Descent.QuadraticForms.Cover
import ReciprocalSums.Descent.QuadraticForms.Padic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import ReciprocalSums.Descent.QuadraticForms.Mass
import ReciprocalSums.Descent.QuadraticForms.Index

/-! Local norm forms on squareclasses and their finite orthogonal sum.
The radicand subgroup is the product of the one-dimensional (or zero)
lines spanned by a specified tuple. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Mass
open ReciprocalSums.Arithmetic.Scalar Finset
open scoped Classical

variable {K:Type} [Field K]
def rep (t:Classes K) : Kˣ:=(QuotientGroup.mk'_surjective (Squares K) t).choose

theorem rep_eq (t:Classes K) : classMap K (rep t)=t:=
  (QuotientGroup.mk'_surjective (Squares K) t).choose_spec

def pairing (u v:Classes K) : ZMod 2:=symbol (rep u:K) (rep v:K)

variable [CharZero K]

theorem replace_right (h:IndexTwo K) (u v w:Kˣ) (he:classMap K v=classMap K w) :
    symbol (u:K) (v:K)=symbol (u:K) (w:K):=by
  have hz:=zero_iff.mpr (sq_right (u:K) ((cls_eq v w).mp he))
  rw [(norm_rules h).expand _ _ _ u.ne_zero v.ne_zero w.ne_zero] at hz
  exact add_right_cancel (hz.trans ((show ∀x:ZMod 2,x+x=0 by decide) _).symm)

theorem pair_mk (h:IndexTwo K) (u v:Kˣ) :
    pairing (classMap K u) (classMap K v)=symbol (u:K) (v:K):=by
  rw [pairing,replace_right h _ _ _ (rep_eq (classMap K v)),
    (norm_rules h).flip _ _ (rep _).ne_zero v.ne_zero,
    replace_right h _ _ _ (rep_eq (classMap K u)),(norm_rules h).flip _ _ v.ne_zero u.ne_zero]

def perfect (h:IndexTwo K) : Form (Classes K) where
  e:=pairing
  flip u v:=(norm_rules h).flip _ _ (rep u).ne_zero (rep v).ne_zero
  add u v w:=by
    obtain ⟨u,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) u
    obtain ⟨v,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) v
    obtain ⟨w,rfl⟩:=QuotientGroup.mk'_surjective (Squares K) w
    change pairing (classMap K u) (classMap K v*classMap K w)=_
    rw [←map_mul,pair_mk h,pair_mk h,pair_mk h,Units.val_mul]
    exact (norm_rules h).expand _ _ _ u.ne_zero v.ne_zero w.ne_zero
  radical u hu:=by
    rw [←rep_eq u,cls_one]
    by_contra hh
    obtain ⟨b,hb,hn⟩:=(h (rep u) (rep u).ne_zero hh).1
    let v:=Units.mk0 b hb
    have he:pairing (classMap K (rep u)) (classMap K v)=0:=by rw [rep_eq];exact hu _
    rw [pair_mk h] at he
    exact hn (zero_iff.mp he)

namespace Form

variable {ι:Type} [Fintype ι] {P:ι→Type} [∀i,CommGroup (P i)]

def direct (H:∀i,Form (P i)) : Form (∀i,P i) where
  e x y:=∑i,(H i).e (x i) (y i)
  flip x y:=Finset.sum_congr rfl fun i _=>(H i).flip (x i) (y i)
  add x y z:=by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>(H i).add _ _ _
  radical x hx:=by
    funext i
    apply (H i).radical
    intro y
    let f:=Function.update (1:∀i,P i) i y
    have hf:f i=y:=Function.update_self _ _ _
    have he:=hx f
    rw [Finset.sum_eq_single_of_mem i (mem_univ _) (fun j _ hj=>by
      rw [show f j=1 from Function.update_of_ne hj _ _,(H j).right_one]),hf] at he
    exact he

variable {C:Type} [CommGroup C]

def line (x:C) (hx:x*x=1) : Subgroup C where
  carrier:={y|y=1 ∨ y=x}
  one_mem':=Or.inl rfl
  mul_mem':=by
    intro u v hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [hx]
  inv_mem':=by
    intro u hu
    rcases hu with rfl|rfl
    · exact Or.inl inv_one
    exact Or.inr (inv_eq_of_mul_eq_one_right hx)

theorem line_size (x:C) (hx:x*x=1) :
    Nat.card (line x hx)=if x=1 then 1 else 2:=by
  split_ifs with h
  · subst x
    rw [Subgroup.card_eq_one]
    exact bot_unique fun y hy=>hy.elim id id
  apply (Nat.card_eq_two_iff' (1:line x hx)).mpr
  exact ⟨⟨x,Or.inr rfl⟩,fun he=>h (congrArg Subtype.val he),fun y hy=>
    Subtype.ext ((show y.val=1 ∨ y.val=x from y.property).resolve_left
      (fun e=>hy (Subtype.ext e)))⟩

def rows (x:∀i,P i) (hx:∀i,x i*x i=1) : Subgroup (∀i,P i):=
  Subgroup.pi Set.univ fun i=>line (x i) (hx i)

theorem member {x:∀i,P i} (hx:∀i,x i*x i=1) {y:∀i,P i} :
    y∈rows x hx ↔ ∀i,y i=1 ∨ y i=x i :=
  ⟨fun h i=>h i (Set.mem_univ _),fun h i _=>h i⟩

theorem rows_size (x:∀i,P i) (hx:∀i,x i*x i=1) :
    Nat.card (rows x hx)=∏i,if x i=1 then 1 else 2:=by
  let e:rows x hx ≃ (∀i,line (x i) (hx i)) :=
    {toFun:=fun y i=>⟨y.val i,y.property i (Set.mem_univ _)⟩
     invFun:=fun t=>⟨fun i=>(t i).val,fun i _=>(t i).property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Nat.card_congr e,Nat.card_pi]
  simp only [line_size]

theorem perpendicular (H:∀i,Form (P i)) (x:∀i,P i) (hx:∀i,x i*x i=1)
    (z:∀i,P i) (hz:∀i,(H i).e (z i) (x i)=0) :
    z∈(direct H).ortho (rows x hx) :=by
  intro y hy
  refine Finset.sum_eq_zero fun i _=>?_
  rcases (member hx).mp hy i with he|he
  · rw [he,(H i).right_one]
  rw [he,hz]

end Form
end ReciprocalSums.EllipticCurves.Tower.Binary.Mass
end

/-! Local volume on all places above the same initial segment of rational
primes. Each split place contributes two local components upstairs; each
nonsplit place contributes instead one independent radicand line. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar NumberField Finset Module
open scoped Classical

variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L] {n:ℕ}

def localForm (v:Addr K n) : Mass.Form (Classes (hull (head v.2))) :=
  Mass.perfect (Branch.local_index v.1.val _)

def board (K:Type) [Field K] [NumberField K] (n:ℕ) : Mass.Form (Stack K n) :=
  Mass.Form.direct localForm

theorem local_sq (t:Classes K) : t*t=1:=by
  rw [←Mass.rep_eq t,←map_mul,cls_one]
  exact ⟨(Mass.rep t:K),rfl⟩

theorem two_at (t:Classes K) (v:Addr K n) :
    link K n t v*link K n t v=1:=by
  simpa only [map_mul,Pi.mul_apply,map_one,Pi.one_apply] using
    congrFun (congrArg (link K n) (local_sq t)) v

def weight (n:ℕ) (t:Classes K) : Subgroup (Stack K n):=
  Mass.Form.rows (link K n t) (two_at t)

theorem two_disc : Nat.card (Disc.modBy (2:ℤ_[2]))=2:=by
  let f:ℤ_[2]→+*ZMod (2^1):=PadicInt.toZModPow 1
  have e:=RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  have h:RingHom.ker f=Ideal.span {(2:ℤ_[2])}:=by
    dsimp only [f]
    rw [PadicInt.ker_toZModPow,pow_one,Nat.cast_ofNat]
  unfold Disc.modBy
  rw [←h,Nat.card_congr e.toEquiv,Nat.card_zmod,pow_one]

theorem scope (K:Type) [Field K] [NumberField K] (p:ℕ) [Fact p.Prime] :
    (∏v:Place ℚ_[p] K,Nat.card (Classes (hull (head v))))=
      4^Fintype.card (Place ℚ_[p] K)*(if p=2 then 2^finrank ℚ K else 1):=by
  by_cases h:p=2
  · subst p
    simp only [Branch.count 2,two_disc,prod_mul_distrib,prod_const,card_univ,
      prod_pow_eq_pow_sum,degree_sum,↓reduceIte]
  simp only [Branch.odd_count p _ h,prod_const,card_univ,if_neg h,mul_one]

theorem stack_size (K:Type) [Field K] [NumberField K] (hn:2<n) :
    Nat.card (Stack K n)=4^Fintype.card (Addr K n)*2^finrank ℚ K:=by
  unfold Stack Addr
  rw [Nat.card_pi,Fintype.prod_sigma,Fintype.card_sigma]
  simp only [scope,prod_mul_distrib,prod_pow_eq_pow_sum]
  have h:2∈primes n:=mem_filter.mpr ⟨mem_range.mpr hn,Nat.prime_two⟩
  rw [prod_eq_single_of_mem (⟨2,h⟩:Lower n) (mem_univ _) (fun q _ hq=>
    if_neg (show q.val≠2 from fun e=>hq (Subtype.ext e))),if_pos rfl]

theorem finite_stack (K:Type) [Field K] [NumberField K] (hn:2<n) :
    Finite (Stack K n):=
  Nat.finite_of_card_ne_zero (by rw [stack_size _ hn];positivity)

variable [Algebra K L] [Algebra.IsQuadraticExtension K L] {u:Kˣ} {r:L}

theorem count_over (hd:¬IsSquare (u:K)) (hr:r^2=algebraMap K L (u:K))
    (p:ℕ) [Fact p.Prime] :
    (2:ℕ)^Fintype.card (Place ℚ_[p] L) *
      (∏v:Place ℚ_[p] K,if IsSquare (ingress (head v) (u:K)) then 1 else 2)=
      4^Fintype.card (Place ℚ_[p] K):=by
  have hf:(∏v:Place ℚ_[p] K,(2:ℕ)^(fibre L v).card)=
      2^Fintype.card (Place ℚ_[p] L):=by
    simpa only [fibre,prod_const,card_univ] using
      (Finset.prod_fiberwise univ (below K) (fun _:Place ℚ_[p] L=>(2:ℕ)))
  rw [←hf,←prod_mul_distrib]
  refine (prod_congr rfl (g:=fun _=>(4:ℕ)) fun v _=>?_).trans (by rw [prod_const,card_univ])
  rw [over_place hd hr]
  split <;> decide

theorem weight_size (hd:¬IsSquare (u:K)) (hr:r^2=algebraMap K L (u:K)) (n:ℕ) :
    2^Fintype.card (Addr L n) * Nat.card (weight n (classMap K u))=
      4^Fintype.card (Addr K n):=by
  unfold weight Addr
  rw [Mass.Form.rows_size,Fintype.prod_sigma,Fintype.card_sigma,
    Fintype.card_sigma,←prod_pow_eq_pow_sum,←prod_pow_eq_pow_sum,←prod_mul_distrib]
  refine prod_congr rfl fun q _=>?_
  simp only [linked,cls_one]
  exact count_over hd hr q.val

theorem window_size [IsTotallyComplex L] (hd:¬IsSquare (u:K))
    (hr:r^2=algebraMap K L (u:K)) (hn:2<n) :
    Nat.card (shelf L n)*Nat.card (weight n (classMap K u))=Nat.card (Stack K n):=by
  have h:Fintype.card (InfinitePlace L)=finrank ℚ K:=by
    have hh:=Module.finrank_mul_finrank ℚ K L
    rw [Algebra.IsQuadraticExtension.finrank_eq_two K L,IsTotallyComplex.finrank L] at hh
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero]
    omega
  rw [volume,h,pow_add,mul_assoc,weight_size hd hr,stack_size _ hn,mul_comm]

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
