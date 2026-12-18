import ReceiverQuadraticLaw

/-! Exact counting by one finite Fourier sum.  The application will take
A to be represented S-unit classes in the local product P, U the local
radicand subgroup, B the S-unit classes upstairs, and N the actual norm
followed by localisation. No duality theorem is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace DotsCurve.Tower.Binary.Mass
open Finset
open scoped Classical

variable {P B:Type} [CommGroup P] [CommGroup B]

def sign (x:ZMod 2) : ℤ:=if x=0 then 1 else -1

theorem negates (x:ZMod 2) : sign (1+x)= -sign x:=by revert x;decide

theorem cancel [Fintype P] (f:P→ZMod 2) (hf:∀a b,f (a*b)=f a+f b)
    (x:P) (hx:f x≠0) : ∑a:P,sign (f a)=0 :=by
  have he:f x=1:=(show ∀c:ZMod 2,c≠0→c=1 by decide) _ hx
  have h:=Equiv.sum_comp (Equiv.mulLeft x) (fun a=>sign (f a))
  simp only [Equiv.coe_mulLeft,hf,he,negates,sum_neg_distrib] at h
  omega

structure Form (P:Type) [CommGroup P] where
  e : P→P→ZMod 2
  flip : ∀x y,e x y=e y x
  add : ∀x y z,e x (y*z)=e x y+e x z
  radical : ∀x,(∀y,e x y=0)→x=1

namespace Form
variable (h:Form P)

theorem left (x y z:P) : h.e (x*y) z=h.e x z+h.e y z:=by
  rw [h.flip,h.add,h.flip z x,h.flip z y]

theorem right_one (x:P) : h.e x 1=0:=by
  have t:=h.add x 1 1
  rw [one_mul] at t
  exact (add_left_cancel ((add_zero _).trans t)).symm

def ortho (A:Subgroup P) : Subgroup P where
  carrier:={x|∀y∈A,h.e x y=0}
  one_mem':=by intro y _;rw [h.flip];exact h.right_one _
  mul_mem':=by
    intro x y hx hy z hz
    rw [h.left,hx z hz,hy z hz,add_zero]
  inv_mem':=by
    intro x hx z hz
    have t:=h.left x⁻¹ x z
    rw [inv_mul_cancel,h.flip 1,h.right_one,hx z hz,add_zero] at t
    exact t.symm

theorem sup (A U:Subgroup P) : h.ortho (A⊔U)=h.ortho A⊓h.ortho U :=by
  ext x
  constructor
  · exact fun hx=>⟨fun y hy=>hx y ((le_sup_left:A≤A⊔U) hy),fun y hy=>hx y ((le_sup_right:U≤A⊔U) hy)⟩
  rintro ⟨hx,hy⟩ y he
  obtain ⟨a,ha,b,hb,rfl⟩:=Subgroup.mem_sup.mp he
  rw [h.add,hx _ ha,hy _ hb,zero_add]

theorem total [Finite P] (A:Subgroup P) :
    Nat.card (h.ortho A)*Nat.card A=Nat.card P:=by
  let : Fintype P:=Fintype.ofFinite _
  have hor (x:P) :
      (∑y:A,sign (h.e x y))=if x∈h.ortho A then (Nat.card A:ℤ) else 0:=by
    split_ifs with hx
    · have hz (y:A) : h.e x y=0:=hx _ y.property
      simp only [hz,sign,ite_true,sum_const,card_univ,nsmul_eq_mul,mul_one,
        Nat.card_eq_fintype_card]
    change ¬∀y∈A,h.e x y=0 at hx
    push Not at hx
    obtain ⟨y,hy,hn⟩:=hx
    exact cancel (fun z:A=>h.e x z) (fun y z=>h.add x y z) ⟨y,hy⟩ hn
  have ver (y:A) :
      (∑x:P,sign (h.e x y))=if y=1 then (Nat.card P:ℤ) else 0:=by
    split_ifs with hy
    · subst y
      simp only [Subgroup.coe_one,h.right_one,sign,ite_true,sum_const,card_univ,
        nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    have hn:¬∀z,h.e y z=0:=fun e=>hy (Subtype.ext (h.radical _ e))
    obtain ⟨z,hz⟩:=not_forall.mp hn
    exact cancel (fun x:P=>h.e x y) (fun a b=>h.left a b y) z ((h.flip z y).trans_ne hz)
  have eq:(∑x:P,∑y:A,sign (h.e x y))=∑y:A,∑x:P,sign (h.e x y):=sum_comm
  simp_rw [hor,ver] at eq
  rw [Finset.sum_ite_eq',ite_eq_left (mem_univ _),←Finset.sum_filter,sum_const,
    nsmul_eq_mul,←Fintype.card_subtype] at eq
  have e:((Nat.card (h.ortho A):ℤ)*(Nat.card A:ℤ))=(Nat.card P:ℤ):=by
    simpa only [Nat.card_eq_fintype_card] using eq
  exact_mod_cast e

theorem join_card [Finite P] (A U:Subgroup P) :
    Nat.card (A⊔U:Subgroup P)*Nat.card (A⊓U:Subgroup P)=Nat.card A*Nat.card U:=by
  have e:=Subgroup.relIndex_mul_card A (A⊔U)
  rw [Subgroup.relIndex_sup_left,inf_eq_left.mpr (le_sup_left : A≤A⊔U)] at e
  rw [←e,mul_comm _ (Nat.card A),mul_assoc,Subgroup.relIndex_mul_card]

theorem image [Finite P] [Finite B] (A U:Subgroup P) (N:B→*P)
    (hI:A≤h.ortho A) (hN:N.range≤A) (hN':N.range≤h.ortho U)
    (hP:Nat.card B*Nat.card U=Nat.card P)
    (hk:2*Nat.card N.ker≤Nat.card A) (he:Nat.card (A⊓U:Subgroup P)≤2) :
    N.range=h.ortho (A⊔U):=by
  have hl:N.range≤h.ortho (A⊔U):=by
    rw [h.sup]
    exact le_inf (hN.trans hI) hN'
  apply Subgroup.eq_of_le_of_card_ge hl
  refine le_of_mul_le_mul_right ?_ (Nat.card_pos (α:=↥(A⊔U:Subgroup P)))
  rw [h.total,←hP,←Subgroup.card_ker_mul_card_range N]
  refine le_of_mul_le_mul_right ?_ (Nat.card_pos (α:=↥(A⊓U:Subgroup P)))
  rw [mul_assoc (Nat.card N.range),join_card]
  calc
    _ = Nat.card N.range*((Nat.card (A⊓U:Subgroup P)*Nat.card N.ker)*Nat.card U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ he).trans hk))

#print axioms total
#print axioms join_card
#print axioms image
end Form
end DotsCurve.Tower.Binary.Mass
