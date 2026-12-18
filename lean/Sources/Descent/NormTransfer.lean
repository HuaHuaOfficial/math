import ReceiverNormCorner
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-! RR24c. Move a chosen odd-prime edge to an opposite cusp without
assuming any moduli interpretation of the Galois action. Equality
of the two kernels produces the two needed field embeddings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial Polynomial.Bivariate
open scoped TensorProduct Classical
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n : ℕ} {H : BP}

theorem fields {A E F : Type} [CommRing A] [Field E] [Field F]
    (a : A →+* E) (b : A →+* F) (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ (L : Type) (_ : Field L) (i : E →+* L) (j : F →+* L),
      ∀ x, i (a x) = j (b x) := by
  letI := a.toAlgebra
  letI := b.toAlgebra
  letI := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A E F ha hb
  obtain ⟨I,hI⟩ := Ideal.exists_maximal (E ⊗[A] F)
  letI := hI
  letI := Ideal.Quotient.field I
  let q := Ideal.Quotient.mk I
  let i : E →+* (E ⊗[A] F) := Algebra.TensorProduct.includeLeftRingHom
  let j : F →+* (E ⊗[A] F) := Algebra.TensorProduct.includeRight.toRingHom
  refine ⟨_,inferInstance,q.comp i,q.comp j,fun x => ?_⟩
  exact congrArg q (RingHom.congr_fun (show i.comp a=j.comp b from
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap) x)

theorem couple {A : Type} [CommRing A] (a b : A →+* T)
    (h : ∀ x, a x=0 ↔ b x=0) :
    ∃ (L : Type) (_ : Field L) (i j : T →+* L), Function.Injective i ∧
      Function.Injective j ∧ ∀ x, i (a x) = j (b x) := by
  have hker : RingHom.ker a.rangeRestrict ≤ RingHom.ker b := by
    intro x hx
    exact (h x).mp (congrArg Subtype.val (RingHom.mem_ker.mp hx))
  let f := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨b,hker⟩
  have hf (x : A) : f (a.rangeRestrict x)=b x := RingHom.liftOfSurjective_comp_apply _ _ _ x
  have hi : Function.Injective f := by
    intro x y hxy
    obtain ⟨u,rfl⟩ := a.rangeRestrict_surjective x
    obtain ⟨v,rfl⟩ := a.rangeRestrict_surjective y
    rw [hf,hf] at hxy
    have hm := (h (u-v)).mpr (by rw [map_sub,hxy,sub_self])
    exact Subtype.ext (sub_eq_zero.mp ((map_sub a u v).symm.trans hm))
  let g := algebraMap T (FractionRing T)
  have hg : Function.Injective g := IsFractionRing.injective _ _
  obtain ⟨L,hL,i,j,he⟩ := fields (g.comp a.range.subtype) (g.comp f)
    (hg.comp Subtype.val_injective) (hg.comp hi)
  letI := hL
  refine ⟨L,hL,i.comp g,j.comp g,i.injective.comp hg,j.injective.comp hg,fun x => ?_⟩
  have hx := he (a.rangeRestrict x)
  rw [RingHom.comp_apply,RingHom.comp_apply,hf] at hx
  exact hx

namespace Equation
variable (e : Equation r H)
include e

theorem exchange (hn : n≠0) :
    ∃ (L : Type) (_ : Field L) (i j : T →+* L), Function.Injective i ∧
      Function.Injective j ∧
      i (seed (n*r) 1) = j (seed (n*r) 1) ∧
      i (seed (n*r*r) 1) = j (seed n 1) := by
  let f := (clock n hn 1).comp emb
  let g := (clock (n*r) (mul_ne_zero hn e.prime.ne_zero) 1).comp emb
  have hf : Function.Injective f := (clock_inj hn one_ne_zero).comp emb_inj
  have hg : Function.Injective g := (clock_inj (mul_ne_zero hn e.prime.ne_zero) one_ne_zero).comp emb_inj
  have he (p : BP) : g.comp (pair reducedJ (col r)) p = 0 ↔
      f.comp (pair (col r) reducedJ) p=0 := by
    change g (pair reducedJ (col r) p) = 0 ↔ f (pair (col r) reducedJ p)=0
    rw [map_eq_zero_iff _ hg,map_eq_zero_iff _ hf]
    constructor
    · intro hp
      have hh := e.divides _ ((pair_swap (col r) reducedJ p).trans hp)
      obtain ⟨u,hu⟩ := hh
      have hz := congrArg swap hu
      rw [swap_swap_apply,map_mul] at hz
      rw [hz,map_mul,pair_swap,e.down,zero_mul]
    exact fun hp => e.specialize _ e.down hp
  obtain ⟨L,hL,i,j,hi,hj,hij⟩ :=
    couple (g.comp (pair reducedJ (col r))) (f.comp (pair (col r) reducedJ)) he
  letI := hL
  refine ⟨L,hL,i,j,hi,hj,?_,?_⟩
  · have hx := hij (C X)
    simp only [RingHom.comp_apply,pair_C,spec_X] at hx
    change i (clock (n*r) (mul_ne_zero hn e.prime.ne_zero) 1 (emb reducedJ))=j (clock n hn 1 (emb (col r))) at hx
    rw [clock_base _ e.prime.ne_zero,one_pow,←show seed (n*r) 1 =
      clock (n*r) (mul_ne_zero hn e.prime.ne_zero) 1 (emb reducedJ) by
        rw [seed,dite_eq_left (mul_ne_zero hn e.prime.ne_zero)]] at hx
    exact hx
  have hx := hij X
  simp only [RingHom.comp_apply,pair_X] at hx
  change i (clock (n*r) (mul_ne_zero hn e.prime.ne_zero) 1 (emb (col r)))=j (clock n hn 1 (emb reducedJ)) at hx
  rw [clock_base _ e.prime.ne_zero,one_pow] at hx
  rw [show seed n 1=clock n hn 1 (emb reducedJ) from by rw [seed,dite_eq_left hn]]
  exact hx

end Equation
#print axioms fields
#print axioms couple
#print axioms Equation.exchange
end DotsCurve.Center.Receiver.CM.QSeries.Spoke

end

/-! RR24d. The extra branch cannot be already rational over any old tower
unramified at the incoming cusp. Two angular readings plus Vieta suffice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Spoke
open Polynomial Polynomial.Bivariate
open scoped TensorProduct Classical
local notation "S" => PowerSeries (ZMod 2)
local notation "BP" => Polynomial (Polynomial (ZMod 2))
local notation "C₂" => AlgebraicClosure (ZMod 2)
local notation "T" => PowerSeries (AlgebraicClosure (ZMod 2))
variable {r n : ℕ} {H : BP}

theorem vieta_at (hn : n ≠ 0) {p : T[X]} (hp : p≠0) (hd : p.natDegree ≤ r)
    (hr : Nat.Prime r) (ho : Odd r) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (hv : ∀ i : ℕ, p.eval (clock n hn 1 (rot ζ i reducedJ)) = 0) :
    p.natDegree=r ∧ p.nextCoeff= -p.leadingCoeff * clock n hn 1 (emb (col (r^2))) := by
  let w := fun i : ℕ => clock n hn 1 (rot ζ i reducedJ)
  have hw : Set.InjOn w (Finset.range r) := fun i hi j hj h =>
    (different hζ) hi hj (clock_inj hn one_ne_zero h)
  let J := (Finset.range r).image w
  have hc : J.card=r := (Finset.card_image_of_injOn hw).trans (Finset.card_range _)
  have hl : J.val ≤ p.roots := by
    apply (Multiset.le_iff_subset J.nodup).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x∈J from hx)
    exact (mem_roots hp).mpr (hv i)
  have he : J.val=p.roots :=
    Multiset.eq_of_le_of_card_le hl ((Polynomial.card_roots' p).trans (hd.trans hc.ge))
  have hcard : p.roots.card=r := (congrArg Multiset.card he.symm).trans hc
  have hdeg := le_antisymm hd (hcard ▸ Polynomial.card_roots' p)
  have hs := (splits_iff_card_roots.mpr (hcard.trans hdeg.symm)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
  have hsum : J.val.sum=clock n hn 1 (emb (col (r^2))) := by
    rw [←show (∑ x ∈ J,x)=J.val.sum by change (J.val.map id).sum=J.val.sum; rw [Multiset.map_id]]
    rw [show J=(Finset.range r).image w from rfl,Finset.sum_image hw]
    rw [←alias_sum hr ho hζ,map_sum]
  exact ⟨hdeg,hs.trans (congrArg (fun z : T => -p.leadingCoeff*z) ((congrArg Multiset.sum he.symm).trans hsum))⟩


theorem rescale_power {ζ : C₂} {q : T[X]}
    (h : ∀ t, PowerSeries.rescale ζ (q.coeff t) = q.coeff t)
    (k : ℕ) : q.map (PowerSeries.rescale (ζ^k))=q := by
  apply Polynomial.ext
  intro i
  rw [coeff_map]
  induction k with
  | zero => rw [pow_zero,PowerSeries.rescale_one,RingHom.id_apply]
  | succ k ih => rw [pow_succ,PowerSeries.rescale_mul,RingHom.comp_apply,ih,h]

theorem radial_sum {q : T[X]} (hq : q≠0) (hd : q.natDegree≤r)
    (hr : r.Prime) (ho : Odd r) (hn : n≠0) (hc : ¬r∣n)
    {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (h : ∀ t, PowerSeries.rescale ζ (q.coeff t) = q.coeff t)
    (he : q.eval (seed n 1)=0) :
    q.natDegree=r ∧ q.coeff (r-1)= -q.coeff r * seed (n*r*r) 1 := by
  have hz := hζ.pow_of_coprime n (hr.coprime_iff_not_dvd.mpr hc).symm
  have hx (i : ℕ) : q.eval (clock n hn 1 (rot (ζ^n) i reducedJ))=0 := by
    have hs := congrArg (PowerSeries.rescale (ζ^i)) he
    rw [←eval₂_at_apply,←eval_map,rescale_power h i,seed_rescale,one_mul,
      ←pow_mul,mul_comm i n,pow_mul,map_zero] at hs
    rw [clock_rot,one_mul]
    exact hs
  obtain ⟨hn',heq⟩ := vieta_at hn hq hd hr ho hz hx
  have hp : 0 < q.natDegree := hn'.symm ▸ hr.pos
  rw [nextCoeff_of_natDegree_pos hp,leadingCoeff,hn',
    clock_base hn (pow_ne_zero _ hr.ne_zero),one_pow,sq,←mul_assoc] at heq
  exact ⟨hn',heq⟩

namespace Equation
variable (e : Equation r H)
include e

theorem miss {L : Type} [Field L] (i j : T →+* L)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hn : n≠0) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (hmid : i (seed (n*r) 1)=j (seed (n*r) 1))
    (hedge : i (seed (n*r*r) 1)=j (seed n 1)) :
    ∃ a : C₂, a≠0 ∧ j (seed (n*r*r) 1)=i (seed n a) := by
  let f := i.comp (clock n hn 1)
  let g := j.comp (clock n hn 1)
  have hf : Function.Injective f := hi.comp (clock_inj _ one_ne_zero)
  have hg : Function.Injective g := hj.comp (clock_inj _ one_ne_zero)
  have ht : f.comp (emb.comp (spec (col r))) = g.comp (emb.comp (spec (col r))) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp only [f,g,RingHom.comp_apply,spec_X,clock_base hn e.prime.ne_zero,one_pow,hmid]
  have h : j (seed (n*r*r) 1) = g (route r ζ none) := by
    rw [route,show g=j.comp _ from rfl,RingHom.comp_apply,
      clock_base hn (pow_ne_zero _ e.prime.ne_zero),one_pow,sq,←mul_assoc]
  have hz := (e.classify g hg hζ _).mpr ⟨none,h⟩
  rw [←ht] at hz
  obtain ⟨u,hu⟩ := (e.classify f hf hζ _).mp hz
  cases u with
  | none =>
    rw [route,show f=i.comp _ from rfl,RingHom.comp_apply,
      clock_base hn (pow_ne_zero _ e.prime.ne_zero),one_pow,sq,←mul_assoc,hedge] at hu
    have hv := hj hu
    have hh : clock n hn 1 (route r ζ none) = clock n hn 1 (route r ζ (some ⟨0,e.prime.pos⟩)) := by
      rw [route,route,clock_base _ (pow_ne_zero _ e.prime.ne_zero),one_pow,
        sq,←mul_assoc,clock_rot,pow_zero,one_mul]
      exact hv
    have hh' := route_inj e.prime hζ (clock_inj hn one_ne_zero hh)
    contradiction
  | some u =>
    refine ⟨ζ^u.val,pow_ne_zero _ (hζ.ne_zero e.prime.ne_zero),?_⟩
    rw [route,show f=i.comp _ from rfl,RingHom.comp_apply,clock_rot,one_mul] at hu
    exact hu

theorem fresh {L : Type} [Field L] (i j : T →+* L)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hn : n≠0) (hc : ¬r∣n) {ζ : C₂} (hζ : IsPrimitiveRoot ζ r)
    (hmid : i (seed (n*r) 1)=j (seed (n*r) 1))
    (hedge : i (seed (n*r*r) 1)=j (seed n 1))
    {q : T[X]} (hq : q≠0) (he : q.eval (seed n 1)=0)
    (h : ∀ t, PowerSeries.rescale ζ (q.coeff t)=q.coeff t)
    (hc' : ∀ t, ∃ b, PowerSeries.rescale ζ b=b ∧ i b=j (q.coeff t)) :
    r+1≤q.natDegree := by
  by_contra! hd
  obtain ⟨hn',hs⟩ := radial_sum hq (Nat.le_of_lt_succ hd) e.prime e.odd hn hc hζ h he
  obtain ⟨a,ha,hja⟩ := e.miss i j hi hj hn hζ hmid hedge
  obtain ⟨u,hu,hiu⟩ := hc' (r-1)
  obtain ⟨v,hv,hiv⟩ := hc' r
  have hne : v≠0 := by
    intro h0
    have hl : q.coeff r=0 := hj (hiv.symm.trans (by rw [h0,map_zero,map_zero]))
    exact hq (leadingCoeff_eq_zero.mp (by rw [leadingCoeff,hn',hl]))
  have hq' : u = -v*seed n a := by
    apply hi
    rw [hiu,hs,map_mul,map_neg,hja,←hiv,map_mul,map_neg]
  have hv' := congrArg (PowerSeries.rescale ζ) hq'
  rw [hu,hq',map_mul,map_neg,hv,seed_rescale] at hv'
  have hh := mul_left_cancel₀ (neg_ne_zero.mpr hne) hv'
  have hh' := congrArg (PowerSeries.coeff n) hh
  rw [ray hn,ray hn] at hh'
  exact hc ((hζ.pow_eq_one_iff_dvd n).mp (mul_left_cancel₀ ha
    (hh'.symm.trans (mul_one a).symm)))

end Equation
#print axioms Equation.miss
#print axioms Equation.fresh
end DotsCurve.Center.Receiver.CM.QSeries.Spoke
