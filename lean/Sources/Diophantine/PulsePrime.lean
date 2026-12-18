import DotsPulseRibbon

/-! CP3021–3055. A literal finite integral clock for every horizontal
height-one test. This uses an actual distinguished polynomial over the
chosen value DVR, including tests with arbitrarily large degree. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCT.Pass
open DotsCT.Movement DotsCurve.Horizontal IsLocalRing PowerSeries
open scoped PowerSeries Classical
variable {R:Type} [CommRing R] [IsDomain R] [IsLocalRing R]
  [IsAdicComplete (maximalIdeal R) R]

omit [IsDomain R] in
theorem primitive_factor {g:R⟦X⟧} (hg:g≠0)
    {π:R} (hp:maximalIdeal R=Ideal.span {π}):
    ∃ (a:ℕ) (q:R⟦X⟧),g=(C π)^a*q ∧ map (residue R) q≠0:=by
  have hf:FiniteMultiplicity (C π) g:=by
    unfold FiniteMultiplicity
    by_contra! h
    apply hg
    apply PowerSeries.ext
    intro i
    rw [map_zero]
    apply (inferInstance:IsHausdorff (maximalIdeal R) R).haus
    intro a
    have ht:(C π)^a∣g:=(pow_dvd_pow _ (Nat.le_succ a)).trans (h a)
    obtain ⟨y,hy⟩:=ht
    apply SModEq.zero.mpr
    rw [hy,←map_pow,coeff_C_mul,hp,Ideal.span_singleton_pow]
    simpa only [smul_eq_mul] using Submodule.smul_mem_smul
      (show π^a∈Ideal.span {π^a} from Ideal.subset_span (Set.mem_singleton _))
      (Submodule.mem_top : coeff i y ∈ (⊤:Submodule R R))
  obtain ⟨q,hq,hu⟩:=hf.exists_eq_pow_mul_and_not_dvd
  refine ⟨_,q,hq,fun he=>hu ?_⟩
  have hq' (i:ℕ) : π∣coeff i q:=by
    rw [←Ideal.mem_span_singleton,←hp,←residue_eq_zero_iff,←coeff_map,he,map_zero]
  choose x hx using hq'
  refine ⟨PowerSeries.mk x,?_⟩
  apply PowerSeries.ext
  intro i
  rw [coeff_C_mul,coeff_mk,hx]

theorem prime_shape {V:Type} [CommRing V] [Algebra R⟦X⟧ V]
    [IsLocalization.Away (2:R⟦X⟧) V] {p:V} (h:Prime p)
    {π:R} (hp:maximalIdeal R=Ideal.span {π}) (h₂:π∣2):
    ∃P:Polynomial R,P.IsDistinguishedAt (maximalIdeal R)∧0<P.natDegree∧
      Associated (algebraMap R⟦X⟧ V (P:R⟦X⟧)) p:=by
  obtain ⟨x,hx⟩:∃x:R⟦X⟧,Associated (algebraMap R⟦X⟧ V x) p:=
    ⟨_,IsLocalization.Away.associated_sec_fst (2:R⟦X⟧) p⟩
  have hxn:x≠0:=fun he=>h.ne_zero (hx.eq_zero_iff.mp (by rw [he,map_zero]))
  obtain ⟨a,q,hq,hu⟩:=primitive_factor hxn hp
  have hi:IsUnit (algebraMap R⟦X⟧ V (C π)):=by
    apply (IsLocalization.Away.algebraMap_isUnit_iff (2:R⟦X⟧)).mpr
    exact ⟨1,by simpa only [map_ofNat,pow_one] using map_dvd (C:R→+*R⟦X⟧) h₂⟩
  let P:=q.weierstrassDistinguished hu
  have he:Associated (algebraMap R⟦X⟧ V (P:R⟦X⟧)) p:=by
    rw [hq,map_mul,map_pow,mul_comm] at hx
    have hh:= (associated_mul_unit_right _ _ (hi.pow a)).trans hx
    rw [q.eq_weierstrassDistinguished_mul_weierstrassUnit hu,map_mul] at hh
    exact (associated_mul_unit_left _ _ ((q.isUnit_weierstrassUnit hu).map _)).symm.trans hh
  have hm:P.IsDistinguishedAt (maximalIdeal R):=q.isDistinguishedAt_weierstrassDistinguished hu
  refine ⟨P,hm,Nat.pos_of_ne_zero fun hz=>?_,he⟩
  apply h.not_isUnit
  exact he.isUnit_iff.mp (by rw [hm.monic.natDegree_eq_zero.mp hz,Polynomial.coe_one,map_one];exact isUnit_one)



variable {n:ℕ}

abbrev axis (n:ℕ) := Ideal.span {character ℤ_[2] n - 1}

theorem complete_axis {B:Type} [CommRing B] [Algebra ℤ_[2] B] [IsDomain B] [IsDiscreteValuationRing B]
    {ι:Type} [Fintype ι] (b:Module.Basis ι ℤ_[2] B) {π:B} (hp:maximalIdeal B=Ideal.span {π})
    (h₂:π∣2) {d:ℕ} (hd:0<d) (hu:(2:B)∣π^d) :
    IsAdicComplete (maximalIdeal B) B where
  prec' f hf:=by
    simp only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,hp,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hf ⊢
    have hg (i:ι):∃a:ℤ_[2], ∀n:ℕ, (2:ℤ_[2])^n ∣ b.equivFun (f (d*n)) i - a:=by
      have he:IsPrecomplete (maximalIdeal ℤ_[2]) ℤ_[2]:=inferInstance
      have hf' := he.prec (f:=fun n=>b.equivFun (f (d*n)) i)
      simp only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,PadicInt.maximalIdeal_eq_span_p,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton,Nat.cast_ofNat] at hf'
      apply hf'
      intro n m hnm
      obtain ⟨y,hy⟩: (2:B)^n ∣ f (d*n)-f (d*m) :=by
        apply dvd_trans _ (hf (Nat.mul_le_mul_left d hnm))
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd hu _
      refine ⟨b.equivFun y i,?_⟩
      rw [←Pi.sub_apply,←map_sub,hy]
      have hs:(2:B)^n*y=(2:ℤ_[2])^n • y:=by rw [Algebra.smul_def,map_pow,map_ofNat]
      rw [hs,map_smul,Pi.smul_apply,smul_eq_mul]
    choose g h using hg
    refine ⟨b.equivFun.symm g,fun n=>?_⟩
    have hl:n≤d*n:=by nlinarith
    rw [←sub_add_sub_cancel (f n) (f (d*n)) (b.equivFun.symm g)]
    apply dvd_add (hf hl)
    apply dvd_trans (pow_dvd_pow_of_dvd h₂ n)
    choose x hx using fun i=>h i n
    refine ⟨b.equivFun.symm x,?_⟩
    have hs:(2:B)^n*b.equivFun.symm x=(2:ℤ_[2])^n • b.equivFun.symm x:=by
      rw [Algebra.smul_def,map_pow,map_ofNat]
    apply b.equivFun.injective
    rw [hs,map_sub,map_smul,b.equivFun.apply_symm_apply,b.equivFun.apply_symm_apply]
    exact funext hx

theorem complete_store (n:ℕ) [IsDomain (Store n)] [h:IsDiscreteValuationRing (Store n)]
    (hm:maximalIdeal (Store n)=axis n) :
    IsAdicComplete (maximalIdeal (Store n)) (Store n):=by
  have hx:=specialize_generator (two_mem two_adic_irreducible) n
  rw [map_add,map_one] at hx
  have ha:character ℤ_[2] n-1=arrow n X:=by rw [←hx,add_comm,add_sub_cancel_right]
  have hb:=generator_divides two_adic_irreducible n
  refine complete_axis (d:=2^n) (AdjoinRoot.powerBasisAux' (shift_monic ℤ_[2] n)) hm ?_ ?_ ?_
  · rw [ha]
    exact hb
  · exact (show 0<2^n by positivity)
  · rw [ha]
    let ζ:=character ℤ_[2] n
    let t:=arrow n X
    have h₀:1+t=ζ:=hx
    have h₁:∀k:ℕ, ∃y:Store n,ζ ^ (2^k)=1+t ^ (2^k)+2*y:=by
      intro k
      induction k with
      | zero=>exact ⟨0,by rw [pow_zero,pow_one,pow_one,mul_zero,add_zero,h₀]⟩
      | succ k ih=>
        obtain ⟨w,hw⟩:=ih
        exact ⟨t^(2^k)+2*w*(1+t^(2^k)+w),by
          rw [pow_succ,pow_mul,pow_mul,hw]
          ring⟩
    obtain ⟨w,hw⟩:=h₁ n
    rw [show ζ^(2^n)= -1 by apply half_period] at hw
    change (2:Store n)∣t^(2^n)
    exact ⟨-(1+w),by linear_combination -hw⟩

#print axioms complete_axis
#print axioms complete_store

structure Lens (p:ArithmeticFiber n) where
  test : Polynomial (Store n)
  mark : test.IsDistinguishedAt (axis n)
  pos : 0<test.natDegree
  identifies : Associated (algebraMap (PowerSeries (Store n)) (ArithmeticFiber n)
    (test:PowerSeries (Store n))) p

theorem exists_lens {p:ArithmeticFiber n} (hp:Prime p) : Nonempty (Lens p) :=by
  obtain ⟨hd,hl,hm⟩:=value_ring two_adic_irreducible n
  have hcomplete:=complete_store n hm
  have hx:=specialize_generator (two_mem two_adic_irreducible) n
  rw [map_add,map_one] at hx
  have h₂:character ℤ_[2] n-1 ∣ 2:=by
    rw [←hx,add_comm,add_sub_cancel_right]
    exact generator_divides two_adic_irreducible n
  obtain ⟨P,hP,ht,ha⟩:=prime_shape hp hm h₂
  rw [hm] at hP
  exact ⟨P,hP,ht,ha⟩

namespace Lens
variable {p:ArithmeticFiber n} (L:Lens p)

def raised (k:ℕ) := L.test^k

theorem monic (k:ℕ) : (L.raised k).Monic := L.mark.monic.pow k

theorem degree (k:ℕ) : (L.raised k).natDegree=L.test.natDegree*k:=by
  let hd:=character_domain two_adic_irreducible n
  rw [raised,Polynomial.natDegree_pow,mul_comm]

theorem marked {k:ℕ} (hk:0<k) : (L.raised k).IsDistinguishedAt (axis n):=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases he:k=0
    · simpa [raised,he] using L.mark
    · rw [raised,pow_succ]
      exact (ih (Nat.pos_of_ne_zero he)).mul L.mark

abbrev space (k:ℕ):Type := AdjoinRoot (L.raised k)

theorem register (k:ℕ):
    Nonempty (Module.Basis (Fin (2^n) × Fin (L.test.natDegree*k)) ℤ_[2] (L.space k)):=by
  let b:=AdjoinRoot.powerBasisAux' (shift_monic ℤ_[2] n)
  let c:=AdjoinRoot.powerBasisAux' (L.monic k)
  let e:=b.smulTower c
  exact ⟨e.reindex (Equiv.prodCongr (finCongr (shift_degree ℤ_[2] n))
    (finCongr (L.degree k)))⟩

theorem bounded {k:ℕ} (hk:0<k) :
    ∃φ:PowerSeries (Store n)→+*L.space k,Function.Surjective φ ∧
      (∀g:Polynomial (Store n),φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g) ∧
      (∀f,φ f=0 ↔ (L.test:PowerSeries (Store n))^k∣f) ∧
      IsUnit (1+AdjoinRoot.root (L.raised k)) :=by
  obtain ⟨hd,hl,hm⟩:=value_ring two_adic_irreducible n
  have hcomplete:=complete_store n hm
  have ht:(L.raised k).IsDistinguishedAt (maximalIdeal (Store n)):=by
    rw [hm]
    exact L.marked hk
  let e:=ht.algEquivQuotient
  let φ:PowerSeries (Store n)→+*L.space k:=
    e.symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hf (g:Polynomial (Store n)):φ (g:PowerSeries (Store n))=AdjoinRoot.mk (L.raised k) g:=
    e.symm_apply_apply (AdjoinRoot.mk (L.raised k) g)
  refine ⟨φ,fun x=>?_,hf,fun f=>?_,?_⟩
  · obtain ⟨g,rfl⟩:=AdjoinRoot.mk_surjective x
    exact ⟨_,hf g⟩
  · change e.symm (Ideal.Quotient.mk _ f)=0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton,raised,Polynomial.coe_pow]
  · have hu:IsUnit (1+(X:PowerSeries (Store n))):=by
      rw [isUnit_iff_constantCoeff,map_add,map_one,constantCoeff_X,add_zero]
      exact isUnit_one
    have hh:=hu.map φ
    have hX:=hf Polynomial.X
    rw [Polynomial.coe_X,AdjoinRoot.mk_X] at hX
    rwa [map_add,map_one,hX] at hh

#print axioms monic
#print axioms degree
#print axioms marked
#print axioms register
#print axioms bounded
end Lens
#print axioms exists_lens

#print axioms primitive_factor
#print axioms prime_shape
end DotsCT.Pass
end
