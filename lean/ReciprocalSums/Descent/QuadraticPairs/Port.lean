import ReciprocalSums.Descent.QuadraticPairs.Wide
import ReciprocalSums.Descent.QuadraticPairs.Adjacent
import ReciprocalSums.CMForms.CMReversal
import ReciprocalSums.CMForms.CMSquare
import ReciprocalSums.WeilPairing.Full
import ReciprocalSums.CMForms.CMAtTwo

/-! Unit direction from a single full horizontal cycle. A weak bound
on each discriminant ratio becomes an equality throughout the cycle
because its exact total is a local unit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I:Ideal A} {H:AddSubgroup A}


open IsUltrametricDist ModularForm Wheel Return
open Polynomial
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
    (σ:ℂ→+*F) {B D:AddSubgroup ℂ} {u v:ℕ→ℤ[X]}

theorem linked_value (C:Chart B) (h:Linked q C D):
    ∃i:Option (ZMod q),(cusp D)⁻¹=J (tile q i C.z) ∧ Delta B/Delta D=jump q i C.z:=by
  obtain ⟨i,Y,hy,hw⟩:=h
  refine ⟨i,by rw [chart_read Y,hy],?_⟩
  have hr:(q:ℂ)≠0:=Nat.cast_ne_zero.mpr hq.out.ne_zero
  rw [Delta_chart C,Delta_chart Y,Chart.value,Chart.value,hy,hw]
  cases i with
  | none =>
    simp only [if_true,one_mul,jump_south]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 12 C.nw)]
  | some i =>
    simp only [Option.some_ne_none,if_false,jump_north,mul_pow]
    field_simp [C.nw,discriminant_ne_zero]

theorem linked_step (C:Chart B) (h:Linked q C D) (hc:code q u v)
    (ho:2<q) (hs:‖(q:F)‖<1) (hj:‖σ ((cusp B)⁻¹)‖≤1) :
    ‖σ (Delta B)‖≤‖σ (Delta D)‖ ∧ (‖σ (Delta B)‖=‖σ (Delta D)‖→
      Spring q u v (σ ((cusp B)⁻¹)) (σ ((cusp D)⁻¹))):=by
  have hz:0<‖σ (Delta D)‖:=by
    obtain ⟨i,Y,_⟩:=h
    rw [Delta_chart Y];exact norm_pos_iff.mpr ((map_ne_zero σ).mpr Y.value_ne)
  obtain ⟨i,hi,hi'⟩:=linked_value C h
  rw [chart_read C] at hj ⊢
  rw [hi]
  constructor
  · have ht:=next_ratio σ hj ho i
    rw [←hi',map_div₀,norm_div,div_le_iff₀ hz,one_mul] at ht
    exact ht
  intro he
  apply fountain σ hc hj ho hs i
  rw [←hi',map_div₀,norm_div,he,div_self hz.ne']

def CleanSide (T:Split A q) (o:Oriented A f) (σ:ℂ→+*F) : Prop:=
  ∀x:A,T.r x≠0→‖σ (o.i x)‖=1

theorem left_unit (ht:CleanSide T o σ) {d:ℕ} {x:A}
    (hx:(RingHom.ker T.l)^d=Ideal.span {x}): ‖σ (o.i x)‖=1:=by
  apply ht
  obtain ⟨z,hz,hz'⟩:=T.onto 0 1
  have hu:z^d∈(RingHom.ker T.l)^d:=Ideal.pow_mem_pow hz d
  rw [hx] at hu
  obtain ⟨y,hy⟩:=Ideal.mem_span_singleton.mp hu
  intro he
  have hh:=congrArg T.r hy
  rw [map_pow,hz',one_pow,map_mul,he,zero_mul] at hh
  exact one_ne_zero hh

variable [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {π:A→+*ZMod N} (S:DyadicAt p π)

def stair (T:Split A q) (I:Ideal A) (H:AddSubgroup A) (i:ℕ):AddSubgroup A:=
  reduce ((RingHom.ker T.l)^i) I H

theorem stair_full (hf:Full k I H) (i:ℕ):
    Full k ((RingHom.ker T.l)^i*I) (stair T I H i):=reduce_full _ hf

theorem stair_zero (hf:Full k I H):stair T I H 0=H:=by
  unfold stair reduce;rw [pow_zero,one_mul,inf_eq_left.mpr hf.1]

theorem stair_succ (i:ℕ) :stair T I H (i+1)=
    reduce (RingHom.ker T.l) ((RingHom.ker T.l)^i*I) (stair T I H i):=by
  unfold stair
  rw [reduce_mul,pow_succ']

include S in
theorem march (hd:2∣N) (hm:p%8=7) (h2:‖(2:F)‖=1)
    (ho:2<q) (hs:‖(q:F)‖<1) (ht:CleanSide T o σ)
    (hc:code q u v) (hk:0<k) (hn:¬q∣k) (hi:I≠0) (hf:Full k I H) :
    ∃d:ℕ,0<d ∧ (∀i:ℕ,invJ o (stair T I H (d+i))=invJ o (stair T I H i)) ∧
      ∀i:ℕ, Spring q u v (σ (invJ o (stair T I H i))) (σ (invJ o (stair T I H (i+1)))):=by
  obtain ⟨d,hd',x,hx,hx'⟩:=left_return T hk hn
  have hu:=left_unit o T σ ht hx
  have hz:o.i x≠0:=by
    intro e
    rw [e,map_zero,norm_zero] at hu
    exact zero_ne_one hu
  let L(i:ℕ):=(stair T I H i).map o.i.toAddMonoidHom
  have hret(i:ℕ):L (i+d)=scale (o.i x) (L i):=by
    unfold L
    rw [scale_image,←return_scale hx' (stair_full T hf i)]
    unfold stair
    rw [←hx,reduce_mul,add_comm i,pow_add]
  let z(i:ℕ):=‖σ (Delta (L i))‖
  have hstep(i:ℕ):z i ≤ z (i+1) ∧ (z i=z (i+1)→
      Spring q u v (σ (invJ o (stair T I H i))) (σ (invJ o (stair T I H (i+1))))):=by
    have hfi:=stair_full T hf i
    have hni:=(mul_ne_zero (pow_ne_zero i (left_nonzero T)) hi)
    obtain ⟨⟨C⟩,hj⟩:=present S o hd hm σ h2 (Nat.mul_pos hk (AxisPair.PrincipalTest.norm_pos hni))
      (full_wide (Ideal.absNorm_mem _) hfi)
    have hl:Linked q C (L (i+1)):=by
      unfold L;rw [stair_succ];exact left_link o T hn hni hfi C
    exact linked_step σ C hl hc ho hs hj
  have hfz(i:ℕ):z (i+d)=z i:=by
    unfold z
    rw [hret]
    have h:=congrArg (fun a:ℂ=>‖σ a‖) (Delta_homogeneous _ hz (L i))
    simpa only [map_mul,map_pow,norm_mul,norm_pow,hu,one_pow,mul_one] using h
  have hmo:Monotone z:=monotone_nat_of_le_succ fun i=>(hstep i).1
  refine ⟨d,hd',?_,fun i=>(hstep i).2 (le_antisymm (hstep i).1
    ((hmo (show i + 1 ≤ i + d by omega)).trans_eq (hfz i)))⟩
  intro i
  change (cusp (L (d+i)))⁻¹= (cusp (L i))⁻¹
  rw [add_comm d,hret,cusp_scale _ hz]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! The direction forced by a fixed odd residue place. Complex
conjugation suffices to choose either specified prime over q. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I:Ideal A} {H:AddSubgroup A}


open scoped ComplexConjugate
open IsUltrametricDist
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
    (σ:ℂ→+*F)

theorem inside (h2:‖(2:F)‖=1) (x:A):‖σ (o.i x)‖≤1:=by
  let l:=σ.comp o.i
  have h:‖2*l o.root+f.b‖≤1:=by
    have he:=(congrArg l o.discr)
    simp only [map_pow,map_add,map_mul,map_ofNat,map_natCast,map_neg] at he
    have hr:‖2*l o.root+f.b‖^2≤1:=by
      rw [←norm_pow,he,norm_neg];exact norm_natCast_le_one F p
    nlinarith
  have hm:‖l o.root‖≤1:=by
    have hi:=norm_add_le_max (2*l o.root+f.b) (-(f.b:F))
    rw [←sub_eq_add_neg,norm_neg,add_sub_cancel_right,norm_mul,h2,one_mul] at hi
    exact hi.trans (max_le h (norm_natCast_le_one F _))
  change ‖l x‖≤1
  obtain ⟨a,b,rfl⟩:=o.coords x
  rw [map_add,map_intCast,map_mul,map_intCast]
  refine (norm_add_le_max _ _).trans (max_le (norm_intCast_le_one F _) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_intCast_le_one F _)).trans hm

theorem turn_unit (h2:‖(2:F)‖=1) (hσ:‖(q:F)‖<1) (x:A) (hx:T.l x=0)
    (hy:T.r x=1) (hz:‖σ (o.i x)‖=1):CleanSide T o σ:=by
  intro y hu
  obtain ⟨z,hz',hz''⟩:=T.onto 0 (T.r y)⁻¹
  obtain ⟨w,hw⟩:= T.ker (x-y*z) (by rw [map_sub,hx,map_mul,hz',mul_zero,sub_self])
    (by rw [map_sub,hy,map_mul,hz'',mul_inv_cancel₀ hu,sub_self])
  have hb:‖σ (o.i (x-y*z))‖<1:=by
    rw [hw,map_mul,map_natCast,map_mul,map_natCast,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inside o σ h2 w)).trans_lt hσ
  rw [map_sub,map_mul,map_sub,map_mul] at hb
  have ht:=norm_add_le_max (σ (o.i x)-σ (o.i y)*σ (o.i z)) (σ (o.i y)*σ (o.i z))
  rw [sub_add_cancel,hz,le_max_iff,norm_mul] at ht
  exact le_antisymm (inside o σ h2 y) ((ht.resolve_left hb.not_ge).trans
    (mul_le_of_le_one_right (norm_nonneg _) (inside o σ h2 z)))

theorem orient (h2:‖(2:F)‖=1) (hσ:‖(q:F)‖<1):
    CleanSide T o σ ∨ CleanSide T o (σ.comp (starRingEnd ℂ)):=by
  obtain ⟨x,hx,hy⟩:=T.onto 0 1
  have he (t:A):T.l (o.twin t)=T.r t:=DFunLike.congr_fun (o.interchange T).1 t
  have hf (t:A):T.r (o.twin t)=T.l t:=DFunLike.congr_fun (o.interchange T).2 t
  by_cases hu:‖σ (o.i x)‖=1
  · exact Or.inl (turn_unit o T σ h2 hσ x hx hy hu)
  right
  apply turn_unit o T _ h2 hσ x hx hy
  change ‖σ (conj (o.i x))‖=1
  rw [←AxisPair.Ray.reflect_embed]
  apply le_antisymm (inside o σ h2 _)
  by_contra! hv
  obtain ⟨w,hw⟩:=T.ker (1-(x+o.twin x)) (by rw [map_sub,map_one,map_add,hx,he,hy,zero_add,sub_self])
    (by rw [map_sub,map_one,map_add,hy,hf,hx,add_zero,sub_self])
  have hb:‖σ (o.i (1-(x+o.twin x)))‖<1:=by
    rw [hw,map_mul,map_natCast,map_mul,map_natCast,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (inside o σ h2 w)).trans_lt hσ
  rw [map_sub,map_one,map_add,map_sub,map_one,map_add] at hb
  have hi:=norm_add_le_max (1-(σ (o.i x)+σ (o.i (o.twin x)))) (σ (o.i x)+σ (o.i (o.twin x)))
  rw [sub_add_cancel,norm_one] at hi
  exact (hi.trans_lt (max_lt hb ((norm_add_le_max _ _).trans_lt
    (max_lt ((inside o σ h2 x).lt_of_ne hu) hv)))).false

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! Transfer the identity on the tensor-free cycle to the actual
local Frobenius. No analytic functions on the completion are needed
besides the norm on the images of algebraic values. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I:Ideal A} {H:AddSubgroup A}

open IsUltrametricDist ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Tower
open scoped Cardinal ComplexConjugate
open Cardinal ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame
theorem extend_odd {A : Type} [CommRing A] [IsDomain A] [Countable A]
    (i : A →+* ℂ) (e : A →+* ℂ_[q]) (hi : Function.Injective i) (he : Function.Injective e) :
    ∃ σ : ℂ →+* ℂ_[q], ∀ a, σ (i a) = e a := by
  let := i.toAlgebra
  let := e.toAlgebra
  let : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  let : Module.IsTorsionFree A ℂ_[q] := Module.isTorsionFree_iff_algebraMap_injective.mpr he
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis A ℂ
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis A ℂ_[q]
  have hK := continuum_le_cardinal_of_nontriviallyNormedField ℂ_[q]
  have hst : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
      mk_le_aleph0 (aleph0_lt_continuum.trans_le hK)]
    exact (mk_le_of_injective (show Function.Injective (fun x : s => (x:ℂ)) from Subtype.val_injective)).trans (mk_complex.le.trans hK)
  obtain ⟨j⟩ := hst
  have hu := ht.1.comp j j.injective
  let R := Algebra.adjoin A (Set.range (fun x : s => (x:ℂ)))
  let b : R →ₐ[A] ℂ_[q] := (Algebra.adjoin A _).val.comp (hu.aevalEquiv.toAlgHom.comp
    hs.1.aevalEquiv.symm.toAlgHom)
  have hb : Function.Injective b := Subtype.val_injective.comp
    (hu.aevalEquiv.injective.comp hs.1.aevalEquiv.symm.injective)
  let := b.toRingHom.toAlgebra
  let : Module.IsTorsionFree R ℂ_[q] := Module.isTorsionFree_iff_algebraMap_injective.mpr hb
  let : Algebra.IsAlgebraic R ℂ := hs.isAlgebraic
  let σ : ℂ →ₐ[R] ℂ_[q] := IsAlgClosed.lift
  refine ⟨σ.toRingHom,fun a => ?_⟩
  exact (σ.commutes (algebraMap A R a)).trans (b.commutes a)
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
    {u v:ℕ→Polynomial ℤ}

theorem periodic_frob (hq':‖(q:F)‖<1) (g:F→+*F) (hi:∀x,‖g x‖=‖x‖)
    (hg:∀x:F,‖x‖≤1→‖g x-x^q‖<1)
    (z:ℕ→F) (hz:∀j:ℕ,Spring q u v (z j) (z (j+1)))
    {d:ℕ} (hd:0<d) (he:∀i:ℕ,z (d+i)=z i):
    g (z 0)=z 1:=by
  refine spring_period hd hq' (fun i=>g (z i)) (fun i=>z (i+1))
    (fun i _=>(hz i).orbit g hi) (fun i _=>hz _) ?_ ?_ (he _)
  · intro i _
    have h:=(hz i).close.trans_lt hq'
    have hl:=norm_add_le_max (g (z i)-z i^q) (-(z (i+1)-z i^q))
    rw [norm_neg,←sub_eq_add_neg,sub_sub_sub_cancel_right] at hl
    exact hl.trans_lt (max_lt (hg _ (hz i).1) h)
  simpa only [add_zero] using congrArg g (he 0)

def Up (q:ℕ) [Fact q.Prime]:PadicAlgCl q→+*ℂ_[q]:=algebraMap _ _

theorem up_norm (x:PadicAlgCl q):‖Up q x‖=‖x‖:=PadicComplex.norm_extends q x

theorem q_small:‖(q:PadicAlgCl q)‖<1:=by
  have h:=PadicAlgCl.norm_extends q (q:ℚ_[q])
  change ‖algebraMap ℚ_[q] (PadicAlgCl q) (q:ℚ_[q])‖=_ at h
  rw [map_natCast] at h
  rw [h]
  exact Padic.norm_p_lt_one

theorem q_odd (ho:2<q):‖(2:ℂ_[q])‖=1:=by
  have h:‖(2:ℚ_[q])‖=1:=by
    simpa using (Padic.norm_natCast_eq_one_iff (p:=q) (n:=2)).mpr
      ((Nat.coprime_primes hq.out Nat.prime_two).mpr ho.ne')
  have he:=PadicComplex.norm_extends' q (2:ℚ_[q])
  change ‖algebraMap ℚ_[q] ℂ_[q] 2‖=_ at he
  rw [map_ofNat,h] at he
  exact he

variable (ιc:AA→+*ℂ)

theorem positioned (ho:2<q):
    ∃(a:GI) (i:AA→+*PadicAlgCl q) (σ:ℂ→+*ℂ_[q]),
      CleanSide T o σ ∧ (∀x,σ (ιc x)=Up q (i x)) ∧
      (∀(g:Γ ℚ_[q]) (x:AA),i (atVertex q a g x)=g (i x)):=by
  obtain ⟨Q,hQ,hc,i,H⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) 1
  let : Countable AA:=mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AA).trans (max_le mk_le_aleph0 le_rfl))
  obtain ⟨σ,hσ⟩:=extend_odd ιc ((Up q).comp i) ιc.injective ((Up q).injective.comp i.injective)
  have hs:‖(q:ℂ_[q])‖<1:=by rw [←map_natCast (Up q),up_norm];exact q_small
  rcases orient o T σ (q_odd ho) hs with h|h
  · exact ⟨1,i,σ,h,hσ,H.lift⟩
  obtain ⟨τ,_,hτ⟩:=AxisPair.Ray.real_at ιc
  refine ⟨τ⁻¹,i.comp τ.toRingHom,σ.comp (starRingEnd ℂ),h,?_,?_⟩
  · intro x
    change σ (conj (ιc x))=Up q (i (τ x))
    rw [←hτ]
    exact hσ _
  intro g x
  change i (τ (atVertex q τ⁻¹ g x))=g (i (τ x))
  have hv : τ * atVertex q τ⁻¹ g = atVertex q 1 g * τ := by
    change τ*(τ⁻¹*resGal (placeMap (vertex q)) g*(τ⁻¹)⁻¹)=
      (1*resGal (placeMap (vertex q)) g*1⁻¹)*τ
    group
  rw [←H.lift,←AlgEquiv.mul_apply, hv,AlgEquiv.mul_apply]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! Fixed-prime compatibility on the genuine old level. The local
Frobenius is supplied first, and one embedding is chosen once. Neither
may depend on the vertical conductor, the varying split layer, nor the
ideal class. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I:Ideal A} {H:AddSubgroup A}


open IsUltrametricDist ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.WeilPairing.FixedOdd ReciprocalSums.DescentCohomology.Tame Return Return.Landing Tate
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
variable [Ring.HasFiniteQuotients A] [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {π:A→+*ZMod N} {χ:Quad ℚ}

theorem fixed_prime (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N) (ho:2<q)
    (hsplit:∀ g : GI, AbsoluteFrob q g → g ∈ cutGroup χ)
    (g:Γ ℚ_[q]) (hcommon:∀{b:GI} {Q:Ideal ZI} {j:AA→+*PadicAlgCl q},
      ReciprocalSums.WeilPairing.FixedOdd.Branch q b Q j → ∀ x:ZI,Ideal.Quotient.mk Q (atVertex q b g • x)=Ideal.Quotient.mk Q x^q):
    ∃a:GI,∃ha:atVertex q a g∈cutGroup χ,
      ∀k:ℕ,0<k→¬q∣k→Hits ιc o k ⟨atVertex q a g,ha⟩ (RingHom.ker T.l):=by
  obtain ⟨a,i,σ,ht,hσ,hi⟩:=positioned o T ιc ho
  obtain ⟨Q,hQ,hc,j,hj⟩:=ReciprocalSums.WeilPairing.FixedOdd.branch (r:=q) a
  letI:=hQ
  letI:=hc
  have hF:AbsoluteFrob q (atVertex q a g):=⟨Q,hQ,hc,hcommon hj⟩
  refine ⟨a,hsplit _ hF,?_⟩
  obtain ⟨L,α,β,h,⟨B⟩⟩:=AxisPair.principal_frame o S hm ιc
  have hp:Odd p:=Nat.odd_iff.mpr (by omega)
  obtain ⟨u,v,hu⟩:=coding ho
  have hs:‖(q:ℂ_[q])‖<1:=by rw [←map_natCast (Up q),up_norm];exact q_small
  intro k hk hn I hI H hH
  obtain ⟨d,hd',he,hz⟩:=march o T σ S hd hm (q_odd ho) ho hs ht hu hk hn hI hH
  let z (l:ℕ):=i (coordJ ιc o (stair T I H l))
  have hpow(l:ℕ):Up q (z l)=σ (invJ o (stair T I H l)):=by
    unfold z
    rw [←hσ,real_j h B hp hχ hk
      (mul_ne_zero (pow_ne_zero l (left_nonzero T)) hI) (stair_full T hH l)]
  have hsp(l:ℕ):Spring q u v (z l) (z (l+1)):=by
    rw [←spring_map (Up q) (up_norm (q:=q)),hpow,hpow]
    exact hz l
  have hper(l:ℕ):z (d+l)=z l:=by
    unfold z coordJ;rw [he]
  have hf:=periodic_frob q_small g.toRingHom (local_isometry g)
    (fun _ hx=>hj.read (hcommon hj) hx) z hsp hd' hper
  unfold z at hf
  rw [stair_zero T hH,show (1:ℕ)=0+1 by rfl,stair_succ,stair_zero T hH,pow_zero,one_mul] at hf
  apply i.injective
  change i (atVertex q a g (coordJ ιc o H))=_
  rw [hi]
  exact hf

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end
