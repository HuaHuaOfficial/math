import ReciprocalSums.Descent.QuadraticForms.Units
import ReciprocalSums.Descent.QuadraticForms.Orders
import ReciprocalSums.Descent.QuadraticForms.Germ
import ReciprocalSums.TateRepresentations.TateFiniteTest

/-! A nonsquare in a number field stays nonsquare at arbitrarily large
finite rational primes. Use an involution and a true odd-power absolute
Frobenius. No ideal-class reciprocity or Hasse principle enters. -/
set_option autoImplicit false
set_option maxHeartbeats 1950000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer NumberField IsDedekindDomain Filter
open ReciprocalSums.Frobenius
open scoped Classical Topology

variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L]

theorem fixed_involution (σ:K ≃ₐ[ℚ] K) (hσ:∀z,σ (σ z)=z) (B:ℕ) :
    ∃p:ℕ,p.Prime ∧ B<p ∧ ∃I:Ideal (𝓞 K),I.IsPrime ∧ (p:𝓞 K)∈I ∧
      ∀x:𝓞 K,x∈I ↔ RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom x ∈ I:=by
  let f:View ℚ K:=IsAlgClosed.lift
  letI : Algebra K AA:=f.toAlgebra
  have : IsScalarTower ℚ K AA:=IsScalarTower.of_algebraMap_eq fun t=>(f.commutes t).symm
  let s:Γ ℚ:=σ.liftNormal AA
  have hs (z:K) : s (f z)=f (σ z):=σ.liftNormal_commutes AA z
  have st (j:ℕ) (z:K) : (s^(2*j+1)) (f z)=f (σ z):=by
    induction j with
    | zero=>simpa using hs z
    | succ j ih=>
      rw [show 2*(j+1)+1=2*j+1+1+1 by omega,pow_succ,pow_succ,AlgEquiv.mul_apply,
        AlgEquiv.mul_apply,hs,hs,hσ,ih]
  have hopen:∀ᶠg:Γ ℚ in 𝓝 1,g∈(hull f).fixingSubgroup:=
    (hull f).fixingSubgroup_isOpen.mem_nhds (hull f).fixingSubgroup.one_mem
  obtain ⟨p,hp,hb,g,j,⟨Q,hQ,hpQ,hq⟩,he,_⟩:=
    TateImage.with_square s B hopen (eventually_true _)
  let r:=RingOfIntegers.mapRingHom f.toRingHom
  let I:=Q.comap r
  let m:=RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  have hm (x:𝓞 K) : r (m x)=g • r x:=by
    apply RingOfIntegers.ext
    have ht:=stab.mp he (x:K)
    rw [AlgEquiv.mul_apply] at ht
    have h0:=congrArg (s^(2*j+1)) ht
    exact ((st j x.val).symm.trans h0.symm).trans ((s^(2*j+1)).apply_symm_apply _)
  have hpI:(p:𝓞 K)∈I:=by
    change r (p:𝓞 K)∈Q
    rw [map_natCast,←Ideal.Quotient.eq_zero_iff_mem,map_natCast]
    exact CharP.cast_eq_zero _ p
  refine ⟨p,hp,hb,I,hQ.comap _,hpI,?_⟩
  intro x
  change r x∈Q ↔ r (m x)∈Q
  rw [hm,←Ideal.Quotient.eq_zero_iff_mem,←Ideal.Quotient.eq_zero_iff_mem,hq,
    pow_eq_zero_iff hp.ne_zero]

theorem fixed_place {p:ℕ} [Fact p.Prime] (σ:K ≃ₐ[ℚ] K) (I:Ideal (𝓞 K))
    (hI:I.IsPrime) (hp:(p:𝓞 K)∈I)
    (he:∀x:𝓞 K,x∈I ↔ RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom x∈I) :
    ∃x:View ℚ_[p] K,spot x=spot (x.comp σ.toAlgHom):=by
  obtain ⟨v,hv⟩:=reaches I hI hp
  let x:=head v
  let y:=x.comp σ.toAlgHom
  let m:=RingOfIntegers.mapRingHom σ.toRingEquiv.toRingHom
  refine ⟨x,branch_injective ?_⟩
  ext a
  have hx:branch (spot x)=I:=by rw [show spot x=v from realized v];exact hv
  have ha:(m a:K)=σ (a:K):=rfl
  have h0:clean x (m a:K) ↔ clean y (a:K):=by
    rw [clean,clean,ha,map_inv₀,map_inv₀];rfl
  have h1:IsUnit (send x (m a)) ↔ IsUnit (send y a):=by
    by_cases hz:(a:K)=0
    · have ha0:a=0:=RingOfIntegers.ext hz
      simp [ha0]
    have hm:(m a:K)≠0:=by rw [ha];exact (map_ne_zero_iff _ σ.injective).mpr hz
    have hu (z:View ℚ_[p] K) (w:𝓞 K) (hw:(w:K)≠0) :
        IsUnit (send z w) ↔ clean z (w:K):=by
      rw [clean_unit z hw]
      exact ⟨fun ⟨u,hu⟩=>⟨u,by rw [hu];rfl⟩,fun ⟨u,hu⟩=>
        ⟨u,IsFractionRing.injective _ (hull z) hu⟩⟩
    rw [hu _ _ hm,hu _ _ hz,h0]
  rw [hx,he,←hx,ideal_at,ideal_at,h1]

theorem detect_extension [Algebra K L] [Algebra.IsQuadraticExtension K L]
    {d:K} {r:L} (hd:¬IsSquare d) (hr:r^2=algebraMap K L d) (B:ℕ) :
    ∃p:ℕ,∃hp:Fact p.Prime,B<p ∧
      ∃v:Place ℚ_[p] K,¬IsSquare (ingress (head v) d):=by
  obtain ⟨σ,hσ⟩:=conjugate hd hr
  let τ:L ≃ₐ[ℚ] L:=σ.restrictScalars ℚ
  have ht (z:L) : τ (τ z)=z:=by
    change σ (σ z)=z
    obtain ⟨a,b,rfl⟩:=coordinates hd hr z
    simp only [Algebra.smul_def,map_add,map_mul,σ.commutes,hσ,map_neg,neg_neg]
  obtain ⟨p,hp,hb,I,hi,hq,he⟩:=fixed_involution τ ht B
  letI : Fact p.Prime:=⟨hp⟩
  obtain ⟨x,hx⟩:=fixed_place τ I hi hq he
  let z:=x.comp τ.toAlgHom
  have hz:lower K z=lower K x:=AlgHom.ext fun a=>congrArg x (σ.commutes a)
  have hzr:z r= -x r:=(congrArg x hσ).trans (map_neg _ _)
  have hn:= (same_pair hd hr (x:=lower K x) (y:=x) rfl hz hzr).mp hx
  let v:=spot (lower K x)
  refine ⟨p,inferInstance,hb,v,?_⟩
  intro hh
  obtain ⟨g,hg⟩:=same.mp (show spot (head v)=spot (lower K x) from realized v)
  obtain ⟨b,hb⟩:=hh
  refine hn ⟨⟨g b.val,mem_turn hg b.property⟩,?_⟩
  apply (hull (lower K x)).val.injective
  rw [map_mul]
  change lower K x d=g b.val*g b.val
  have eq:=congrArg (hull (head v)).val hb
  rw [map_mul] at eq
  change (head v) d=b.val*b.val at eq
  rw [←map_mul,←eq]
  exact (hg d).symm

theorem detect {d:K} (hd:¬IsSquare d) (B:ℕ) :
    ∃p:ℕ,∃hp:Fact p.Prime,B<p ∧
      ∃v:Place ℚ_[p] K,¬IsSquare (ingress (head v) d):=by
  have : Fact (¬IsSquare d):=⟨hd⟩
  let L:=QuadraticAlgebra K d 0
  let r:L:=QuadraticAlgebra.omega
  have hr:r^2=algebraMap K L d:=by
    dsimp only [r,L]
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  have : NumberField L:=NumberField.of_module_finite K L
  exact detect_extension hd hr B

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! Once the detecting window contains the prime divisors of the class
representatives, all subsequently added classes are detected as well.
A new class invisible at a new place has even valuation there, hence
already comes from the original finite group. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar NumberField Filter
open scoped Classical

variable {K:Type} [Field K] [NumberField K] {m n:ℕ}

theorem visible_one (u:Kˣ) : ∀ᶠ n in atTop,link K n (classMap K u)=1 → classMap K u=1:=by
  by_cases he:classMap K u=1
  · exact Eventually.of_forall fun _ _=>he
  obtain ⟨p,hp,_,v,hv⟩:=detect (mt (cls_one u).mpr he) 0
  filter_upwards [eventually_gt_atTop p] with n hn he'
  exact (hv (reach p hn v u he')).elim

theorem visible_old (K:Type) [Field K] [NumberField K] (m:ℕ) :
    ∀ᶠ n in atTop,∀x:shelf K m,link K n x.val=1 → x.val=1:=by
  apply eventually_all.mpr
  rintro ⟨_,⟨u,rfl⟩⟩
  exact visible_one u.val

theorem retain (hm:Divisor.Enough (sites K m)) (x:shelf K n)
    (he:link K n x.val=1) : x.val∈shelf K m:=by
  obtain ⟨u,hu⟩:=x.property
  change classMap K u.val=x.val at hu
  rw [←hu] at he ⊢
  apply (Divisor.represented _ hm u.val).mpr
  intro v hv
  by_cases hv':v∈sites K n
  · have : Fact (base v).Prime:=⟨base_prime v⟩
    obtain ⟨w,hw⟩:=prime_onto (p:=base v) v rfl
    have hz:=even_if_square w u.val (reach (base v) (visits.mp hv') w u.val he)
    rwa [hw] at hz
  rw [u.property v hv']
  exact Even.zero

theorem fully (K:Type) [Field K] [NumberField K] :
    ∀ᶠ n in atTop,Function.Injective ((link K n).comp (shelf K n).subtype):=by
  obtain ⟨m,hm⟩:=(eventually_enough K).exists
  filter_upwards [visible_old K m] with n hn x y hxy
  change link K n x.val=link K n y.val at hxy
  have he:link K n (x/y).val=1:=by
    change link K n (x.val/y.val)=1
    rw [map_div]
    exact div_eq_one.mpr hxy
  exact div_eq_one.mp (Subtype.ext (hn ⟨_,retain hm (x/y) he⟩ he))

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
