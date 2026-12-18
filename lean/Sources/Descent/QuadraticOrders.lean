import ReceiverQuadraticDivisor
import ReceiverQuadraticProduct

/-! Every finite place of the chosen algebraic-closure model gives a
height-one prime, without duplications. Its map on valuations is
normalized with factor exactly one. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open NumberField IsDedekindDomain IsLocalRing FractionalIdeal
open scoped Classical nonZeroDivisors

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]
local notation "L" => ℚ_[p]
local notation "A" => 𝓞 K
abbrev PrimeAt (K:Type) [Field K] [NumberField K]:=HeightOneSpectrum (𝓞 K)

def prime (v:Place L K) : PrimeAt K:=⟨branch v,(maximal v).isPrime,live v⟩
def base (I:PrimeAt K) : ℕ:=Ideal.absNorm (I.asIdeal.under ℤ)

theorem base_prime (I:PrimeAt K) : (base I).Prime:=by
  have : NeZero I.asIdeal:=⟨I.ne_bot⟩
  exact Nat.absNorm_under_prime I.asIdeal

theorem base_mem (I:PrimeAt K) : (base I:A)∈I.asIdeal:=
  Int.absNorm_under_mem _

theorem base_eq (I:PrimeAt K) (h:(p:A)∈I.asIdeal) : base I=p :=by
  rw [←Int.cast_natCast,Int.cast_mem_ideal_iff,Int.natCast_dvd_natCast] at h
  exact (Nat.prime_dvd_prime_iff_eq (base_prime I) (Fact.out : p.Prime)).mp h

theorem prime_base (v:Place L K) : base (prime v)=p:=base_eq _ (p_mem v)

theorem prime_inj : Function.Injective (prime (p:=p) (K:=K)) :=
  fun _ _ h=>branch_injective (congrArg HeightOneSpectrum.asIdeal h)

theorem prime_onto (I:PrimeAt K) (hp:base I=p) : ∃v:Place L K,prime v=I :=by
  obtain ⟨v,hv⟩:=reaches I.asIdeal I.isPrime (show (p:A)∈I.asIdeal by rw [←hp];exact base_mem _)
  exact ⟨v,HeightOneSpectrum.ext hv⟩

def located (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [NumberField K] :
    Place ℚ_[p] K ≃ {I:PrimeAt K//base I=p}:=
  Equiv.ofBijective (fun v=>⟨prime v,prime_base v⟩) ⟨
    fun _ _ h=>prime_inj (congrArg Subtype.val h),
    by rintro ⟨I,h⟩;obtain ⟨v,hv⟩:=prime_onto I h;exact ⟨v,Subtype.ext hv⟩⟩

theorem map_other (v:Place L K) {I:PrimeAt K} (h:I≠prime v) :
    I.asIdeal.map (send (head v))=⊤ :=by
  have hn:¬I.asIdeal≤branch v:=by
    intro hi
    exact h (HeightOneSpectrum.ext (I.isMaximal.eq_of_le (maximal v).ne_top hi))
  obtain ⟨x,hx,hy⟩:=Set.not_subset.mp hn
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (send (head v)) hx)
    (not_not.mp hy)

theorem map_ideal (v:Place L K) (J:Ideal A) (hj:J≠0) :
    J.map (send (head v))=
      maximalIdeal (Integral (head v)) ^ (count K (prime v) J).toNat :=by
  induction J using UniqueFactorizationMonoid.induction_on_prime with
  | h₁=>exact (hj rfl).elim
  | h₂ I hi=>
    rw [Ideal.isUnit_iff.mp hi,Ideal.map_top,←Ideal.one_eq_top (R:=A),
      coeIdeal_eq_one.mpr rfl,count_one,Int.toNat_zero,pow_zero,Ideal.one_eq_top]
  | h₃ J P hJ hP ih=>
    let Q:PrimeAt K:=⟨P,Ideal.isPrime_of_prime hP,hP.ne_zero⟩
    have h0:=count_coeIdeal_nonneg K (prime v) J
    have h1:=count_coeIdeal_nonneg K (prime v) P
    have h2:(count K (prime v) P + count K (prime v) J).toNat =
        (count K (prime v) P).toNat+(count K (prime v) J).toNat:=by omega
    rw [Ideal.map_mul,ih hJ,coeIdeal_mul,count_mul _ _
      (coeIdeal_ne_zero.mpr hP.ne_zero) (coeIdeal_ne_zero.mpr hJ),
      h2,pow_add]
    congr 1
    change Q.asIdeal.map _=_ ^ (count K (prime v) Q.asIdeal).toNat
    rw [count_maximal]
    by_cases h:Q=prime v
    · rw [if_pos h,h,Int.toNat_one,pow_one]
      exact map_branch v
    rw [if_neg h,map_other v h,Int.toNat_zero,pow_zero,Ideal.one_eq_top]

def above (x:View L K) : HeightOneSpectrum (Integral x) := by
  refine ⟨maximalIdeal _,(maximalIdeal.isMaximal _).isPrime,?_⟩
  intro he
  have hp:(p:Integral x)∈maximalIdeal _:=(state x).2.2.1
  rw [he,Ideal.mem_bot] at hp
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast hp)

theorem count_map (v:Place L K) (a:A) (ha:a≠0) :
    count (hull (head v)) (above (head v))
        (spanSingleton (Integral (head v))⁰ (ingress (head v) (a:K)))=
      count K (prime v) (spanSingleton A⁰ (a:K)):=by
  let x:=head v
  let J:=Ideal.span {a}
  have hj:J≠0:=mt Ideal.span_singleton_eq_bot.mp ha
  let b:=count K (prime v) J
  have hb:0≤b:=count_coeIdeal_nonneg _ _ _
  have ht:Ideal.span {send x a}=(above x).asIdeal ^ b.toNat:=by
    have h:=map_ideal v J hj
    simp only [J,Ideal.map_span,Set.image_singleton] at h
    exact h
  change count (hull x) (above x)
    (spanSingleton (Integral x)⁰ (algebraMap (Integral x) (hull x) (send x a)))=
    count K (prime v) (spanSingleton A⁰ (algebraMap A K a))
  rw [←coeIdeal_span_singleton,ht,coeIdeal_pow,count_pow_self,Int.toNat_of_nonneg hb,
    ←coeIdeal_span_singleton]

theorem exact_order (v:Place L K) (a:K) (ha:a≠0) :
    count (hull (head v)) (above (head v))
        (spanSingleton (Integral (head v))⁰ (ingress (head v) a))=
      count K (prime v) (spanSingleton A⁰ a) :=by
  obtain ⟨x,y,hy',h⟩:=IsFractionRing.div_surjective A a
  have hy:y≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hy'
  have he : ∀w:A,w≠0 → algebraMap A K w≠0:=fun w hw=>
    (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hw
  have hx:x≠0:=by intro e; apply ha; rw [←h,e,map_zero,zero_div]
  have hf : ∀w:A,w≠0 → ingress (head v) (algebraMap A K w)≠0:=fun w hw=>
    (map_ne_zero_iff _ (ingress (head v)).injective).mpr (he w hw)
  rw [←h,div_eq_mul_inv,map_mul,map_inv₀,←spanSingleton_mul_spanSingleton,
    ←spanSingleton_mul_spanSingleton]
  rw [count_mul,count_mul,←spanSingleton_inv,←spanSingleton_inv,count_inv,count_inv,
    count_map v x hx,count_map v y hy]
  all_goals
    apply spanSingleton_ne_zero_iff.mpr
    simp [hx,hy,he x hx,he y hy,hf x hx,hf y hy]

#print axioms located
#print axioms map_ideal
#print axioms count_map
#print axioms exact_order
end DotsCurve.Tower.Binary.Fibre
end

/-! Reading valuations by local integrality in the fixed closure. This
also characterizes the prime of an arbitrary embedding, not just the
selected representative of a decomposition group orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraScalar AstraSelmer NumberField IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors

section Fields
variable {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
local notation "f" => algebraMap R K

theorem unit_at (P:HeightOneSpectrum R) {z:K} (hz:z≠0) :
    count K P (spanSingleton R⁰ z)=0 ↔ ∃u:Rˣ,f (u:R)=z:=by
  have hu:spanSingleton R⁰ (1:K)=spanSingleton R⁰ z ↔ ∃u:Rˣ,f (u:R)=z:=by
    rw [spanSingleton_eq_spanSingleton]
    simp only [Units.smul_def,Algebra.smul_def,mul_one]
  rw [←hu,spanSingleton_one]
  constructor
  · intro h
    have he:=finprod_heightOneSpectrum_factorization' (K:=K)
      (spanSingleton_ne_zero_iff.mpr hz : spanSingleton R⁰ z≠0)
    have hall (v:HeightOneSpectrum R) : count K v (spanSingleton R⁰ z)=0:=by
      have hv:v=P:=HeightOneSpectrum.ext ((IsLocalRing.eq_maximalIdeal v.isMaximal).trans
        (IsLocalRing.eq_maximalIdeal P.isMaximal).symm)
      rw [hv,h]
    simpa only [hall,zpow_zero,finprod_one] using he
  · intro h;rw [←h,count_one]
end Fields

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]
local notation "F" => ℚ_[p]

theorem is_unit_iff (v:Place F K) (u:Kˣ) :
    Divisor.ord (prime v) u=0 ↔
      ∃w:(Integral (head v))ˣ,algebraMap (Integral (head v)) (hull (head v))
        (w:Integral (head v))=ingress (head v) (u:K):=by
  rw [Divisor.ord,←exact_order v _ u.ne_zero]
  exact unit_at _ ((map_ne_zero_iff _ (ingress (head v)).injective).mpr u.ne_zero)

theorem even_if_square (v:Place F K) (u:Kˣ) (h:IsSquare (ingress (head v) (u:K))) :
    Even (Divisor.ord (prime v) u):=by
  have he:ingress (head v) (u:K)≠0:=(map_ne_zero_iff _ (ingress (head v)).injective).mpr u.ne_zero
  obtain ⟨z,hz⟩:=h
  rw [hz] at he
  have hn:spanSingleton (Integral (head v))⁰ z≠0:=
    spanSingleton_ne_zero_iff.mpr (left_ne_zero_of_mul he)
  rw [Divisor.ord,←exact_order v _ u.ne_zero,hz,←spanSingleton_mul_spanSingleton,
    count_mul _ _ hn hn]
  exact ⟨_,rfl⟩


theorem lift_integral (x:View F K) (a:K) :
    IsIntegral ℤ_[p] (ingress x a) ↔ IsIntegral ℤ_[p] (x a):=by
  let f:=algebraMap (hull x) (Ω F)
  exact ⟨fun h=>show IsIntegral ℤ_[p] (f (ingress x a)) from h.algebraMap,
    fun h=>IsIntegral.tower_bot f.injective h⟩

theorem orbit_integral {x y:View F K} (he:spot x=spot y) (a:K) :
    IsIntegral ℤ_[p] (x a) ↔ IsIntegral ℤ_[p] (y a):=by
  suffices h:∀x y:View F K,spot x=spot y→IsIntegral ℤ_[p] (x a)→IsIntegral ℤ_[p] (y a) from
    ⟨h x y he,h y x he.symm⟩
  rintro x y he hx
  obtain ⟨g,hg⟩:=same.mp he
  rw [←hg]
  exact hx.map (g.toAlgHom.restrictScalars ℤ_[p])

def clean (x:View F K) (a:K) : Prop:=
  IsIntegral ℤ_[p] (x a) ∧ IsIntegral ℤ_[p] (x (a⁻¹))

theorem clean_congr {x y:View F K} (he:spot x=spot y) (a:K) : clean x a ↔ clean y a:=
  and_congr (orbit_integral he a) (orbit_integral he a⁻¹)

theorem clean_unit (x:View F K) {a:K} (ha:a≠0) :
    clean x a ↔ ∃w:(Integral x)ˣ,
      algebraMap (Integral x) (hull x) (w:Integral x)=ingress x a:=by
  rw [clean,←lift_integral,←lift_integral,map_inv₀]
  let y:=ingress x a
  have hy:y≠0:=(map_ne_zero_iff _ (ingress x).injective).mpr ha
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨⟨⟨y,h1⟩,⟨y⁻¹,h2⟩,Subtype.ext (mul_inv_cancel₀ hy),Subtype.ext (inv_mul_cancel₀ hy)⟩,rfl⟩
  rintro ⟨w,hw⟩
  rw [←hw]
  refine ⟨w.val.property,?_⟩
  have he:((w.val.val)⁻¹:hull x)=(w⁻¹).val.val:=
    inv_eq_of_mul_eq_one_right (congrArg Subtype.val w.val_inv)
  change IsIntegral ℤ_[p] ((w.val.val)⁻¹:hull x)
  rw [he]
  exact (show IsIntegral ℤ_[p] (w⁻¹).val.val from (w⁻¹).val.property)

theorem clean_order (x:View F K) (a:Kˣ) :
    clean x (a:K) ↔ Divisor.ord (prime (spot x)) a=0:=by
  rw [clean_congr (realized (spot x)).symm,clean_unit _ a.ne_zero,is_unit_iff]

theorem ideal_at (x:View F K) (a:𝓞 K) :
    a∈branch (spot x) ↔ ¬IsUnit (send x a):=by
  suffices h:∀y:View F K,IsUnit (send y a) ↔ (a:K)≠0 ∧ clean y (a:K) by
    change (¬IsUnit (send (head (spot x)) a)) ↔ _
    rw [h,h,clean_congr (realized _)]
  intro y
  have hg:Function.Injective (algebraMap (Integral y) (hull y)):=IsFractionRing.injective _ _
  constructor
  · rintro ⟨w,hw⟩
    have he:algebraMap (Integral y) (hull y) w.val=ingress y (a:K):=by rw [hw];rfl
    have ha:(a:K)≠0:=by
      intro h
      rw [h,map_zero] at he
      exact w.ne_zero (hg (he.trans (map_zero _).symm))
    exact ⟨ha,(clean_unit y ha).mpr ⟨w,he⟩⟩
  rintro ⟨ha,he⟩
  obtain ⟨w,hw⟩:=(clean_unit y ha).mp he
  exact ⟨w,hg hw⟩

#print axioms is_unit_iff
#print axioms even_if_square
#print axioms clean_order
#print axioms ideal_at
end DotsCurve.Tower.Binary.Fibre
