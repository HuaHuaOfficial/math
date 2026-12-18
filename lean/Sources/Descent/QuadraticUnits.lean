import ReceiverQuadraticOrders
import ReceiverQuadraticDivisor
import ReceiverQuadraticIndex

/-! S-unit squareclasses: an exact count with no class number or
S-principality hypothesis. Even order outside an adequate S suffices
for membership. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace DotsCurve.Tower.Binary.Divisor
open NumberField IsDedekindDomain AstraScalar Module
open scoped Classical

variable {K:Type} [Field K] [NumberField K]
local notation "A" => 𝓞 K
local notation "V" => HeightOneSpectrum (𝓞 K)
variable (S:Finset (HeightOneSpectrum (𝓞 K)))

def integral : Subgroup Kˣ where
  carrier:={x | ∀v∉S,ord v x=0}
  one_mem':=fun v _=>ord_one v
  mul_mem':=by
    intro x y hx hy v hv
    rw [ord_mul,hx v hv,hy v hv,add_zero]
  inv_mem':=by
    intro x hx v hv
    rw [ord_inv,hx v hv,neg_zero]

def tuple : integral S →* Multiplicative (S→ℤ) where
  toFun x:=Multiplicative.ofAdd fun v=>ord v.1 x.val
  map_one':=by apply Multiplicative.toAdd.injective;exact funext fun v=>ord_one v.val
  map_mul' x y:=by
    apply Multiplicative.toAdd.injective
    exact funext fun v=>ord_mul v.val x.val y.val

def includeU : Aˣ →* integral S:=
  (Units.map (algebraMap A K).toMonoidHom).codRestrict (integral S)
    (fun x v _=>(ord_all _).mpr ⟨x,rfl⟩ v)

theorem kernel : (includeU S).range=(tuple S).ker:=by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨u,rfl⟩
    apply Multiplicative.toAdd.injective
    exact funext fun v=>(ord_all ((includeU S u).val)).mpr ⟨u,rfl⟩ v.1
  · intro h
    have h0 (v:V) : ord v x.val=0 := by
      by_cases hv:v∈S
      · exact congrFun (congrArg Multiplicative.toAdd h) ⟨v,hv⟩
      exact x.property v hv
    obtain ⟨u,hu⟩:=(ord_all _).mp h0
    exact ⟨u,Subtype.ext (Units.ext hu)⟩

theorem tuple_index : (tuple S).range.index≠0:=by
  let c:=Nat.card (ClassGroup A)
  have hp:Lattice.powers (Multiplicative (S→ℤ)) c ≤ (tuple S).range:=by
    rintro _ ⟨f,rfl⟩
    let h:V→ℤ:=fun v=>if hv:v∈S then f.toAdd ⟨v,hv⟩ else 0
    obtain ⟨x,hx⟩:=prescribe_multiple h (by
      filter_upwards [S.eventually_cofinite_notMem] with v hv
      simp only [h,dite_eq_right hv])
    have hy:x∈integral S:=by
      intro v hv
      rw [hx,show h v=0 from dite_eq_right hv,mul_zero]
    refine ⟨⟨x,hy⟩,Multiplicative.toAdd.injective ?_⟩
    funext v
    change ord v.1 x=(c • f.toAdd) v
    rw [hx,Pi.smul_apply,nsmul_eq_mul]
    simp only [c,h,dite_eq_left v.property]
  intro hz
  have hzero:=Subgroup.index_dvd_of_le hp
  rw [hz,zero_dvd_iff,Lattice.index] at hzero
  exact (pow_ne_zero _ (Nat.card_pos (α:=ClassGroup A)).ne') hzero

theorem size_units :
    Lattice.size (integral S)=2^(Fintype.card (InfinitePlace K)+S.card):=by
  have hi:Function.Injective (includeU S):=by
    intro x y he
    exact Units.ext ((IsFractionRing.injective A K) (congrArg
      (fun z:integral S=>(z.val:K)) he))
  have hr:finrank ℤ (Additive (Multiplicative (S→ℤ)))=S.card:=by
    change finrank ℤ (S→ℤ)=S.card
    simp
  rw [Lattice.exact_size (includeU S) (tuple S) hi (kernel S) (tuple_index S),
    Lattice.units,hr,pow_add]

def slice : integral S →* Classes K:=(classMap K).comp (integral S).subtype

theorem slice_kernel : (slice S).ker=Lattice.powers (integral S) 2:=by
  ext x
  change classMap K x.val=1 ↔ _
  rw [classMap,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨y,hy⟩
    have he:y^2=x.val:=hy
    have hu:y∈integral S:=by
      intro v hv
      have ht:=x.property v hv
      rw [←he,ord_sq] at ht
      omega
    exact ⟨⟨y,hu⟩,Subtype.ext he⟩
  · rintro ⟨y,rfl⟩;exact ⟨y.val,rfl⟩

theorem size_slice :
    Nat.card (slice S).range=2^(Fintype.card (InfinitePlace K)+S.card):=by
  rw [←Subgroup.index_ker,slice_kernel]
  exact size_units S

theorem represented (h:Enough S) (x:Kˣ) :
    classMap K x ∈ (slice S).range ↔ ∀v∉S,Even (ord v x):=by
  constructor
  · rintro ⟨y,hy⟩ v hv
    have he:classMap K (y.val*x)=1:=by
      rw [map_mul,show classMap K y.val=classMap K x from hy,←map_mul,cls_one]
      exact ⟨(x:K),rfl⟩
    rw [classMap,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at he
    obtain ⟨z,hz⟩:=he
    have he:=congrArg (ord v) (show z^2=y.val*x from hz)
    rw [ord_sq,ord_mul,y.property v hv,zero_add,two_mul] at he
    exact ⟨_,he.symm⟩
  intro hx
  obtain ⟨y,hy⟩:=h.half x hx
  have hu:classMap K (y^2)=1:=(cls_one _).mpr ⟨(y:K),by rw [Units.val_pow_eq_pow_val,sq]⟩
  refine ⟨⟨x*y^2,hy⟩,?_⟩
  exact (map_mul (classMap K) x (y^2)).trans ((congrArg (fun z:Classes K=>classMap K x*z) hu).trans (mul_one (classMap K x)))

#print axioms tuple_index
#print axioms size_units
#print axioms size_slice
#print axioms represented
end DotsCurve.Tower.Binary.Divisor
end

/-! One finite set of places in each number field: all orbits over
rational primes below n. This lets us enlarge all fields together and
avoid counting an ideal twice. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraScalar NumberField Finset Filter
open scoped Classical

abbrev primes (n:ℕ) := (Finset.range n).filter Nat.Prime
abbrev Lower (n:ℕ) := ↥(primes n)
instance factBelow {n:ℕ} (p:Lower n) : Fact p.val.Prime :=
  ⟨(Finset.mem_filter.mp p.property).2⟩

abbrev Addr (K:Type) [Field K] [NumberField K] (n:ℕ) :=
  (Σ q:Lower n,Place ℚ_[q.val] K)


variable {K:Type} [Field K] [NumberField K] {n p:ℕ}
def key (j:Addr K n) : PrimeAt K:=prime j.2

theorem key_inj : Function.Injective (key (K:=K) (n:=n)) :=by
  rintro ⟨q,v⟩ ⟨r,w⟩ h
  have he:q=r:=Subtype.ext ((prime_base v).symm.trans ((congrArg base h).trans (prime_base w)))
  subst r
  exact congrArg (Sigma.mk q) (prime_inj h)

def sites (K:Type) [Field K] [NumberField K] (n:ℕ) : Finset (PrimeAt K) :=
  univ.image (key (K:=K) (n:=n))

theorem sites_size : (sites K n).card=Fintype.card (Addr K n):=by
  rw [sites,card_image_of_injective _ key_inj,card_univ]

theorem visits {v:PrimeAt K} : v∈sites K n ↔ base v<n:=by
  rw [sites,mem_image]
  constructor
  · rintro ⟨⟨q,i⟩,_,rfl⟩
    change base (prime i)<n
    rw [prime_base]
    exact mem_range.mp (mem_filter.mp q.property).1
  intro h
  let q:Lower n:=⟨base v,mem_filter.mpr ⟨mem_range.mpr h,base_prime v⟩⟩
  letI : Fact q.val.Prime:=factBelow q
  obtain ⟨w,hw⟩:=prime_onto (p:=q.val) v rfl
  exact ⟨⟨q,w⟩,mem_univ _,hw⟩

theorem grow {m:ℕ} (h:m≤n) : sites K m ⊆ sites K n :=
  fun _ hz=>visits.mpr (lt_of_lt_of_le (visits.mp hz) h)

theorem covers (S:Finset (PrimeAt K)) : ∀ᶠ n:ℕ in atTop,S ⊆ sites K n:=by
  obtain ⟨n,hn⟩:=exists_nat_subset_range (S.image base)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact fun v hv=>visits.mpr (lt_of_lt_of_le (mem_range.mp (hn (mem_image_of_mem base hv))) hm)

theorem eventually_enough (K:Type) [Field K] [NumberField K] :
    ∀ᶠn in atTop,Divisor.Enough (sites K n):=by
  obtain ⟨S,hS⟩:=Divisor.enough K
  exact (covers S).mono fun _ h=>hS.mono h

theorem eventually_integral (x:Kˣ) :
    ∀ᶠn in atTop,x∈Divisor.integral (sites K n):=by
  have h:=eventually_cofinite.mp (Divisor.ord_finite x)
  filter_upwards [covers h.toFinset] with n hn
  intro v hv
  by_contra he
  exact hv (hn (h.mem_toFinset.mpr he))

abbrev shelf (K:Type) [Field K] [NumberField K] (n:ℕ) :=
  (Divisor.slice (sites K n)).range

theorem volume (K:Type) [Field K] [NumberField K] (n:ℕ) :
    Nat.card (shelf K n)=2^(Fintype.card (InfinitePlace K)+Fintype.card (Addr K n)):=by
  rw [←sites_size]
  exact Divisor.size_slice _

instance finite_shelf (K:Type) [Field K] [NumberField K] (n:ℕ) : Finite (shelf K n):=
  Nat.finite_of_card_ne_zero (by rw [volume];exact pow_ne_zero _ (by decide))

abbrev Stack (K:Type) [Field K] [NumberField K] (n:ℕ) :=
  (∀v:Addr K n,Classes (hull (head v.2)))

def link (K:Type) [Field K] [NumberField K] (n:ℕ) : Classes K→*Stack K n :=
  MonoidHom.pi fun v=>classPush (ingress (head v.2))

theorem linked (x:Kˣ) (v:Addr K n) :
    link K n (classMap K x) v=classMap (hull (head v.2))
      (Units.map (ingress (head v.2)).toMonoidHom x):=rfl

theorem reach (p:ℕ) [Fact p.Prime] (hp:p<n) (v:Place ℚ_[p] K) (x:Kˣ)
    (he:link K n (classMap K x)=1) : IsSquare (ingress (head v) (x:K)):=by
  let q:Lower n:=⟨p,mem_filter.mpr ⟨mem_range.mpr hp,Fact.out⟩⟩
  let a:Addr K n:=⟨q,v⟩
  exact (cls_one (Units.map (ingress (head v)).toMonoidHom x)).mp (congrFun he a)

#print axioms visits
#print axioms eventually_enough
#print axioms volume
#print axioms reach
end DotsCurve.Tower.Binary.Fibre
