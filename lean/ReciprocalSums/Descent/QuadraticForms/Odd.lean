import ReciprocalSums.Descent.QuadraticForms.Detect
import ReciprocalSums.Descent.QuadraticForms.Cover
import ReciprocalSums.Descent.QuadraticForms.Branch
import ReciprocalSums.Descent.QuadraticForms.Pairing
import ReciprocalSums.Descent.QuadraticForms.Orders

/-! At any odd place the two unit lines pair to zero. Reduction to the
rational value (-1,-1) uses only the size of the unit squareclass
group, including ramified extensions. We also transfer zero and even
orders between global elements and local representatives. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer NumberField IsDedekindDomain FractionalIdeal
open scoped Classical nonZeroDivisors

section Fields
variable {R K:Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [CharZero K] [Algebra R K] [IsFractionRing R K]
local notation "f" => algebraMap R K

theorem two_nontriv {X:Type} {a b z:X} (hc:Nat.card X=2) (ha:a≠z) (hb:b≠z) : a=b:=by
  obtain ⟨y,_,hy⟩:=(Nat.card_eq_two_iff' z).mp hc
  exact (hy a ha).trans (hy b hb).symm

theorem equal_odd (hc:Nat.card (Classes K)=4) {u v:Rˣ}
    (hu:¬IsSquare (f (u:R))) (hv:¬IsSquare (f (v:R))) :
    classMap K (Units.map (algebraMap R K).toMonoidHom u)=classMap K (Units.map (algebraMap R K).toMonoidHom v):=by
  let m:=Disc.unitsToSquare R K
  have hm:m.range.index=2:=Disc.valuation_index R K
  have he:=m.range.index_mul_card
  rw [hm,hc] at he
  let t:Rˣ→m.range:=fun x=>⟨m x,x,rfl⟩
  have hn (x:Rˣ) (h:¬IsSquare (f (x:R))) : t x≠1:=
    fun he=>h ((cls_one (Units.map (algebraMap R K).toMonoidHom x)).mp (congrArg Subtype.val he))
  exact congrArg Subtype.val (two_nontriv (by omega) (hn _ hu) (hn _ hv))

theorem unit_zero (hc:Nat.card (Classes K)=4) (hi:IndexTwo K)
    (ho:symbol (-1:K) (-1)=0) (u v:Rˣ) : symbol (f (u:R)) (f (v:R))=0:=by
  let U:=Units.map (algebraMap R K).toMonoidHom
  have hz (w:Rˣ) : f (w:R)≠0:=(U w).ne_zero
  have hw:=norm_rules hi
  by_cases hu:IsSquare (f (u:R))
  · exact zero_iff.mpr (sq_left (hz u) hu _)
  by_cases hv:IsSquare (f (v:R))
  · exact zero_iff.mpr (sq_right _ hv)
  have h1:symbol (f (u:R)) (-1)=0:=by
    rw [hw.flip _ _ (hz u) (by simp)]
    by_cases ht:IsSquare (-1:K)
    · exact zero_iff.mpr (sq_left (by simp) ht _)
    have ht':¬IsSquare (f ((↑(-1:Rˣ)):R)):=by simpa using ht
    have h:=Mass.replace_right hi (-1:Kˣ) (U u) (U (-1)) (equal_odd hc hu ht')
    change symbol (-1:K) (f (u:R))=symbol (-1:K) (f (-1:R)) at h
    rw [h,map_neg,map_one,ho]
  have h2:=hw.diagonal _ (hz u)
  rw [show -f (u:R)=(-1:K)*f (u:R) from (neg_one_mul _).symm,hw.expand _ _ _ (hz u) (by simp) (hz u),h1,zero_add] at h2
  exact (Mass.replace_right hi (U u) (U v) (U u) (equal_odd hc hv hu)).trans h2

end Fields

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]
local notation "F" => ℚ_[p]

theorem minus (ho:p≠2) (L:Type) [Field L] [Algebra F L] : symbol (-1:L) (-1)=0:=by
  have he:symbol (-1:F) (-1)=0:=by
    rw [←on_Qp (by simp) (by simp)]
    exact ReciprocalSums.HilbertSymbols.odd_units ho (by simp) (by simp)
  obtain ⟨a,b,h⟩:=zero_iff.mp he
  exact zero_iff.mpr ⟨algebraMap F L a,algebraMap F L b,by
    simpa only [map_sub,map_pow,map_mul,map_neg,map_one] using congrArg (algebraMap F L) h⟩

theorem odd_price (ho:p≠2) (v:Place F K) (a b:Kˣ)
    (ha:Divisor.ord (prime v) a=0) (hb:Divisor.ord (prime v) b=0) :
    localSign v (a:K) (b:K)=0:=by
  obtain ⟨u,hu⟩:=(is_unit_iff v a).mp ha
  obtain ⟨w,hw⟩:=(is_unit_iff v b).mp hb
  rw [localSign,←hu,←hw]
  exact unit_zero (Branch.odd_count p _ ho) (Branch.local_index p _) (minus ho _) u w

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! Exact isotropy on the finite local product. All terms omitted from
the product vanish separately, using the odd unit pairing at the same
place as the valuation test. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar NumberField Filter Finset
open scoped Classical

variable {K:Type} [Field K] [NumberField K] {n:ℕ}

def inside (K:Type) [Field K] [NumberField K] (n:ℕ) : Subgroup (Stack K n):=
  (shelf K n).map (link K n)

theorem insideRep {t:Stack K n} :
    t∈inside K n ↔ ∃a:Kˣ,a∈Divisor.integral (sites K n) ∧ link K n (classMap K a)=t:=by
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u.val,u.property,rfl⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨_,⟨⟨a,ha⟩,rfl⟩,rfl⟩

theorem place_price (v:Addr K n) (a b:Kˣ) :
    (localForm v).e (link K n (classMap K a) v) (link K n (classMap K b) v)=
      localSign v.2 (a:K) (b:K):=
  Mass.pair_mk (Branch.local_index v.1.val _) (Units.map (ingress (head v.2)).toMonoidHom a)
    (Units.map (ingress (head v.2)).toMonoidHom b)

theorem board_price (a b:Kˣ) :
    (board K n).e (link K n (classMap K a)) (link K n (classMap K b))=
      subtotal n (a:K) (b:K):=by
  have h:(∑p∈primes n,byPrime p (a:K) (b:K))=subtotal n (a:K) (b:K):=by
    apply Finset.sum_subset (filter_subset _ _)
    intro p hp hh
    rw [byPrime,dif_neg (fun h=>hh (mem_filter.mpr ⟨hp,h⟩))]
  rw [←h,←sum_attach]
  change (∑v:Addr K n,(localForm v).e (link K n (classMap K a) v) (link K n (classMap K b) v))=
    ∑q:Lower n,byPrime q.val (a:K) (b:K)
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun q _=>?_
  rw [byPrime_at]
  exact sum_congr rfl fun v _=>place_price ⟨q,v⟩ a b

theorem still (hn:2<n) {a b:Kˣ} (ha:a∈Divisor.integral (sites K n))
    (hb:b∈Divisor.integral (sites K n)) {m:ℕ} (hm:n ≤ m) :
    subtotal n (a:K) (b:K)=subtotal m (a:K) (b:K):=by
  apply sum_subset (range_mono hm)
  intro p _ hp
  have hnp:n≤p:=le_of_not_gt (mt mem_range.mpr hp)
  by_cases h:p.Prime
  · have : Fact p.Prime:=⟨h⟩
    rw [byPrime_at]
    apply sum_eq_zero
    intro v _
    have hv:prime v∉sites K n:=by rw [visits,prime_base];exact not_lt.mpr hnp
    exact odd_price (by omega) v a b (ha _ hv) (hb _ hv)
  rw [byPrime,dif_neg h]

theorem isotropic (hn:2<n) (h:DefectZero K) :
    inside K n≤(board K n).ortho (inside K n):=by
  intro t ht s hs
  obtain ⟨a,ha,rfl⟩:=insideRep.mp ht
  obtain ⟨b,hb,rfl⟩:=insideRep.mp hs
  obtain ⟨m,hm,he⟩:=((eventually_ge_atTop n).and (h a b a.ne_zero b.ne_zero)).exists
  rw [board_price,still hn ha hb hm,he]

theorem perpendicular {a b:Kˣ} (he:∀v:Addr K n,localSign v.2 (a:K) (b:K)=0) :
    link K n (classMap K a)∈(board K n).ortho (weight n (classMap K b)):=by
  apply Mass.Form.perpendicular
  exact fun v=>(place_price v a b).trans (he v)

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! Descending classes across the same window. If y is an S-unit upstairs
and y=c(a+b√d)², then outside S, c a² and c d b² are integral and their
difference is a unit. Hence c has even order. This avoids an auxiliary
unramified-extension assumption or a discriminant bound. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer NumberField Divisor
open scoped Classical

variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L]
    {p n:ℕ} [Fact p.Prime]

theorem exterior (a:Kˣ) : a∈integral (sites K n) ↔
    ∀q:ℕ,∀ [hq₁:Fact q.Prime],n≤q→∀x:View ℚ_[q] K,clean x (a:K):=by
  constructor
  · intro ha q _ hq x
    rw [clean_order]
    apply ha
    rw [visits,prime_base]
    exact not_lt.mpr hq
  intro h v hv
  have : Fact (base v).Prime:=⟨base_prime v⟩
  obtain ⟨w,hw⟩:=prime_onto (p:=base v) v rfl
  rw [visits,not_lt] at hv
  have he:=(clean_order (head w) a).mp (h (base v) hv _)
  rwa [realized,hw] at he

theorem clean_or (x:View ℚ_[p] K) (a b:K)
    (ha:IsIntegral ℤ_[p] (x a)) (hb:IsIntegral ℤ_[p] (x b))
    (hne:a-b≠0) (hc:clean x (a-b)) :
    (a≠0 ∧ clean x a) ∨ (b≠0 ∧ clean x b):=by
  let f:=algebraMap (Integral x) (hull x)
  have hi:Function.Injective f:=IsFractionRing.injective _ _
  let A:Integral x:=⟨ingress x a,(lift_integral x a).mpr ha⟩
  let B:Integral x:=⟨ingress x b,(lift_integral x b).mpr hb⟩
  obtain ⟨u,hu⟩:=(clean_unit x hne).mp hc
  have hs:IsUnit (A+ -B):=by
    refine ⟨u,hi ?_⟩
    rw [show f u.val=ingress x (a-b) from hu,map_sub,sub_eq_add_neg]
    rfl
  have go (c:K) (Y:Integral x) (hy:f Y=ingress x c) (hy':IsUnit Y) : c≠0 ∧ clean x c:=by
    have hc:c≠0:=by
      intro he
      rw [he,map_zero] at hy
      exact hy'.ne_zero (hi (hy.trans (map_zero _).symm))
    obtain ⟨w,rfl⟩:=hy'
    exact ⟨hc,(clean_unit x hc).mpr ⟨w,hy⟩⟩
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hs).imp (go _ A rfl)
    (fun h=>go _ B rfl ((IsUnit.neg_iff _).mp h))

theorem even_of_clean (x:View ℚ_[p] K) (c:Kˣ) (a:K)
    (h:(c:K)*a^2≠0 ∧ clean x ((c:K)*a^2)) :
    Even (ord (prime (spot x)) c):=by
  have ha:a≠0:=by intro he;apply h.1;rw [he,zero_pow (by decide : 2≠0),mul_zero]
  let t:=Units.mk0 a ha
  have hz:ord (prime (spot x)) (c*t^2)=0:=by
    apply (clean_order x _).mp
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact h.2
  rw [ord_mul,ord_sq] at hz
  exact ⟨-ord (prime (spot x)) t, by omega⟩

variable [Algebra K L] [Algebra.IsQuadraticExtension K L] {d:Kˣ} {r:L}
local notation "ι" => algebraMap K L

theorem norm_inside (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K)) (u:Lˣ)
    (hu:u∈integral (sites L n)) :
    Units.map (Algebra.norm K) u∈integral (sites K n):=by
  apply (exterior _).mpr
  intro q _ hq x
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  obtain ⟨y,hy⟩:=extension (L:=L) x
  obtain ⟨z,hz,he⟩:=second hd hr y
  have uy:=(exterior u).mp hu q hq y
  have uz:=(exterior u).mp hu q hq z
  change clean x (Algebra.norm K (u:L))
  unfold clean
  rw [map_inv₀,←crossed hd hr hy (hz.trans hy) he,mul_inv]
  exact ⟨uy.1.mul uz.1,(by simpa only [map_inv₀] using uy.2.mul uz.2)⟩

theorem return_even (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K))
    (h₂:Units.mk0 (2:K) two_ne_zero∈integral (sites K n))
    (hd':d∈integral (sites K n)) (u:Lˣ) (hu:u∈integral (sites L n)) (c:Kˣ)
    (a b:K) (he:(u:L)=ι (c:K)*(ι a+b • r)^2)
    (hq:n≤p) (x:View ℚ_[p] K) :
    Even (ord (prime (spot x)) c):=by
  let A:K:=(c:K)*a^2
  let B:K:=(c:K)*(d:K)*b^2
  have hN:Algebra.norm K (u:L)=(A-B)^2:=by
    rw [he,map_mul,map_pow,Algebra.norm_algebraMap,Algebra.IsQuadraticExtension.finrank_eq_two,
      mix,(root_form hd hr).1,(root_form hd hr).2]
    dsimp [A,B]
    ring
  have ht:A-B≠0:=by
    intro hz
    have h:=hN.trans (congrArg (fun a:K=>a^2) hz)
    exact (Units.map (Algebra.norm K) u).ne_zero (h.trans (zero_pow (by decide : 2≠0)))
  let t:=Units.mk0 (A-B) ht
  have htu:t∈integral (sites K n):=by
    have hj:=norm_inside hd hr u hu
    have eq:Units.map (Algebra.norm K) u=t^2:=
      Units.ext (hN.trans (Units.val_pow_eq_pow_val t 2).symm)
    rw [eq] at hj
    intro v hv
    have hz:=hj v hv
    rw [ord_sq] at hz
    omega
  have hs:clean x (A-B):=(exterior t).mp htu p hq x
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  obtain ⟨y,hy⟩:=extension (L:=L) x
  obtain ⟨z,hz,hz'⟩:=second hd hr y
  have uy:=(exterior u).mp hu p hq y
  have uz:=(exterior u).mp hu p hq z
  have hsum:y u+z u=x (2*(A+B)):=by
    rw [he]
    dsimp only [A,B]
    simp only [Algebra.smul_def,map_add,map_mul,map_pow,←lower_apply,hz,hy,hz',map_ofNat]
    linear_combination 2*x (c:K)*(x b)^2*lower_square hr hy
  have hhalf:IsIntegral ℤ_[p] (x ((2:K)⁻¹)):=((exterior _).mp h₂ p hq x).2
  have hplus:IsIntegral ℤ_[p] (x (A+B)):=by
    have hp:=hhalf.mul (uy.1.add uz.1)
    rwa [hsum,←map_mul,inv_mul_cancel_left₀ two_ne_zero] at hp
  have ha:IsIntegral ℤ_[p] (x A):=by
    have hh:=hhalf.mul (hplus.add hs.1)
    rwa [←map_add,←map_mul,show A+B+(A-B)=2*A by ring,inv_mul_cancel_left₀ two_ne_zero] at hh
  have hb:IsIntegral ℤ_[p] (x B):=by
    have hh:=hhalf.mul (hplus.sub hs.1)
    rwa [←map_sub,←map_mul,show A+B-(A-B)=2*B by ring,inv_mul_cancel_left₀ two_ne_zero] at hh
  rcases clean_or x A B ha hb ht hs with h|h
  · exact even_of_clean x c a h
  have hh:=even_of_clean x (c*d) b h
  have hz:=hd' (prime (spot x)) (by rw [visits,prime_base]; exact not_lt.mpr hq)
  rwa [ord_mul,hz,add_zero] at hh

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
