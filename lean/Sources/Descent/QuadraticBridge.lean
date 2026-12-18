import ReceiverQuadraticOdd

/-! The window computation has no local-global input: the overlap is
visible upstairs, and the kernel estimate follows by returning an actual
S-unit of square norm. -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraScalar AstraSelmer NumberField Divisor
open scoped Classical

variable {K L F:Type} [Field K] [Field L] [Field F] [NumberField K] [NumberField L]
    [CharZero F] {n:ℕ}

abbrev Faith (K:Type) [Field K] [NumberField K] (n:ℕ) :=
  Function.Injective ((link K n).comp (shelf K n).subtype)

theorem faith_at (h:Faith K n) {a b:Classes K} (ha:a∈shelf K n)
    (hb:b∈shelf K n) (he:link K n a=link K n b) : a=b:=
  congrArg Subtype.val (show (⟨a,ha⟩:shelf K n)=⟨b,hb⟩ from h he)

theorem onShelf {a:Kˣ} (h:a∈integral (sites K n)) :
    classMap K a∈shelf K n:=⟨⟨a,h⟩,rfl⟩

theorem inside_card (h:Faith K n) : Nat.card (inside K n)=Nat.card (shelf K n):=by
  let f:shelf K n→inside K n:=fun x=>⟨link K n x.val, x.val,x.property,rfl⟩
  have hi:Function.Injective f:=fun x y he=>h (show link K n x.val=link K n y.val from congrArg Subtype.val he)
  have hs:Function.Surjective f:=by
    rintro ⟨_,u,hu,rfl⟩
    exact ⟨⟨u,hu⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)).symm

variable [Algebra K L]
local notation "ι" => algebraMap K L

theorem extends_square {x:View F K} (y:View F L) (h:spot x=spot (lower K y))
    (a:K) (ha:IsSquare (ingress x a)) : IsSquare (ingress y (ι a)):=by
  obtain ⟨g,hg⟩:=same.mp h
  obtain ⟨u,hu⟩:=ha
  refine ⟨⟨g u.val,(lower_le (K:=K) (y:=y) rfl) (mem_turn hg u.property)⟩,?_⟩
  apply (hull y).val.injective
  rw [map_mul]
  change lower K y a=g u.val*g u.val
  have he:=congrArg (hull x).val hu
  rw [map_mul] at he
  change x a=u.val*u.val at he
  rw [←map_mul,←he]
  exact (hg a).symm

theorem climbs (a:Kˣ) (ha:a∈integral (sites K n)) :
    Units.map (algebraMap K L).toMonoidHom a∈integral (sites L n):=by
  apply (exterior _).mpr
  intro p _ hp x
  have h:=(exterior a).mp ha p hp (lower K x)
  unfold clean at h
  rw [map_inv₀] at h
  unfold clean
  rw [map_inv₀]
  exact h

variable [Algebra.IsQuadraticExtension K L] {d:Kˣ} {r:L}

theorem linked_above (hr:r^2=ι (d:K)) (a:Kˣ)
    (h:link K n (classMap K a)∈weight n (classMap K d)) :
    link L n (classMap L (Units.map (algebraMap K L).toMonoidHom a))=1:=by
  have hm:∀v:Addr K n,link K n (classMap K a) v=1 ∨
      link K n (classMap K a) v=link K n (classMap K d) v:=
    (Mass.Form.member _).mp h
  funext j
  let y:=head j.2
  let v:Addr K n:=⟨j.1,spot (lower K y)⟩
  have go (z:Kˣ) (he:link K n (classMap K z) v=1) :
      link L n (classMap L (Units.map (algebraMap K L).toMonoidHom z)) j=1:=by
    rw [linked,cls_one]
    rw [linked,cls_one] at he
    exact extends_square y (realized (spot (lower K y))) (z:K) he
  rcases hm v with he|he
  · exact go a he
  have hz:=go (a*d) (by rw [map_mul,map_mul,Pi.mul_apply,he,two_at])
  have hd:link L n (classMap L (Units.map (algebraMap K L).toMonoidHom d)) j=1:=by
    rw [linked,cls_one]
    refine ⟨ingress y r,?_⟩
    change ingress y (ι (d:K))=_
    rw [←hr,map_pow,sq]
  rw [map_mul,map_mul,map_mul,Pi.mul_apply,hd] at hz
  exact (mul_one (link L n (classMap L (Units.map (algebraMap K L).toMonoidHom a)) j)).symm.trans hz

theorem overlap (hn:2<n) (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K)) (hf:Faith L n) :
    Nat.card (inside K n⊓weight n (classMap K d):Subgroup (Stack K n))≤2:=by
  have :=finite_stack K hn
  let t:=link K n (classMap K d)
  have hh:t*t=1:=(map_mul (link K n) _ _).symm.trans
    ((congrArg (link K n) (local_sq (classMap K d))).trans (map_one _))
  suffices h:(inside K n⊓weight n (classMap K d):Subgroup (Stack K n))≤
      Mass.Form.line t hh by
    refine (Subgroup.card_le_of_le h).trans ?_
    rw [Mass.Form.line_size];split <;> decide
  intro y hy
  obtain ⟨a,ha,rfl⟩:=insideRep.mp hy.1
  have hx:=faith_at hf (onShelf (climbs (L:=L) a ha)) (one_mem _)
    ((linked_above hr a hy.2).trans (map_one _).symm)
  have he:= (square_image_iff hd hr (a:K)).mp ((cls_one _).mp hx)
  rcases he with e|e
  · exact Or.inl (by rw [(cls_one _).mpr e,map_one])
  exact Or.inr (congrArg (link K n) ((cls_eq a d).mpr e))

def spread (K L:Type) [Field K] [Field L] [NumberField K] [Algebra K L] (n:ℕ) :
    shelf K n→*Classes L :=(classPush (algebraMap K L)).comp (shelf K n).subtype

def localNorm (K L:Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (n:ℕ) : shelf L n→*Stack K n:=
  (link K n).comp ((descend K L).comp (shelf L n).subtype)

theorem pay (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K))
    (hd':d∈integral (sites K n)) :
    2*Nat.card (spread K L n).range≤Nat.card (shelf K n):=by
  have h:(classMap K d)≠1:=fun hh=>hd ((cls_one d).mp hh)
  let t:shelf K n:=⟨classMap K d,onShelf hd'⟩
  have he:t∈(spread K L n).ker:=by
    change classPush ι (classMap K d)=1
    rw [classPush_mk,cls_one]
    exact ⟨r,hr.symm.trans (sq r)⟩
  have hi:Function.Injective (fun x:Bool=>if x then (⟨t,he⟩:(spread K L n).ker) else 1):=by
    have ht:(⟨t,he⟩:(spread K L n).ker)≠1:=
      fun hh=>h (congrArg (fun x:(spread K L n).ker=>x.val.val) hh)
    intro x y
    cases x <;> cases y <;> simp [ht,Ne.symm ht]
  have hb:2≤Nat.card (spread K L n).ker:=by simpa using Nat.card_le_card_of_injective _ hi
  exact (Nat.mul_le_mul_right _ hb).trans_eq (Subgroup.card_ker_mul_card_range _)

theorem kernel_upper (hf:Faith K n) (hen:Enough (sites K n))
    (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K))
    (h₂:Units.mk0 (2:K) two_ne_zero∈integral (sites K n))
    (hd':d∈integral (sites K n)) :
    2*Nat.card (localNorm K L n).ker≤Nat.card (inside K n):=by
  rw [inside_card hf]
  suffices h:∀x:(localNorm K L n).ker,x.val.val∈(spread K L n).range by
    let f:(localNorm K L n).ker→(spread K L n).range:=fun x=>⟨_,h x⟩
    have hi:Function.Injective f:=by
      intro x y hx
      exact Subtype.ext (Subtype.ext (congrArg (fun z:(spread K L n).range=>z.val) hx))
    have : Finite (spread K L n).range:=Finite.of_surjective _ (spread K L n).rangeRestrict_surjective
    exact (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective _ hi)).trans (pay hd hr hd')
  intro x
  obtain ⟨u,hu⟩:=x.val.property
  change classMap L u.val=x.val.val at hu
  have he:link K n (classMap K (Units.map (Algebra.norm K) u.val))=1:=by
    rw [←descend_mk,hu]
    exact x.property
  have hs:=(cls_one _).mp (faith_at hf (onShelf (norm_inside hd hr _ u.property))
    (one_mem _) (he.trans (map_one _).symm))
  obtain ⟨c,y,hc⟩:=square_norm_iff.mp (show IsSquare (Algebra.norm K (u.val:L)) from hs)
  have h0:c≠0:=by intro h;apply u.val.ne_zero;rw [hc,h,map_zero,zero_mul]
  let t:=Units.mk0 c h0
  have ht:classMap K t∈shelf K n:=by
    apply (represented _ hen t).mpr
    intro v hv
    rw [visits,not_lt] at hv
    have : Fact (base v).Prime:=⟨base_prime v⟩
    obtain ⟨w,hw⟩:=prime_onto (p:=base v) v rfl
    obtain ⟨a,b,hab⟩:=coordinates hd hr y
    have he:=return_even hd hr h₂ hd' u.val u.property t a b (by rw [←hab];exact hc) hv (head w)
    rwa [realized,hw] at he
  refine ⟨⟨_,ht⟩,?_⟩
  change classPush ι (classMap K t)=x.val.val
  rw [←hu,classPush_mk,cls_eq]
  change IsSquare (ι c*(u.val:L))
  exact ⟨ι c*y,by rw [hc];ring⟩

#print axioms inside_card
#print axioms linked_above
#print axioms overlap
#print axioms pay
#print axioms kernel_upper
end DotsCurve.Tower.Binary.Fibre
end

/-! Single-exception binary Hasse principle for a totally imaginary
field carrying the finite-symbol product formula. The latter is built
from rational reciprocity by 'imaginary' and 'tower'. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraScalar AstraSelmer NumberField Divisor Filter Finset
open scoped Classical

variable {K L:Type} [Field K] [Field L] [NumberField K] [NumberField L] {n:ℕ}

theorem legal (a b:Kˣ) (h:BinaryNorm (a:K) (b:K))
    (p:ℕ) [Fact p.Prime] (v:Place ℚ_[p] K) :
    localSign v (b:K) (a:K)=0:=by
  obtain ⟨u,w,he⟩:=swap b.ne_zero h
  let f:=ingress (head v)
  exact zero_iff.mpr ⟨f u,f w,by
    simpa only [map_sub,map_mul,map_pow] using congrArg f he⟩

section
variable [Algebra K L] [Algebra.IsQuadraticExtension K L] {d:Kˣ} {r:L}
local notation "ι" => algebraMap K L

theorem exact_norm [IsTotallyComplex L] (hn:2<n) (hf:Faith K n) (hg:Faith L n)
    (hen:Enough (sites K n)) (h:DefectZero K)
    (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K))
    (h₂:Units.mk0 (2:K) two_ne_zero∈integral (sites K n))
    (hd':d∈integral (sites K n)) :
    (localNorm K L n).range=(board K n).ortho (inside K n⊔weight n (classMap K d)):=by
  have :=finite_stack K hn
  refine (board K n).image _ _ _ (isotropic hn h) ?_ ?_
    (window_size hd hr hn) (kernel_upper hf hen hd hr h₂ hd') (overlap hn hd hr hg)
  · rintro _ ⟨⟨_,u,rfl⟩,rfl⟩
    exact insideRep.mpr ⟨_,norm_inside hd hr u.val u.property,rfl⟩
  rintro _ ⟨⟨_,u,rfl⟩,rfl⟩
  let b:=Units.map (Algebra.norm K) u.val
  have he:BinaryNorm (d:K) (b:K):=(binary_iff hd hr _).mpr ⟨u.val,rfl⟩
  exact perpendicular (a:=b) (b:=d) fun v=>legal d b he v.1.val v.2

theorem full_norm [IsTotallyComplex L] (hd:¬IsSquare (d:K)) (hr:r^2=ι (d:K))
    (h:DefectZero K) (b:Kˣ)
    (he:∀p:ℕ,∀ [hp₁:Fact p.Prime],∀v:Place ℚ_[p] K,localSign v (b:K) (d:K)=0) :
    BinaryNorm (d:K) (b:K):=by
  obtain ⟨n,hn,hf,hg,hen,h₂,hd',hb⟩:=((eventually_gt_atTop (2:ℕ)).and
    ((fully K).and ((fully L).and ((eventually_enough K).and
      ((eventually_integral (Units.mk0 (2:K) two_ne_zero)).and
        ((eventually_integral d).and (eventually_integral b))))))).exists
  have hy:link K n (classMap K b)∈(localNorm K L n).range:=by
    rw [exact_norm hn hf hg hen h hd hr h₂ hd',Mass.Form.sup]
    refine ⟨isotropic hn h (insideRep.mpr ⟨b,hb,rfl⟩),perpendicular ?_⟩
    exact fun v=>he v.1.val v.2
  obtain ⟨x,hx⟩:=hy
  apply (in_range hd hr b).mp
  refine ⟨x.val,faith_at hf ?_ (onShelf hb) hx⟩
  obtain ⟨u,hu⟩:=x.property
  change classMap L u.val=x.val at hu
  rw [←hu,descend_mk]
  exact onShelf (norm_inside hd hr _ u.property)

end

variable [IsTotallyComplex K] {a b:K}

theorem hasse_all (h:DefectZero K) (ha:a≠0) (hb:b≠0)
    (he:∀p:ℕ,∀ [hp₁:Fact p.Prime],∀v:Place ℚ_[p] K,BinaryNorm (ingress (head v) a)
      (ingress (head v) b)) : BinaryNorm a b:=by
  by_cases hs:IsSquare a
  · exact sq_left ha hs b
  have : Fact (¬IsSquare a):=⟨hs⟩
  let L:=QuadraticAlgebra K a 0
  have : NumberField L:=NumberField.of_module_finite K L
  have : IsTotallyComplex L:=isTotallyComplex_of_algebra K L
  let r:L:=QuadraticAlgebra.omega
  have hr:r^2=algebraMap K L a:=by
    dsimp only [r,L]
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  apply full_norm (d:=Units.mk0 a ha) hs hr h (Units.mk0 b hb)
  intro p _ v
  exact zero_iff.mpr (swap ((map_ne_zero_iff _ (ingress (head v)).injective).mpr hb) (he p v))

omit [IsTotallyComplex K] in
theorem recover (h:DefectZero K) (ha:a≠0) (hb:b≠0)
    (w:Place ℚ_[2] K)
    (ho:∀p:ℕ,∀ [hp₁:Fact p.Prime],p≠2→∀v:Place ℚ_[p] K,localSign v a b=0)
    (ht:∀v:Place ℚ_[2] K,v≠w→localSign v a b=0) : localSign w a b=0:=by
  obtain ⟨n,hn,hs⟩:=((eventually_gt_atTop (2:ℕ)).and (h a b ha hb)).exists
  unfold subtotal at hs
  rw [Finset.sum_eq_single_of_mem 2 (mem_range.mpr hn),byPrime_at,price,
    Finset.sum_eq_single_of_mem w (mem_univ _) (fun v _ hv=>ht v hv)] at hs
  · exact hs
  intro p _ hp
  by_cases he:p.Prime
  · have : Fact p.Prime:=⟨he⟩
    rw [byPrime_at,price]
    exact sum_eq_zero fun v _=>ho p hp v
  rw [byPrime,dif_neg he]

theorem hasse (h:DefectZero K) (ha:a≠0) (hb:b≠0) (w:Place ℚ_[2] K)
    (ho:∀p:ℕ,∀ [hp₁:Fact p.Prime],p≠2→∀v:Place ℚ_[p] K,localSign v a b=0)
    (ht:∀v:Place ℚ_[2] K,v≠w→localSign v a b=0) : BinaryNorm a b:=by
  apply hasse_all h ha hb
  intro p _ v
  apply zero_iff.mp
  by_cases hp:p=2
  · subst p
    by_cases hv:v=w
    · subst v;exact recover h ha hb w ho ht
    exact ht v hv
  exact ho p hp v

#print axioms exact_norm
#print axioms full_norm
#print axioms hasse_all
#print axioms recover
#print axioms hasse
end DotsCurve.Tower.Binary.Fibre