import Mathlib.Order.Filter.Ultrafilter.Basic
import ReciprocalSums.Arithmetic.Reciprocity
import ReciprocalSums.Arithmetic.Steinberg
import ReciprocalSums.Descent.QuadraticForms.Cover
import ReciprocalSums.Descent.QuadraticForms.Padic

/-! The exact projection identity over each finite prime, on the
concrete place set (embeddings modulo the local absolute group). -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Selmer IntermediateField Algebra Module
open scoped Classical

variable {K L:Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {p:ℕ} [Fact p.Prime]
local notation "F" => ℚ_[p]
local notation "ι" => algebraMap K L
variable [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
variable {δ a:K} {r w:L} {x:View ℚ_[p] K} {y z:View ℚ_[p] L}

theorem split_projection (hd:¬IsSquare δ) (hr:r^2=ι δ) (hy:lower K y=x)
    (hz:lower K z=x) (he:z r= -y r) (hs:IsSquare (ingress x δ))
    (ha:a≠0) (hw:w≠0) :
    localSign (spot y) (ι a) w+localSign (spot z) (ι a) w=
      localSign (spot x) a (Algebra.norm K w) :=by
  have hy':y w∈hull x:=same_hull hd hr hy hs ▸ contains y w
  have hz':z w∈hull x:=same_hull hd hr hz hs ▸ contains z w
  let u:hull x:=⟨y w,hy'⟩
  let v:hull x:=⟨z w,hz'⟩
  have hu:u≠0:=fun h=>hw (y.injective ((congrArg Subtype.val h).trans y.map_zero.symm))
  have hv:v≠0:=fun h=>hw (z.injective ((congrArg Subtype.val h).trans z.map_zero.symm))
  have h0:ingress x a≠0:=(map_ne_zero_iff _ (ingress x).injective).mpr ha
  have h1:localSign (spot y) (ι a) w=symbol (ingress x a) u:=by
    rw [germ_at,←lower_apply,hy,←native]
    unfold germ
    rw [same_hull hd hr hy hs]
    rfl
  have h2:localSign (spot z) (ι a) w=symbol (ingress x a) v:=by
    rw [germ_at,←lower_apply,hz,←native]
    unfold germ
    rw [same_hull hd hr hz hs]
    rfl
  have h3:u*v=ingress x (Algebra.norm K w):=Subtype.ext (crossed hd hr hy hz he w)
  rw [h1,h2,←(norm_rules (Branch.local_index p (hull x))).expand _ _ _ h0 hu hv,h3,localSign_at]

theorem single_projection (hd:¬IsSquare δ) (hr:r^2=ι δ) (hy:lower K y=x)
    (hs:¬IsSquare (ingress x δ)) (ha:a≠0) (hw:w≠0) :
    localSign (spot y) (ι a) w=localSign (spot x) a (Algebra.norm K w) :=by
  have : Fact (¬IsSquare (ingress x δ)):=⟨hs⟩
  let D:=QuadraticAlgebra (hull x) (ingress x δ) 0
  have : Module.Finite F D:=Module.Finite.trans (hull x) D
  let t:D:=QuadraticAlgebra.omega
  have ht:t^2=algebraMap (hull x) D (ingress x δ):=by
    dsimp only [t,D]
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero]
  obtain ⟨f,hf,hf'⟩:=cover_qa hd hr hy hs
  have hc (b:K) : f (algebraMap (hull x) D (ingress x b))=y (ι b):=
    (f.commutes _).trans (DFunLike.congr_fun hy b).symm
  obtain ⟨b,c,rfl⟩:=coordinates hd hr w
  let u:D:=algebraMap (hull x) D (ingress x b)+ingress x c • t
  have h1:f u=y (ι b+c • r):=by
    simp only [u,t,Algebra.smul_def,map_add,map_mul,hc,hf]
  have hu:u≠0:=by
    intro h
    rw [h,map_zero] at h1
    exact hw (y.injective (h1.symm.trans y.map_zero.symm))
  have h2:Algebra.norm (hull x) u=ingress x (Algebra.norm K (ι b+c • r)):=by
    unfold u
    rw [mix,mix,(root_form hd hr).1,(root_form hd hr).2,
      (root_form hs ht).1,(root_form hs ht).2]
    simp only [map_add,map_zero,map_neg,map_mul,map_pow]
  have h0:ingress x a≠0:=(map_ne_zero_iff _ (ingress x).injective).mpr ha
  rw [germ_at,←hc,←h1]
  refine (germ_map (f:=f.toRingHom) hf' (algebraMap (hull x) D (ingress x a)) u).trans ?_
  refine (projection (Branch.local_index p _) (Branch.local_index p _) hs ht h0 hu).trans ?_
  rw [h2,localSign_at]

theorem over_projection (hd:¬IsSquare δ) (hr:r^2=ι δ) (v:Place F K)
    (ha:a≠0) (hw:w≠0) :
    (∑u∈fibre L v,localSign u (ι a) w)=localSign v a (Algebra.norm K w):=by
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  obtain ⟨y,hy⟩:=extension (L:=L) (head v)
  obtain ⟨z,hz,he⟩:=second hd hr y
  have e:=both hd hr hy (hz.trans hy) he
  rw [realized] at e
  rw [e]
  have h:=same_pair hd hr hy (hz.trans hy) he
  by_cases hs:IsSquare (ingress (head v) δ)
  · rw [Finset.sum_pair (mt h.mp (not_not.mpr hs))]
    simpa only [realized] using split_projection hd hr hy (hz.trans hy) he hs ha hw
  rw [←h.mpr hs,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton]
  simpa only [realized] using single_projection hd hr hy hs ha hw

def price (p:ℕ) [Fact p.Prime] (a b:K) : ZMod 2:=∑v:Place ℚ_[p] K,localSign v a b

theorem total_projection (p:ℕ) [Fact p.Prime] (hd:¬IsSquare δ) (hr:r^2=ι δ)
    (ha:a≠0) (hw:w≠0) :
    price p (ι a) w=price p a (Algebra.norm K w):=by
  unfold price
  rw [←Finset.sum_fiberwise Finset.univ (below K)]
  exact Finset.sum_congr rfl fun v _=>over_projection hd hr v ha hw

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! Matching the actual binary norm symbol to ReciprocalSums.HilbertSymbols over Qp.
It suffices to detect one nonzero value and to know one inclusion of
kernels, because both are bilinear and the norm subgroup has index two.
The resulting global rational formula includes the real term. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open ReciprocalSums.Selmer ReciprocalSums.Arithmetic.Scalar ReciprocalSums.HilbertSymbols IntermediateField Finset
open scoped Classical

variable {p:ℕ} [Fact p.Prime]
local notation "F" => ℚ_[p]

theorem large_unit :
    ∃u:ℤ_[p]ˣ,¬IsSquare ((u:ℤ_[p]):ℚ_[p]) :=by
  by_contra! h
  let f:=Disc.unitsToSquare ℤ_[p] F
  have hz:f.range=⊥:=by
    apply bot_unique
    rintro _ ⟨u,rfl⟩
    exact (cls_one (Units.map (algebraMap ℤ_[p] F).toMonoidHom u)).mpr (h u)
  have hi:=Disc.valuation_index ℤ_[p] F
  rw [show (Disc.unitsToSquare ℤ_[p] F).range=⊥ from hz,Subgroup.index_bot,
    Branch.count p F] at hi
  omega

theorem visible (p:ℕ) [Fact p.Prime] :
    ∃a b:ℚ_[p],a≠0 ∧ b≠0 ∧ H a b=1 :=by
  by_cases h:p=2
  · subst p
    refine ⟨-1,-1,by simp,by simp,?_⟩
    rw [H_two,Htwo,eps_neg_one,omg_neg_one]
    ring
  obtain ⟨u,hu⟩:=large_unit (p:=p)
  have h0:((u:ℤ_[p]):ℚ_[p])≠0:=PadicInt.coe_ne_zero.mpr u.ne_zero
  refine ⟨p,↑(u:ℤ_[p]),by exact_mod_cast (Fact.out : p.Prime).ne_zero,h0,?_⟩
  exact odd_nonsquare h (by rw [Padic.valuation_p];exact odd_one) (PadicInt.norm_units u) hu

theorem one_inclusion {a b:F} (ha:a≠0) (hb:b≠0) (h:BinaryNorm a b) : H a b=0 :=by
  obtain ⟨u,v,rfl⟩:=h
  exact norm_zero ha hb

theorem ok_row {a c:F} (ha:a≠0) (hc:c≠0) (h:H a c=1)
    (b:F) (hb:b≠0) : H a b=symbol a b:=by
  have he:¬BinaryNorm a c:=fun n=>zero_ne_one ((one_inclusion ha hc n).symm.trans h)
  by_cases hn:BinaryNorm a b
  · rw [one_inclusion ha hb hn,zero_iff.mpr hn]
  have hns:¬IsSquare a:=fun g=>hn (sq_left ha g b)
  have hw:=one_inclusion ha (mul_ne_zero hb hc) ((Branch.local_index p F a ha hns).2 b c hb hc hn he)
  rw [mul_right _ hb hc,h] at hw
  rw [one_iff.mpr hn]
  exact add_right_cancel (hw.trans (show (0:ZMod 2)=1+1 by decide))

theorem on_Qp {a b:F} (ha:a≠0) (hb:b≠0) : H a b=symbol a b:=by
  obtain ⟨d,c,hd,hc,h⟩:=visible p
  by_cases hw:H a c=1
  · exact ok_row ha hc hw _ hb
  have h0:H a c=0:=by
    have he:∀z:ZMod 2,z≠1→z=0:=by decide
    exact he _ hw
  have hm:H (a*d) c=1:=by rw [mul_left ha hd,h0,h,zero_add]
  have he:=ok_row (mul_ne_zero ha hd) hc hm b hb
  have hi:=norm_rules (Branch.local_index p F)
  rw [mul_left ha hd,hi.flip _ _ (mul_ne_zero ha hd) hb,hi.expand _ _ _ hb ha hd,
    hi.flip _ _ hb ha,hi.flip _ _ hb hd,ok_row hd hc h _ hb] at he
  exact add_right_cancel he

theorem rational_hull (x:View F ℚ) : hull x=⊥:=by
  apply bot_unique
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  exact IntermediateField.mem_bot.mpr ⟨(a:F),by
    rw [map_ratCast]
    simpa only [Rat.cast_id] using (map_ratCast x a).symm⟩

theorem rational_price {a b:ℚ} (ha:a≠0) (hb:b≠0) :
    price p a b=H (a:F) (b:F) :=by
  let x:View F ℚ:=(algebraMap ℚ (Ω F)).toRatAlgHom
  have hx (a:ℚ) : x a=algebraMap F (Ω F) a:=by
    change algebraMap ℚ (Ω F) a=_
    rw [map_ratCast (algebraMap F (Ω F))]
    simpa only [Rat.cast_id] using (map_ratCast (algebraMap ℚ (Ω F)) a)
  have hh (v:Place F ℚ) : v=spot x:=by
    rw [←realized v]
    apply congrArg spot
    apply AlgHom.ext
    intro a
    simpa using (head v).commutes a
  unfold price
  rw [Finset.sum_eq_single_of_mem (spot x) (Finset.mem_univ _) (fun v _ h=>(h (hh v)).elim),
    germ_at,hx,hx,germ_map (f:=algebraMap F (Ω F)) (by
      intro w;rw [rational_hull,IntermediateField.mem_bot];rfl),
    on_Qp (by exact_mod_cast ha : (a:F)≠0) (by exact_mod_cast hb : (b:F)≠0)]

variable {K:Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]

def byPrime (p:ℕ) (a b:K) : ZMod 2:=if h:p.Prime then
  letI : Fact p.Prime:=⟨h⟩
  price p a b
  else 0

theorem byPrime_at (p:ℕ) [hp:Fact p.Prime] (a b:K) :
    byPrime p a b=price p a b:=by
  simp only [byPrime,dite_eq_left hp.out]

def subtotal (n:ℕ) (a b:K) : ZMod 2:=∑p∈range n,byPrime p a b

theorem base_law {a b:ℚ} (ha:a≠0) (hb:b≠0) :
    ∃n:ℕ,∀m≥n,subtotal m a b=realBit a b:=by
  have he (q:ℕ) : byPrime q a b=atOdd q a b+
      (if q=2 then H (a:ℚ_[2]) (b:ℚ_[2]) else 0):=by
    by_cases hq:q=2
    · subst q
      rw [byPrime_at,rational_price ha hb,atOdd_else (by simp),ite_eq_left rfl,zero_add]
    rw [ite_eq_right hq,add_zero]
    by_cases h:q.Prime
    · letI : Fact q.Prime:=⟨h⟩
      rw [byPrime_at,rational_price ha hb,atOdd_prime hq]
    rw [byPrime,dite_eq_right h,atOdd_else (fun h'=>h h'.1)]
  obtain ⟨n,hn⟩:=ReciprocalSums.HilbertSymbols.reciprocity ha hb
  refine ⟨n+3,fun m hm=>?_⟩
  unfold subtotal
  simp_rw [he]
  rw [sum_add_distrib,hn m (by omega),Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (by omega)),add_right_comm,twice,zero_add]

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
end

/-! Reciprocity in an arbitrary iterated quadratic tower over an
imaginary quadratic field. The ultrafilter argument only handles the
order of quantifiers in "all sufficiently long finite sums": it does
not assume any uniform bound on the support of the symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
open Finset Filter

variable {K L:Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]

theorem rules_sum {ι:Type} (t:Finset ι) (w:ι→K→K→ZMod 2) (hw:∀i,Rules (w i)) :
    Rules (fun a b=>∑i∈t,w i a b) :=by
  constructor
  · intro a b ha hb
    exact Finset.sum_congr rfl fun i _=>(hw i).flip _ _ ha hb
  · intro a b c ha hb hc
    rw [←sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>(hw i).expand _ _ _ ha hb hc
  · intro a b ha hb he
    exact Finset.sum_eq_zero fun i _=>(hw i).stein _ _ ha hb he
  · intro a ha
    exact Finset.sum_eq_zero fun i _=>(hw i).diagonal _ ha

theorem prime_rules (p:ℕ) : Rules (byPrime p (K:=K)):=by
  by_cases hp:p.Prime
  · letI : Fact p.Prime:=⟨hp⟩
    have hm (v:Place ℚ_[p] K) : Rules (localSign v):=by
      let f:=ingress (head v)
      have hn:∀a:K,a≠0→f a≠0:=fun a ha=>(map_ne_zero_iff _ f.injective).mpr ha
      have h:=norm_rules (Branch.local_index p (hull (head v)))
      unfold localSign
      constructor
      · exact fun a b ha hb=>h.flip _ _ (hn a ha) (hn b hb)
      · intro a b c ha hb hc
        rw [map_mul]
        exact h.expand _ _ _ (hn a ha) (hn b hb) (hn c hc)
      · intro a b ha hb he
        exact h.stein _ _ (hn a ha) (hn b hb) (by rw [←map_add,he,map_one])
      · intro a ha
        rw [map_neg]
        exact h.diagonal _ (hn a ha)
    have he:byPrime p (K:=K)=price p:=funext fun a=>funext fun b=>byPrime_at _ _ _
    rw [he]
    exact rules_sum _ _ hm
  constructor <;> intros <;> simp only [byPrime,dite_eq_right hp,zero_add]

theorem subtotal_rules (n:ℕ) : Rules (subtotal n (K:=K)):=
  rules_sum (range n) byPrime prime_rules

def DefectZero (K:Type) [Field K] [CharZero K] [FiniteDimensional ℚ K] : Prop:=
  ∀a b:K,a≠0→b≠0→∀ᶠ n in atTop,subtotal n a b=0

theorem ultrarules {U:Ultrafilter ℕ} {s:K→K→ZMod 2}
    (hs:∀a b,∀ᶠ n in (U:Filter ℕ),subtotal n a b=s a b) : Rules s:=by
  constructor
  · intro a b ha hb
    obtain ⟨n,h,g⟩:=((hs a b).and (hs b a)).exists
    rw [←h,←g]
    exact (subtotal_rules n).flip _ _ ha hb
  · intro a b c ha hb hc
    obtain ⟨n,h,g,f⟩:=((hs a (b*c)).and ((hs a b).and (hs a c))).exists
    rw [←h,←g,←f]
    exact (subtotal_rules n).expand _ _ _ ha hb hc
  · intro a b ha hb he
    obtain ⟨n,h⟩:=(hs a b).exists
    rw [←h]
    exact (subtotal_rules n).stein _ _ ha hb he
  intro a ha
  obtain ⟨n,h⟩:=(hs a (-a)).exists
  rw [←h]
  exact (subtotal_rules n).diagonal _ ha

variable [Algebra K L] [Algebra.IsQuadraticExtension K L]
variable {δ:K} {r:L}
local notation "ι" => algebraMap K L

theorem down_total (hd:¬IsSquare δ) (hr:r^2=ι δ) (a:K) (w:L)
    (ha:a≠0) (hw:w≠0) (n:ℕ) :
    subtotal n (ι a) w=subtotal n a (Algebra.norm K w):=by
  refine Finset.sum_congr rfl fun p _=>?_
  by_cases hp:p.Prime
  · letI : Fact p.Prime:=⟨hp⟩
    rw [byPrime_at,byPrime_at]
    exact total_projection p hd hr ha hw
  simp only [byPrime,dite_eq_right hp]

theorem step (h:∀a:K,a≠0→∀w:L,w≠0→∀ᶠ n in atTop,subtotal n (ι a) w=0) :
    DefectZero L:=by
  intro a b ha hb
  apply Filter.mem_iff_ultrafilter.mpr
  intro U hU
  have he (x y:L) : ∃t:ZMod 2,∀ᶠ n in (U:Filter ℕ),subtotal n x y=t:=
    (Ultrafilter.eventually_exists_iff (f:=U)
      (P:=fun t n=>subtotal n x y=t)).mp (Eventually.of_forall fun n=>⟨_,rfl⟩)
  choose s hs using he
  have hu (x:K) (hx:x≠0) (y:L) (hy:y≠0) : s (ι x) y=0 :=by
    obtain ⟨n,hn,hn'⟩:=((hs (ι x) y).and ((h x hx y hy).filter_mono hU)).exists
    exact hn.symm.trans hn'
  have hv:=ascend (ultrarules hs) hu a b ha hb
  exact (hs a b).mono fun n hn=>hn.trans hv

theorem tower (hd:¬IsSquare δ) (hr:r^2=ι δ) (h:DefectZero K) :
    DefectZero L:=by
  have : Module.Finite K L:=Module.finite_of_finrank_eq_succ
    (n:=1) (Algebra.IsQuadraticExtension.finrank_eq_two K L)
  apply step (K:=K)
  intro a ha w hw
  filter_upwards [h a (Algebra.norm K w) ha (Algebra.norm_ne_zero_iff.mpr hw)] with n hn
  rwa [down_total hd hr a w ha hw n]

omit [Algebra.IsQuadraticExtension K L] in
theorem imaginary [Algebra.IsQuadraticExtension ℚ L] {d:ℚ}
    (hd:d<0) (hr:r^2=algebraMap ℚ L d) : DefectZero L:=by
  have hns:¬IsSquare d:=by rintro ⟨a,rfl⟩;exact hd.not_ge (mul_self_nonneg a)
  apply step (K:=ℚ)
  intro a ha w hw
  have hn:Algebra.norm ℚ w≠0:=Algebra.norm_ne_zero_iff.mpr hw
  have hu:0≤Algebra.norm ℚ w:=by
    obtain ⟨b,c,rfl⟩:=coordinates hns hr w
    rw [mix,(root_form hns hr).1,(root_form hns hr).2,mul_zero,add_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (neg_nonneg.mpr hd.le))
  obtain ⟨n,ht⟩:=base_law ha hn
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [down_total hns hr a w ha hw m,ht m hm,ReciprocalSums.HilbertSymbols.realBit,ite_eq_right (fun z=>hu.not_gt z.2)]

end ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
