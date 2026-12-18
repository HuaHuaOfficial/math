import ReceiverQuadraticPadic
import ReceiverQuadraticDiagonal
import ReceiverQuadraticFree

/-! Integral splitting over p without pre-identifying Galois orbits with
prime ideals. The diagonal kernel test and the sum of the local degrees
give surjectivity modulo p without any local-to-global principle. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraSelmer NumberField Module
open scoped Classical

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]

scoped instance scalar_in (x:View (ℚ_[p]) K) : Algebra (ℤ_[p]) (hull x):=
  ((algebraMap (ℚ_[p]) (hull x)).comp (algebraMap (ℤ_[p]) (ℚ_[p]))).toAlgebra
def tower_in (x:View (ℚ_[p]) K):=
  IsScalarTower.of_algebraMap_eq' (R:=ℤ_[p]) (S:=ℚ_[p]) (A:=hull x) rfl
def tower_out (x:View (ℚ_[p]) K):=
  IsScalarTower.of_algebraMap_eq' (R:=ℤ_[p]) (S:=hull x) (A:=Ω ℚ_[p]) rfl
attribute [scoped instance] tower_in tower_out

abbrev Integral (x:View (ℚ_[p]) K):=integralClosure (ℤ_[p]) (hull x)
abbrev Mod (T:Type) [CommRing T] (p:ℕ):=T ⧸ Ideal.span {(p:T)}
abbrev red (p:ℕ) {T:Type} [CommRing T]:=Ideal.Quotient.mk (Ideal.span {(p:T)})

def send (x:View (ℚ_[p]) K) : 𝓞 K→+*Integral x where
  toFun y:=⟨ingress x (y:K),(RingOfIntegers.isIntegral_coe y).map
    ((ingress x).toRatAlgHom.restrictScalars ℤ) |>.tower_top⟩
  map_zero':=Subtype.ext (map_zero (ingress x))
  map_one':=Subtype.ext (map_one (ingress x))
  map_add' a b:=Subtype.ext (map_add (ingress x) (a:K) (b:K))
  map_mul' a b:=Subtype.ext (map_mul (ingress x) (a:K) (b:K))

theorem send_coe (x:View (ℚ_[p]) K) (y:𝓞 K) : ((send x y).val: (Ω ℚ_[p]))=x (y:K):=rfl

theorem reflects (p:ℕ) [Fact p.Prime] (y:𝓞 K)
    (h:∀v:Place ℚ_[p] K,(p:Integral (head v))∣send (head v) y) :
    (p:𝓞 K)∣y := by
  have hp:(p:K)≠0:=by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let w:=(y:K)/(p:K)
  have he:(p:K)*w=(y:K):=mul_div_cancel₀ _ hp
  have hi:IsIntegral ℤ w:=by
    apply integral_test (p:=p) (show IsIntegral ℤ ((p:K)*w) by rw [he];exact RingOfIntegers.isIntegral_coe y)
    intro x
    let b:=head (spot x)
    obtain ⟨g,hg⟩:=same.mp (realized (spot x))
    obtain ⟨z,hz⟩:=h (spot x)
    have hc:b w=(z.val:(Ω ℚ_[p])):=by
      apply mul_left_cancel₀ (show (p:(Ω ℚ_[p]))≠0 by
        exact_mod_cast (Fact.out : p.Prime).ne_zero)
      rw [←map_natCast b p,←map_mul,he]
      rw [← send_coe]
      change send b y = _ at hz
      rw [hz]
      simp
    have ht:IsIntegral (ℤ_[p]) (b w):=by
      rw [hc]
      exact (show IsIntegral (ℤ_[p]) (algebraMap (hull b) (Ω ℚ_[p]) z.val) from
        (show IsIntegral (ℤ_[p]) z.val from z.property).algebraMap)
    rw [←hg]
    exact ht.map (g.toAlgHom.restrictScalars (ℤ_[p]))
  let y':𝓞 K:=⟨w,hi⟩
  refine ⟨y',IsFractionRing.injective (𝓞 K) K ?_⟩
  rw [map_mul,map_natCast]
  exact he.symm

def row (x:View (ℚ_[p]) K) : Mod (𝓞 K) p→+*Mod (Integral x) p:=
  Ideal.Quotient.lift _ ((red p).comp (send x)) (by
    intro y hy
    rw [RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    simpa only [map_natCast] using map_dvd (send x) (Ideal.mem_span_singleton.mp hy))

theorem row_apply (x:View (ℚ_[p]) K) (y:𝓞 K) : row x (red p y)=red p (send x y):=rfl

def expand (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [NumberField K] :
    Mod (𝓞 K) p→+*(∀v:Place ℚ_[p] K,Mod (Integral (head v)) p):=
  RingHom.pi fun v=>row (head v)

theorem expand_inj (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [NumberField K] :
    Function.Injective (expand p K) := by
  intro x y h
  obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩:=Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  apply reflects p (a-b)
  intro v
  rw [map_sub]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
    (show red p (send (head v) a)=red p (send (head v) b) from congrFun h v))

def basis (x:View (ℚ_[p]) K) :
    Basis (Fin (Module.finrank (ℚ_[p]) (hull x))) (ℤ_[p]) (Integral x):=by
  have : Module.IsTorsionFree (ℤ_[p]) (hull x):=.trans_faithfulSMul (ℤ_[p]) (ℚ_[p]) (hull x)
  have : Module.Finite (ℤ_[p]) (Integral x):=IsIntegralClosure.finite (ℤ_[p]) (ℚ_[p]) (hull x) (Integral x)
  have : Module.Free (ℤ_[p]) (Integral x):=IsIntegralClosure.module_free (ℤ_[p]) (ℚ_[p]) (hull x) (Integral x)
  exact Module.finBasisOfFinrankEq (ℤ_[p]) (Integral x) (IsIntegralClosure.rank (ℤ_[p]) (ℚ_[p]) (hull x) (Integral x))

theorem card_local (x:View (ℚ_[p]) K) :
    Nat.card (Mod (Integral x) p)=p^Module.finrank (ℚ_[p]) (hull x):=by
  have h:=Branch.quotient_size (basis x) (p:(ℤ_[p]))
  rw [map_natCast,←PadicInt.maximalIdeal_eq_span_p] at h
  let f:(ℤ_[p])→+*ZMod p:=PadicInt.toZMod
  have e:=RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective f)
  rw [←PadicInt.ker_toZMod,Nat.card_congr e.toEquiv,Nat.card_zmod] at h
  exact h

theorem card_global (p:ℕ) (K:Type) [Field K] [NumberField K] :
    Nat.card (Mod (𝓞 K) p)=p^Module.finrank ℚ K:=by
  let b:=Module.finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank K)
  have h:=Branch.quotient_size b (p:ℤ)
  rw [map_natCast,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,
    Nat.card_zmod] at h
  exact h

theorem expand_bij (p:ℕ) [Fact p.Prime] (K:Type) [Field K] [NumberField K] :
    Function.Bijective (expand p K) := by
  have hc:Nat.card (∀v:Place ℚ_[p] K,Mod (Integral (head v)) p)=p^Module.finrank ℚ K:=by
    rw [Nat.card_pi]
    simp only [card_local,Finset.prod_pow_eq_pow_sum,degree_sum]
  have : Finite (∀v:Place ℚ_[p] K,Mod (Integral (head v)) p):=
    Nat.finite_of_card_ne_zero (by rw [hc];exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (expand_inj p K).bijective_of_nat_card_le
    (by rw [hc,card_global])

#print axioms reflects
#print axioms expand_inj
#print axioms card_local
#print axioms expand_bij
end DotsCurve.Tower.Binary.Fibre
end

/-! The decomposition group orbits over p are exactly the prime ideals
over p. Maximal ideals map onto maximal ideals, not merely into them. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace DotsCurve.Tower.Binary.Fibre
open AstraSelmer NumberField Module IsLocalRing
open scoped Classical

variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [NumberField K]
local notation "R" => ℤ_[p]
local notation "L" => ℚ_[p]

scoped instance fraction (x:View L K) : IsFractionRing (Integral x) (hull x):=by
  have : Module.IsTorsionFree R (hull x):=.trans_faithfulSMul R L (hull x)
  exact IsIntegralClosure.isFractionRing_of_finite_extension R L (hull x) (Integral x)

theorem state (x:View L K) :
    IsDiscreteValuationRing (Integral x) ∧
    IsAdicComplete (Ideal.span {(p:Integral x)}) (Integral x) ∧
    ¬IsUnit (p:Integral x) ∧ ∀n:ℕ,n≠0→Finite (Mod (Integral x) n) :=by
  have : Module.IsTorsionFree R (hull x):=.trans_faithfulSMul R L (hull x)
  have : IsDedekindDomain (Integral x):=
    IsIntegralClosure.isDedekindDomain R L (hull x) (Integral x)
  exact Branch.upper (basis x)

scoped instance dvr (x:View L K):IsDiscreteValuationRing (Integral x):=(state x).1

def branch (v:Place L K) : Ideal (𝓞 K) :=
  (maximalIdeal (Integral (head v))).comap (send (head v))

theorem in_branch (v:Place L K) (x:𝓞 K) :
    x∈branch v ↔ send (head v) x∈maximalIdeal (Integral (head v)):=Iff.rfl

theorem p_mem (v:Place L K) : (p:𝓞 K)∈branch v:=by
  rw [in_branch,map_natCast]
  exact (state (head v)).2.2.1

theorem live (v:Place L K) : branch v≠⊥:=by
  intro h
  have h1:=p_mem v
  rw [h,Ideal.mem_bot] at h1
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h1)

instance maximal (v:Place L K) : (branch v).IsMaximal:=by
  have h:(branch v).IsPrime:=Ideal.comap_isPrime (send (head v)) (maximalIdeal (Integral (head v)))
  exact h.isMaximal (live v)

theorem onto (f:∀v:Place L K,Integral (head v)) :
    ∃y:𝓞 K,∀v,(p:Integral (head v))∣send (head v) y-f v:=by
  obtain ⟨x,hx⟩:=(expand_bij p K).2 (fun v=>red p (f v))
  obtain ⟨y,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact ⟨y,fun v=>Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq.mp (show red p (send (head v) y)=red p (f v)
      from congrFun hx v))⟩

theorem lift (v:Place L K) (x:Integral (head v)) :
    ∃y:𝓞 K,(p:Integral (head v))∣send (head v) y-x:=by
  obtain ⟨y,hy⟩:=onto (Pi.single v x)
  exact ⟨y,by simpa only [Pi.single_eq_same] using hy v⟩

theorem map_branch (v:Place L K) :
    (branch v).map (send (head v))=maximalIdeal (Integral (head v)) :=by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
  intro x hx
  obtain ⟨y,hy⟩:=lift v x
  have hq:=Ideal.mem_map_of_mem (send (head v)) (p_mem v)
  rw [map_natCast] at hq
  have hh:send (head v) y-x∈(branch v).map (send (head v)):=
    Ideal.mem_of_dvd _ hy hq
  have hz:send (head v) y-x∈maximalIdeal (Integral (head v)):=
    Ideal.mem_of_dvd _ hy (state (head v)).2.2.1
  have hs:y∈branch v:=(in_branch v _).mpr (by simpa using add_mem hz hx)
  have hsub:=sub_mem (Ideal.mem_map_of_mem (send (head v)) hs) hh
  rw [sub_sub_cancel] at hsub
  exact hsub

theorem branch_injective : Function.Injective (branch (K:=K) (p:=p)):=by
  intro v w he
  by_contra hv
  let f:∀u:Place L K,Integral (head u):=Pi.single v (1:Integral (head v))
  obtain ⟨y,hy⟩:=onto f
  have hmem (u:Place L K) :
      send (head u) y-f u∈maximalIdeal _ :=
    Ideal.mem_of_dvd _ (hy u) (state (head u)).2.2.1
  have hyw:y∈branch w:=(in_branch w _).mpr (by
    simpa only [f,Pi.single_eq_of_ne (Ne.symm hv),sub_zero] using hmem w)
  rw [←he,in_branch] at hyw
  have hy1:=hmem v
  simp only [f,Pi.single_eq_same] at hy1
  exact Ideal.one_notMem (maximalIdeal (Integral (head v))) (by
    simpa using sub_mem hyw hy1)

theorem reaches (I:Ideal (𝓞 K)) (hI:I.IsPrime) (hp:(p:𝓞 K)∈I) :
    ∃v:Place L K,branch v=I :=by
  by_contra! h
  have hw (v:Place L K) : ∃x:𝓞 K,x∈branch v ∧ x∉I:=by
    by_contra! he
    exact h v ((maximal v).eq_of_le hI.ne_top (fun x hx=>he x hx))
  choose x hx ho using hw
  have hm (v:Place L K) : ∃n:ℕ,(p:Integral (head v))∣send (head v) (x v^n):=by
    have hp':(p:Integral (head v))≠0:=by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨π,hπ⟩:=IsDiscreteValuationRing.exists_irreducible (Integral (head v))
    obtain ⟨n,hn⟩:=IsDiscreteValuationRing.associated_pow_irreducible hp' hπ
    have hπ':π∣send (head v) (x v):=Ideal.mem_span_singleton.mp (by
      rw [←hπ.maximalIdeal_eq]
      exact (in_branch v _).mp (hx v))
    exact ⟨n,by rw [map_pow];exact dvd_trans hn.dvd (pow_dvd_pow_of_dvd hπ' n)⟩
  choose n hn using hm
  have hd:(p:𝓞 K)∣∏v,x v^n v:=by
    apply reflects p
    intro v
    rw [map_prod]
    exact dvd_trans (hn v) (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  have hu:∏v,x v^n v∈I:=
    I.mem_of_dvd hd hp
  obtain ⟨v,_,hv⟩:=Ideal.IsPrime.prod_mem_iff.mp hu
  exact ho v (hI.mem_of_pow_mem _ hv)

#print axioms state
#print axioms live
#print axioms map_branch
#print axioms branch_injective
#print axioms reaches
end DotsCurve.Tower.Binary.Fibre
