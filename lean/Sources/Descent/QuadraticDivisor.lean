import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import ReceiverQuadraticLattice

/-! Integral valuations controlling S-units. A finite set suffices for
prescribing the entire divisor outside it, and enlarging it preserves the
property. No principal choice for every individual prime is necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
namespace DotsCurve.Tower.Binary.Divisor
open NumberField IsDedekindDomain FractionalIdeal Filter
open scoped Classical nonZeroDivisors

variable {K:Type} [Field K] [NumberField K]
local notation "A" => 𝓞 K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "D" => FractionalIdeal (𝓞 K)⁰ K

def ord (v:V) (x:Kˣ) : ℤ:=count K v (spanSingleton A⁰ (x:K))

theorem ord_finite (x:Kˣ) : ∀ᶠ v:V in cofinite,ord v x=0:=
  FractionalIdeal.finite_factors (K:=K) (spanSingleton A⁰ (x:K))

@[simp] theorem ord_one (v:V) : ord v 1=0:=by
  rw [ord,Units.val_one,map_one,count_one]

theorem ord_mul (v:V) (x y:Kˣ) : ord v (x*y)=ord v x+ord v y:=by
  rw [ord,Units.val_mul,map_mul (spanSingleton A⁰),
    count_mul _ _ (spanSingleton_ne_zero_iff.mpr x.ne_zero) (spanSingleton_ne_zero_iff.mpr y.ne_zero)]
  rfl

theorem ord_inv (v:V) (x:Kˣ) : ord v x⁻¹= -ord v x:=by
  have h:=ord_mul v x x⁻¹
  rw [mul_inv_cancel,ord_one] at h
  omega

theorem ord_sq (v:V) (x:Kˣ) : ord v (x^2)=2*ord v x:=by rw [sq,ord_mul,two_mul]

theorem ord_all (x:Kˣ) :
    (∀v:V,ord v x=0) ↔ ∃u:Aˣ,algebraMap A K (u:A)=(x:K) := by
  have hu:spanSingleton A⁰ (1:K)=spanSingleton A⁰ (x:K) ↔
      ∃u:Aˣ,algebraMap A K (u:A)=(x:K):=by
    rw [spanSingleton_eq_spanSingleton]
    simp only [Units.smul_def,Algebra.smul_def,mul_one]
  rw [←hu,map_one]
  constructor
  · intro h
    have he:=finprod_heightOneSpectrum_factorization' (K:=K)
      (spanSingleton_ne_zero_iff.mpr x.ne_zero : spanSingleton A⁰ (x:K)≠0)
    unfold ord at h
    simpa only [h,zpow_zero,finprod_one] using he
  · intro h v
    rw [ord,←h,count_one]

theorem prescribe (f:V→ℤ) (hf:∀ᶠ v in cofinite,f v=0) :
    ∃I:Dˣ,∀v:V,count K v I=f v:=by
  let J:D:=∏ᶠ v:V,(v.asIdeal:D)^f v
  have he (v:V) : count K v J=f v:=count_finprod K v f hf
  have hj:J≠0:=by
    intro hz
    have hh (v:V) : f v=0:=by rw [←he v,hz,count_zero]
    have hu:J=1:=by simp only [J,hh,zpow_zero,finprod_one]
    exact one_ne_zero (hu.symm.trans hz)
  exact ⟨Units.mk0 J hj,he⟩

theorem prescribe_multiple (f:V→ℤ) (hf:∀ᶠ v in cofinite,f v=0) :
    ∃x:Kˣ,∀v:V,ord v x=Nat.card (ClassGroup A)*f v:=by
  obtain ⟨I,hI⟩:=prescribe f hf
  let q:=QuotientGroup.mk' (toPrincipalIdeal A K).range
  have hh:q (I^Nat.card (ClassGroup A))=1:=by
    rw [map_pow,Nat.card_congr (ClassGroup.equiv (R:=A) K).toEquiv]
    exact pow_card_eq_one'
  unfold q at hh
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at hh
  obtain ⟨x,hx⟩:=hh
  refine ⟨x,fun v=>?_⟩
  rw [ord,←coe_toPrincipalIdeal,hx,Units.val_pow_eq_pow_val,count_pow,hI]

/-- All finite divisors may be realized outside S. -/
def Enough (S:Finset V) : Prop:=∀f:V→ℤ,(∀ᶠ v in cofinite,f v=0) →
  ∃x:Kˣ,∀v∉S,ord v x=f v

theorem enough (K:Type) [Field K] [NumberField K] :
    ∃S:Finset (HeightOneSpectrum (𝓞 K)),Enough S:=by
  have : Finite ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range):=Finite.of_equiv _ (ClassGroup.equiv (R:=(𝓞 K)) K).toEquiv
  let q:=QuotientGroup.mk' (toPrincipalIdeal (𝓞 K) K).range
  choose g hg using (QuotientGroup.mk'_surjective (toPrincipalIdeal (𝓞 K) K).range)
  have ht:∀ᶠ v:(HeightOneSpectrum (𝓞 K)) in cofinite,∀c:((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range),count K v (g c)=0:=
    eventually_all.mpr fun c=>FractionalIdeal.finite_factors (R:=𝓞 K) (K:=K) (g c).val
  have hs:=eventually_cofinite.mp ht
  let S:=hs.toFinset
  refine ⟨S,fun f hf=>?_⟩
  obtain ⟨I,hI⟩:=prescribe f hf
  have he:q I=q (g (q I)):=(hg _).symm
  obtain ⟨x,hx⟩:=QuotientGroup.eq.mp he.symm
  refine ⟨x,fun v hv=>?_⟩
  have h₀:∀c:((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range),count K v (g c)=0:=by
    by_contra hh
    exact hv (hs.mem_toFinset.mpr hh)
  rw [ord,←coe_toPrincipalIdeal,hx,Units.val_mul,
    count_mul K v ((g (q I))⁻¹).ne_zero I.ne_zero,Units.val_inv_eq_inv_val,
    count_inv,h₀,hI,neg_zero,zero_add]

theorem Enough.mono {S T:Finset V} (h:Enough S) (ht:S⊆T) : Enough T:=by
  intro f hf
  obtain ⟨x,hx⟩:=h f hf
  exact ⟨x,fun v hv=>hx v (mt (@ht v) hv)⟩

theorem Enough.half {S:Finset V} (h:Enough S) (x:Kˣ)
    (he:∀v∉S,Even (ord v x)) : ∃y:Kˣ,∀v∉S,ord v (x*y^2)=0:=by
  obtain ⟨y,hy⟩:=h (fun v=> -(ord v x/2)) (by
    filter_upwards [ord_finite x] with v hv;rw [hv];norm_num)
  refine ⟨y,fun v hv=>?_⟩
  rw [ord_mul,ord_sq,hy v hv]
  obtain ⟨n,hn⟩:=he v hv
  omega

#print axioms ord_all
#print axioms prescribe_multiple
#print axioms enough
#print axioms Enough.half
end DotsCurve.Tower.Binary.Divisor
