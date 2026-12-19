import ReciprocalSums.ScalarActions.Iso

/-!
# Every dyadically supported class has an integral representative dividing a power of two

This strengthens the parity criterion at odd places to an actual unit
representative at all those places simultaneously.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open ReciprocalSums.QuadraticOrders ReciprocalSums.HilbertSymbols
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

theorem class_inv (u : Kˣ) : (classMap K u)⁻¹=classMap K u := by
  have h : classMap K u * classMap K u=1 := by
    rw [←map_mul,←sq]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨u,rfl⟩
  exact inv_eq_of_mul_eq_one_right h

def divisors (A K : Type*) [CommRing A] [IsDedekindDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] : Subgroup (Classes K) where
  carrier := {x | ∃ (u : Kˣ) (a : A) (n : ℕ), (u:K)=algebraMap A K a ∧ a∣2^n ∧ classMap K u=x}
  one_mem' := ⟨1,1,0,by simp,by simp,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨u,a,n,hu,ha,rfl⟩ ⟨v,b,m,hv,hb,rfl⟩
    exact ⟨u*v,a*b,n+m,by rw [Units.val_mul,hu,hv,map_mul],
      by rw [pow_add];exact mul_dvd_mul ha hb,map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨u,a,n,hu,ha,rfl⟩
    exact ⟨u,a,n,hu,ha,(class_inv u).symm⟩

def divisorMap (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] (f : K →+* ℚ_[2]) : divisors A K →* Slots :=
  bitMap.comp ((classPush f).comp (divisors A K).subtype)

theorem divisor_witness (f : K →+* ℚ_[2]) {a : A} {n : ℕ}
    (ha : a≠0) (hd : a∣(2:A)^n) :
    ∃ x : divisors A K, divisorMap A f x=
      slot (ord (f (algebraMap A K a))) (eps (f (algebraMap A K a)))
        (omg (f (algebraMap A K a))) := by
  let u := Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)
  exact ⟨⟨classMap K u,⟨u,a,n,rfl,hd,rfl⟩⟩,rfl⟩

theorem divisor_surjective [CharZero A] (f : K →+* ℚ_[2])
    {y : A} {n : ℕ} (hy : y∣(2:A)^n)
    (h1 : ‖f (algebraMap A K y)‖=1) (he : omg (f (algebraMap A K y))=1) :
    Function.Surjective (divisorMap A f) := by
  have h0 : y≠0 := by intro hz;rw [hz,map_zero,map_zero,norm_zero] at h1;exact zero_ne_one h1
  obtain ⟨z,hz⟩ := divisor_witness f h0 hy
  obtain ⟨x,hx⟩ := divisor_witness f (by norm_num : (2:A)≠0) (n:=1) (by simp)
  obtain ⟨u,hu⟩ := divisor_witness f (by norm_num : (-1:A)≠0) (n:=0) (by simp)
  rw [map_ofNat,map_ofNat,ord_two,eps_two,omg_two] at hx
  rw [map_neg,map_one,map_neg,map_one,ord_unit (by simp),eps_neg_one,omg_neg_one] at hu
  rw [ord_unit h1,he] at hz
  exact slots_generate _ x u z _ hx hu hz

open Ideal IsDedekindDomain UniqueFactorizationMonoid

theorem divisors_le : divisors A K ≤ Dyadic A K := by
  rintro _ ⟨u,a,n,hu,hd,rfl⟩ v hv
  have ha : a≠0 := by intro he;exact u.ne_zero (by rw [hu,he,map_zero])
  apply (val_even v ha hu).mpr
  suffices v.asIdeal ∉ normalizedFactors (span {a}) by
    rw [Multiset.count_eq_zero.mpr this]
    exact dvd_zero _
  intro h
  have hx : span {a}∣span {(2:A)}^n := by
    rw [span_singleton_pow,Ideal.dvd_iff_le,span_singleton_le_span_singleton]
    exact hd
  apply hv
  exact Ideal.dvd_span_singleton.mp
    (v.prime.dvd_of_dvd_pow (dvd_trans (dvd_of_mem_normalizedFactors h) hx))

variable [CharZero A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] {p : ℕ} {r ω : A}

theorem divisors_eq (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p) (hr : r^2=-(p:A)) (hw : 2*ω=1+r) :
    divisors A K=Dyadic A K := by
  obtain ⟨g,hg,hd⟩ := even_embedding hp (by omega) hr hw
  let u := (algebraMap ℤ_[2] ℚ_[2]).comp g
  have hu : Function.Injective u := (IsFractionRing.injective ℤ_[2] ℚ_[2]).comp hg
  let f : K →+* ℚ_[2] := IsFractionRing.lift hu
  have hf (x : A) : f (algebraMap A K x)=(g x:ℚ_[2]) := IsFractionRing.lift_algebraMap hu x
  obtain ⟨_,hb⟩ := bijective_at hp hm hp7 hr hw hd f hf
  obtain ⟨x,y,_,hxy,h1,he⟩ := local_generator hp hm hp7 hr hw hd
  rw [←hf] at h1 he
  have hy : y∣(2:A)^Fintype.card (ClassGroup A) := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
  have hs := divisor_surjective f hy h1 he
  refine le_antisymm divisors_le ?_
  intro z hz
  obtain ⟨w,hw'⟩ := hs (bitMap (classPush f z))
  have hv : (⟨w.val,divisors_le w.property⟩ : Dyadic A K)=⟨z,hz⟩ := hb.1 (bitMap_injective hw')
  have hwz : w.val=z := congrArg Subtype.val hv
  rw [←hwz]
  exact w.property

end ReciprocalSums.Arithmetic.Scalar
