import ReciprocalSums.TameSymbols.Dyadic
import ReciprocalSums.TameSymbols.Prime

/-!
# The two simultaneous dyadic localizations of the old scalar subgroup
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.HilbertSymbols ReciprocalSums.QuadraticOrders
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]
    {d : ℕ} {δ ω : A} {F G : K →+* ℚ_[2]} {z : Classes K}

def Conjugate (A : Type*) [CommRing A] [IsDomain A] [Algebra.IsQuadraticExtension ℤ A]
    [Algebra A K] (F G : K →+* ℚ_[2]) : Prop :=
  ∀ x : A, G (algebraMap A K x)=F (algebraMap A K (bar A x))

theorem conjugate_exists (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Algebra.IsQuadraticExtension ℤ A] [Algebra A K] [IsFractionRing A K] (F : K →+* ℚ_[2]) :
    ∃ G : K →+* ℚ_[2], Conjugate A F G := by
  have h := (F.injective.comp (IsFractionRing.injective A K)).comp
    (show Function.LeftInverse (bar A) (bar A) from bar_bar).injective
  let u := F.comp ((algebraMap A K).comp (bar A))
  have hu : Function.Injective u := h
  exact ⟨IsFractionRing.lift hu,fun x => IsFractionRing.lift_algebraMap hu x⟩

theorem conjugate_odd (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ) (hfg : Conjugate A F G)
    (hz : z ∈ Dyadic A K) (hf : bitMap (classPush F z)=slot 0 0 1) :
    (bitMap (classPush G z)).toAdd.1=1 := by
  let u := F.comp (algebraMap A K)
  obtain ⟨y,hN,h1,he,h8⟩ := adapted_generator hd hm hd7 hδ hw u
  have h0 : y≠0 := by intro h;rw [h,map_zero,norm_zero] at h1;exact zero_ne_one h1
  have hy : elem K h0 ∈ Dyadic A K :=
    divisors_le ⟨unitOf K h0,y,Fintype.card (ClassGroup A),rfl,⟨bar A y,hN.symm⟩,rfl⟩
  have hb : bitMap (classPush F (elem K h0))=slot 0 0 1 := by
    change slot (ord (u y)) (eps (u y)) (omg (u y))=slot 0 0 1
    rw [ord_unit h1,he,h8]
  have ht : (⟨z,hz⟩ : Dyadic A K)=⟨elem K h0,hy⟩ :=
    (any_embedding hd hm hd7 hδ hw F).1 (bitMap_injective (hf.trans hb.symm))
  rw [show z=elem K h0 from congrArg Subtype.val ht]
  change ord (G (algebraMap A K y))=1
  rw [hfg y]
  have hn := congrArg u hN
  rw [map_mul,map_pow,map_ofNat] at hn
  have hne : u y*u (bar A y)≠0 := hn.trans_ne (pow_ne_zero _ (by norm_num))
  have ho := ord_two_odd (class_odd hd hδ hw)
  rw [←hn,ord_mul (mul_ne_zero_iff.mp hne).1 (mul_ne_zero_iff.mp hne).2,ord_unit h1,zero_add] at ho
  exact ho

end ReciprocalSums.TameSymbols
