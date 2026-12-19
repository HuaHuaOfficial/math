import ReciprocalSums.TameSymbols.ConjugateOdd
import ReciprocalSums.TameSymbols.Detector

/-!
# Two dyadic localizations after adjoining the two tame places

The two auxiliary generators are squares at *both* dyadic embeddings,
so the entire graph of the two old localization maps is unchanged.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer
open scoped Classical
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {F G : K →+* ℚ_[2]} {z : Classes K}

abbrev tameSupported (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
    (f : A →+* ZMod r) :=
  supported K (insert (place f) (insert (place (f.comp (bar A))) (dyadicPlaces A)))

theorem strict_all (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (hz : z ∈ tameStrict f F)
    (G : K →+* ℚ_[2]) : classPush G z=1 := by
  obtain ⟨ha,hb,hpa,hqa,hpb,hqb⟩ := generator_pair hn hx hu hns F
  obtain ⟨ha',hb',_⟩ := generator_pair hn hx hu hns G
  rcases strict_four (any_embedding hd hm hd7 hδ hw F).1 ha hb hpa hqa hpb hqb hz
    with he|he|he|he
  · rw [he,map_one]
  · rw [he];exact ha'.2
  · rw [he];exact hb'.2
  rw [he]
  exact ((tameStrict f G).mul_mem ha' hb').2

theorem tame_odd (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (hfg : Conjugate A F G)
    (hz : z ∈ tameSupported K f) (hf : bitMap (classPush F z)=slot 0 0 1) :
    (bitMap (classPush G z)).toAdd.1=1 := by
  obtain ⟨y,hy⟩ := (any_embedding hd hm hd7 hδ hw F).2 (classPush F z)
  change classPush F y.val=classPush F z at hy
  have hyt : y.val ∈ tameSupported K f := fun v hv =>
    y.property v (fun h => hv (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)))
  have hstrict : z/y.val ∈ tameStrict f F := by
    refine ⟨(tameSupported K f).div_mem hz hyt,?_⟩
    change classPush F (z/y.val)=1
    rw [map_div];exact div_eq_one.mpr hy.symm
  have hh := strict_all hd hm hd7 hδ hw hn hx hu hns hstrict G
  rw [map_div] at hh
  rw [div_eq_one.mp hh]
  exact conjugate_odd hd hm hd7 hδ hw hfg y.property (by rw [hy,hf])

end ReciprocalSums.TameSymbols
