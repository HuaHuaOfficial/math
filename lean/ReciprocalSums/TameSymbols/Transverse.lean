import ReciprocalSums.TameSymbols.TwoPlaces
import ReciprocalSums.TameSymbols.Quotient
import ReciprocalSums.TameSymbols.Five

/-!
# No nonzero reduction at the first four scalar coefficients

The inputs are a character modulo u⁵, a continuous twisted cocycle
modulo u⁴, local conditions on two embeddings and ordinary valuation
support for its two additive characters. No complex, determinant or
limit is identified by this result.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Selmer PowerSeries
open ReciprocalSums.Arithmetic.Scalar (Classes classPush bitMap slot)
open scoped Classical
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {K : Type} [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {F G : K →+* ℚ_[2]} {χ : Quad K} {P c : Γ K → PS}

def SupportedBit (f : A →+* ZMod r) (q : Γ K → ZMod 2) : Prop :=
  ∀ z : Classes K, (∀ σ, q σ=bits (squareEquiv K z) σ) → z ∈ tameSupported K f

def DyadicAction (P : Γ K → PS) (F : K →+* ℚ_[2]) : Prop :=
  (∀ σ, coeff 1 (P (resGal F σ))=0) ∧
  ∀ σ, coeff 2 (P (resGal F σ))=bits urFive σ

theorem transverse_scalar (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:A)∣x-1)
    (hns : ¬IsSquare (f (bar A x))) (hfg : Conjugate A F G)
    (hχ : Cuts (r:K) χ) (hp : ActTo 4 P) (hc : CocTo 3 P c)
    (hlin : ∀ σ, coeff 1 (P σ)=bits χ σ)
    (hf : DyadicAction P F) (hg : DyadicAction P G) (hb : LocalBoundary F P c)
    (hs : SupportedBit f (fun σ => coeff 0 (c σ)))
    (ht : SupportedBit f (quotientBit P c)) :
    ∀ σ, coeff 0 (c σ)=0 := by
  obtain ⟨z,hz⟩ := bits_class (coc_constant hp hc)
  by_cases hz1 : z=1
  · exact fun σ => (hz σ).trans ((bits_trivial z).mpr hz1 σ)
  have hstrict : z ∈ tameStrict f F := by
    refine ⟨hs z hz,?_⟩
    change classPush F z=1
    apply (bits_trivial _).mp
    intro σ
    rw [←bits_restrict,←hz]
    exact (local_strict hp hb hf.1 σ).1
  have hχ' := (strict_detector hd hm hd7 hδ hw hr8 hn hx hN hu hns F hχ hstrict hz1
    (Or.inl (coc_cup hp hc (by decide) hlin hz))).2
  have he (σ : Γ K) : coeff 0 (c σ)=coeff 1 (P σ) :=
    (hz σ).trans (by rw [hχ',hlin])
  obtain ⟨y,hy⟩ := bits_class (quotient_char hp hc he)
  have hfy : squareEquiv ℚ_[2] (classPush F y)=urFive := by
    apply bits_ext
    intro σ
    rw [←bits_restrict,←hy,(local_strict hp hb hf.1 σ).2,hf.2]
  have ho := tame_odd hd hm hd7 hδ hw hn hx hu hns hfg (ht y hy) (five_slot hfy)
  have hv : CupZero urFive (squareEquiv ℚ_[2] (classPush G y)) :=
    quotient_cup G hp hc he hg.1 hg.2
      (fun σ => (hy _).trans (bits_restrict G y σ))
  exact (five_cup_odd ho hv).elim

end ReciprocalSums.TameSymbols
