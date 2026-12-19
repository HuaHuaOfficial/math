import ReciprocalSums.TameSymbols.Classes
import ReciprocalSums.TameSymbols.Pair

/-!
# The only nontrivial strict class with zero cup is the rational radical

This is an implication about actual continuous cochains over K. The
support is encoded by Mathlib's squareclass Selmer group.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Arithmetic.Scalar ReciprocalSums.Selmer
open scoped Classical
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {K : Type} [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {χ : Quad K} {z : Classes K}

abbrev tameStrict (f : A →+* ZMod r) (F : K →+* ℚ_[2]) :=
  strict (place f) (place (f.comp (bar A))) F

omit [CharZero K] in
theorem strict_card (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (F : K →+* ℚ_[2]) :
    Nat.card (tameStrict f F)=4 := by
  obtain ⟨ha,hb,hpa,hqa,hpb,hqb⟩ := generator_pair hn hx hu hns F
  exact strict_size (any_embedding hd hm hd7 hδ hw F).1 ha hb hpa hqa hpb hqb

theorem strict_detector (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:A)∣x-1)
    (hns : ¬IsSquare (f (bar A x))) (F : K →+* ℚ_[2])
    (hχ : Cuts (r:K) χ) (hz : z ∈ tameStrict f F) (hne : z≠1)
    (hc : CupZero χ (squareEquiv K z) ∨ CupZero (squareEquiv K z) χ) :
    z=classMap K (rUnit K r) ∧ squareEquiv K z=χ := by
  have h₁ := generator_ne (P:=place f) hx
  have h₂ := generator_ne (P:=place (f.comp (bar A))) (bar_generator hx)
  obtain ⟨ha,hb,hpa,hqa,hpb,hqb⟩ := generator_pair hn hx hu hns F
  obtain ⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩ := pair_obstruction hd (by omega) hδ hw hr8 hN hns hχ
    (ψ:=squareEquiv K (elem K h₁)) (ξ:=squareEquiv K (elem K h₂))
    (cuts_character (unitOf K h₁)) (cuts_character (unitOf K h₂))
  rcases strict_four (any_embedding hd hm hd7 hδ hw F).1 ha hb hpa hqa hpb hqb hz
    with he|he|he|he
  · exact (hne he).elim
  · rw [he] at hc
    exact (hc.elim h₃ h₄).elim
  · rw [he] at hc
    exact (hc.elim h₅ h₆).elim
  have hc' := he.trans (product_class K h₁ h₂ hn hN)
  refine ⟨hc',?_⟩
  rw [hc']
  exact ((cuts_character (rUnit K r)).eq_iff hχ).mpr
    (by change IsSquare ((r:K)/r);rw [div_self hχ.ne];exact IsSquare.one)

end ReciprocalSums.TameSymbols
