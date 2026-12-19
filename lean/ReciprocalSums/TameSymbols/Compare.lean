import ReciprocalSums.TameSymbols.Unramified
import ReciprocalSums.TameSymbols.Cyclotomic

/-!
# Independence of the two dyadic digits from the choice of lift

After identifying the linear coefficients, the difference of the second
coefficients is an additive quadratic character. Its dyadic restrictions
then vanish by global support.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower PowerSeries
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {P Q : Γ K → PS}

def digit (i : ℕ) (P : Γ K → PS) (σ : Γ K) : ZMod 2 := coeff i (P σ)
def difference (P Q : Γ K → PS) (σ : Γ K) : ZMod 2 := digit 2 P σ-digit 2 Q σ

omit [CharZero K] in
theorem linear_char (hp : ActTo 4 P) : CharOn ⊤ (digit 1 P) := by
  refine ⟨(hp.2 1 (by decide)).1,?_⟩
  intro σ _ τ _
  unfold digit
  rw [(hp.2 1 (by decide)).2,mul1,hp.1,hp.1,one_mul,mul_one,add_comm]

omit [CharZero K] in
theorem difference_char (hp : ActTo 4 P) (hq : ActTo 4 Q)
    (he : ∀ σ, coeff 1 (P σ)=coeff 1 (Q σ)) : CharOn ⊤ (difference P Q) := by
  refine ⟨loc_sub (hp.2 2 (by decide)).1 (hq.2 2 (by decide)).1,?_⟩
  intro σ _ τ _
  unfold difference digit
  rw [(hp.2 2 (by decide)).2,(hq.2 2 (by decide)).2,mul2,mul2,
    hp.1,hp.1,hq.1,hq.1,he,he]
  ring

omit [CharZero K] in
theorem difference_ur {F : K →+* ℚ_[2]}
    (h : AtMostUr F (digit 2 P)) (g : DyadicAction Q F) :
    AtMostUr F (difference P Q) := by
  intro σ hσ
  rw [difference,h σ hσ,digit,g.2,hσ,sub_zero]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {F G : K →+* ℚ_[2]}

theorem dyadic_of_compare (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (hfg : Conjugate A F G)
    (hp : ActTo 4 P) (hq : ActTo 4 Q)
    (he : ∀ σ, coeff 1 (P σ)=coeff 1 (Q σ))
    (hs : SupportedBit f (difference P Q))
    (hpF : AtMostUr F (digit 2 P)) (hpG : AtMostUr G (digit 2 P))
    (hqF : DyadicAction Q F) (hqG : DyadicAction Q G) :
    DyadicAction P F := by
  have hv := ur_vanish hd hm hd7 hδ hw hn hx hu hns hfg (difference_char hp hq he)
    hs (difference_ur hpF hqF) (difference_ur hpG hqG)
  refine ⟨fun σ => (he _).trans (hqF.1 σ),fun σ => ?_⟩
  exact (sub_eq_zero.mp (hv σ)).trans (hqF.2 σ)

end ReciprocalSums.TameSymbols
