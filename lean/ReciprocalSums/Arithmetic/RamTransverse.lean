import ReciprocalSums.Arithmetic.RamNumber

/-!
# The finite coefficient obstruction over a genuine unramified extension
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x : 𝓞 K} {F G : K →+* ℚ_[2]} {χ : Quad K} {P c : Γ K → PS}

theorem transverse_unramified (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hN : Algebra.norm ℤ x=(r:ℤ)^n) (hu : (8:𝓞 K)∣x-1)
    (hns : ¬IsSquare (f (bar (𝓞 K) x))) (hfg : Conjugate (𝓞 K) F G)
    (hχ : Cuts (r:K) χ) (hp : ActTo 4 P) (hc : CocTo 3 P c)
    (hlin : ∀ σ, coeff 1 (P σ)=bits χ σ)
    (hf : DyadicAction P F) (hg : DyadicAction P G) (hb : LocalBoundary F P c)
    (hun : UnramifiedAway f L)
    (hpL : ∀ σ, coeff 2 (P (resGal (algebraMap K L) σ))=0)
    (hcL : ∀ σ, ∀ i ≤ 1, coeff i (c (resGal (algebraMap K L) σ))=0) :
    ∀ σ, coeff 0 (c σ)=0 := by
  apply transverse_scalar hd hm hd7 hδ hw hr8 hn hx hN hu hns hfg hχ hp hc hlin hf hg hb
  · exact unramified_support hun (fun σ => hcL σ 0 (by decide))
  apply unramified_support hun
  intro σ
  rw [quotientBit,hpL,hcL σ 1 le_rfl,sub_zero]

end ReciprocalSums.TameSymbols
