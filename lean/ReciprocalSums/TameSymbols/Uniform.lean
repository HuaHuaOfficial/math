import ReciprocalSums.TameSymbols.Power
import ReciprocalSums.QuadraticOrders.At

/-!
# Uniform loss of three scalar digits

If a cochain is a local boundary at precision n+2 and a cocycle at
precision n+4, it equals the same boundary globally at precision n+1.
No assumption is made on divisibility in H¹.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.Selmer PowerSeries ReciprocalSums.Primary ReciprocalSums.Frobenius
open scoped Classical
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d n : ℕ} [hr : Fact r.Prime] {f : 𝓞 K →+* ZMod r}
    {δ ω x α : 𝓞 K} {S : Finset ℕ} {e : 𝓞 K →+* ZI} {τ : GI}

def UniformBound (f : 𝓞 K →+* ZMod r) : Prop :=
  ∃ (χ : Quad K) (P : Γ K → PS), Cuts (r:K) χ ∧
    (∀ k, 2^k∣r-1 → ∀ n < 2^k, ActTo n P) ∧
    (∀ σ, coeff 1 (P σ)=bits χ σ) ∧
    ∀ F : K →+* ℚ_[2], Nat.card (tameStrict f F)=4 ∧ DyadicAction P F ∧
      ∀ k, 2^k∣r-1 → ∀ i, i+3<2^k →
      ∀ (c : Γ K → PS) (b : PS), CocTo (i+3) P c →
        (∀ σ, ∀ j ≤ i+1, coeff j (c (resGal F σ))=coeff j ((P (resGal F σ)-1)*b)) →
        ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
          UnramifiedAway f L → (∃ z : L, IsPrimitiveRoot z r) →
          (∀ σ, ∀ j ≤ i+1, coeff j (c (resGal (algebraMap K L) σ))=0) →
          ∀ σ, X^(i+1) ∣ c σ-(P σ-1)*b

theorem uniform_at (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt e δ α n S τ f x) : UniformBound f := by
  obtain ⟨χ,hχ⟩ := cuts_exists (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:K)≠0)
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω K) r
  obtain ⟨P,hp,hlin,hdy,hfix⟩ := cyclotomic_power h.mod8 hζ hχ h.two_root
  have hp4 := hp 3 (by have := h.mod8;norm_num;omega) 4 (by decide)
  refine ⟨χ,P,hχ,hp,hlin,?_⟩
  intro F
  refine ⟨strict_card hd hm hd7 hδ hw h.odd h.principal h.primary h.conjugate F,hdy F,?_⟩
  obtain ⟨G,hfg⟩ := conjugate_exists (𝓞 K) F
  intro k hk i hi c b hc hb L _ _ _ hun hzL hcL
  have hv := cyclotomic_vanish hζ hfix hzL
  refine boundary_precision ?_ (hp k hk (i+3) hi) hc b hb hcL (fun σ j _ => by rw [hv])
  intro c' hc' hb' hcL'
  apply transverse_unramified hd hm hd7 hδ hw h.mod8 h.odd h.principal h.norm h.primary
    h.conjugate hfg hχ hp4 hc' hlin (hdy F) (hdy G) hb' hun _ hcL'
  intro σ
  rw [hv,coeff_one]
  simp

end ReciprocalSums.TameSymbols
