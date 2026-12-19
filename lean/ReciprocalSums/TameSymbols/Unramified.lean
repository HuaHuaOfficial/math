import ReciprocalSums.TameSymbols.Transverse

/-!
# Tame quadratic characters with unramified dyadic restrictions

At either dyadic embedding, any quadratic character factoring through
the unramified quadratic quotient is trivial or the radical 5. Global
valuation support at the tame and dyadic places rules out the second
option simultaneously at the two embeddings.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal IsDedekindDomain ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.Arithmetic.Scalar (Classes classPush bitMap slot)
open scoped Classical
variable {K : Type} [Field K] [CharZero K]

def AtMostUr (F : K →+* ℚ_[2]) (q : Γ K → ZMod 2) : Prop :=
  ∀ σ, bits urFive σ=0 → q (resGal F σ)=0

theorem bit_dominance {χ ψ : Quad K} (hk : ∀ σ, bits χ σ=0 → bits ψ σ=0) :
    ψ=1 ∨ ψ=χ := by
  by_cases h : ∀ σ, bits ψ σ=0
  · exact Or.inl (bits_ext h)
  push Not at h
  obtain ⟨τ,hτ⟩ := h
  have hu := (bit_dichotomy _).resolve_left hτ
  have hv := (bit_dichotomy _).resolve_left (mt (hk τ) hτ)
  right
  apply bits_ext
  intro σ
  rcases bit_dichotomy (bits χ σ) with hx|hx
  · exact (hk σ hx).trans hx.symm
  have hc : bits χ (σ*τ)=0 := by
    rw [(bits_char χ).2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),hx,hv]
    rfl
  have he := hk _ hc
  rw [(bits_char ψ).2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),hu] at he
  rw [hx]
  exact (by decide : ∀ a : ZMod 2, a+1=0 → a=1) _ he

theorem ur_local {F : K →+* ℚ_[2]} {q : Γ K → ZMod 2} {z : Classes K}
    (hz : ∀ σ, q σ=bits (squareEquiv K z) σ) (h : AtMostUr F q) :
    classPush F z=1 ∨ bitMap (classPush F z)=slot 0 0 1 := by
  have ht : ∀ σ, bits urFive σ=0 → bits (squareEquiv ℚ_[2] (classPush F z)) σ=0 :=
    fun σ hσ => by rw [←bits_restrict,←hz];exact h σ hσ
  rcases bit_dominance ht with he|he
  · left
    exact (squareEquiv ℚ_[2]).injective (he.trans (map_one _).symm)
  exact Or.inr (five_slot he)

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    [Algebra A K] [IsFractionRing A K]
    {r d n : ℕ} [hr : Fact r.Prime] {f : A →+* ZMod r}
    {δ ω x : A} {F G : K →+* ℚ_[2]} {q : Γ K → ZMod 2}

omit [CharZero A] [CharZero K] [IsFractionRing A K] [Module.Finite ℤ A]
  [Fintype (ClassGroup A)] in
theorem Conjugate.symm (hfg : Conjugate A F G) : Conjugate A G F := by
  intro y
  rw [hfg (bar A y),bar_bar]

theorem ur_vanish (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x})
    (hu : (8:A)∣x-1) (hns : ¬IsSquare (f (bar A x))) (hfg : Conjugate A F G)
    (hq : CharOn ⊤ q) (hs : SupportedBit f q)
    (hf : AtMostUr F q) (hg : AtMostUr G q) :
    ∀ σ, q (resGal F σ)=0 := by
  obtain ⟨z,hz⟩ := bits_class hq
  rcases ur_local hz hf with he|he
  · intro σ
    rw [hz,bits_restrict]
    exact (bits_trivial _).mpr he σ
  have ho := tame_odd hd hm hd7 hδ hw hn hx hu hns hfg (hs z hz) he
  have hz0 : (bitMap (classPush G z)).toAdd.1=0 := by
    rcases ur_local hz hg with h|h
    · rw [h,map_one];rfl
    rw [h];rfl
  exact (zero_ne_one (hz0.symm.trans ho)).elim

end ReciprocalSums.TameSymbols
