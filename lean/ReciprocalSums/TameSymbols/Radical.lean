import ReciprocalSums.TameSymbols.Cup
import ReciprocalSums.ScalarActions.Slots

/-!
# Radical classes of actual locally constant additive characters
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Arithmetic.Scalar
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {q : Γ K → ZMod 2}

theorem bits_ext {χ ψ : Quad K} (h : ∀ σ, ReciprocalSums.TameSymbols.bits χ σ=ReciprocalSums.TameSymbols.bits ψ σ) : χ=ψ := by
  apply ContinuousMonoidHom.ext
  intro σ
  apply sign_inj (Ω K)
  rw [←bits_sign,←bits_sign,h]

theorem bits_class (hq : CharOn ⊤ q) :
    ∃ z : Classes K, ∀ σ, q σ=ReciprocalSums.TameSymbols.bits (squareEquiv K z) σ := by
  obtain ⟨x,hx⟩ := char_eigen (H:=⊤) (by simp) hq
  obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=K) (x^2)).mpr
    (fun σ => eigen_square hx σ (Subgroup.mem_top _))
  have ha0 : a≠0 := by
    intro hz
    exact pow_ne_zero 2 hx.1 (ha.symm.trans (by rw [hz,map_zero]))
  let u := Units.mk0 a ha0
  refine ⟨classMap K u,fun σ => ?_⟩
  apply sgnB_inj (k:=K)
  apply mul_right_cancel₀ hx.1
  rw [←hx.2 σ (Subgroup.mem_top _),bits_sign]
  exact (cuts_character u).action ha.symm σ

theorem bits_trivial (z : Classes K) :
    (∀ σ, ReciprocalSums.TameSymbols.bits (squareEquiv K z) σ=0) ↔ z=1 := by
  constructor
  · intro h
    apply (squareEquiv K).injective
    rw [map_one]
    exact bits_ext (fun σ => h σ)
  rintro rfl σ
  rw [map_one]
  rfl

end ReciprocalSums.TameSymbols
