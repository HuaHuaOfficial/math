import DotsTraceKummer
import DotsTraceClass

/-! CP116. The finite matrix criterion on the genuine quadratic Selmer
system gives a rational point of infinite order. Neither rank one nor
a perfect integral comparison, nor even a nonzero scaling b, is assumed. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Matrix Module IsLocalRing
open scoped Classical DotsCurve.Center.System TensorProduct
variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ}

section
variable (F : Type*) [Field F] [Algebra ℤ_[2] F] [Module.Flat ℤ_[2] F]
  [Finite (twistSystem m χ).Sel]

theorem trace_injective : Function.Injective (rationalMap F (traceSel m χ)) :=
  rationalMap_injective F _
    (mul_ne_zero (Nat.card_pos (α := (twistSystem m χ).Sel)).ne' (by decide : (2 : ℕ) ≠ 0))
    (fun _ hx => traceSel_kernel hx)

theorem quadratic_bound (s : Sample K ε m) :
    FiniteDimensional F (RationalTate F (pairSystem m χ).Sel) ∧
      finrank F (RationalTate F (pairSystem m χ).Sel) ≤ 1 :=
  rationalMap_bound F s (traceSel m χ)
    (mul_ne_zero (Nat.card_pos (α := (twistSystem m χ).Sel)).ne' (by decide : (2 : ℕ) ≠ 0))
    (fun _ hx => traceSel_kernel hx)
end

variable {R I : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Algebra ℤ_[2] (ResidueField R)] [Module.Flat ℤ_[2] (ResidueField R)]
  [Fintype I] [DecidableEq I] {A : Matrix I I R} {u ℓ z : I → R} {c : R}

theorem center_has_point (s : Sample K ε m) (χ : Quad ℚ)
    [Finite (twistSystem m χ).Sel]
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det)
    (j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) (pairSystem m χ).Sel)
    (hj : Function.Injective j)
    (Q : (pairSystem m χ).A) (hQ : ∀ σ, (pairSystem m χ).ρ σ Q = Q)
    (g : Tate (pairSystem m χ).Sel) (hg : (pairSystem m χ).Kummer Q g)
    (b : ResidueField R)
    (he : j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)) :
    ∃ T : Points m, base m T = ((ordinary m).tr χ).f Q ∧ ¬IsOfFinAddOrder T := by
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-⟩ := s.gates
  obtain ⟨hfd,hb⟩ := quadratic_bound (ResidueField R) (χ:=χ) s
  have hs := (LinearMap.finrank_le_finrank_of_injective hj).trans hb
  have hn := (specialization hs ha hz hne hc).1
  obtain ⟨T,hT⟩ := trace_point hQ
  refine ⟨T,hT,fun ht => hn ?_⟩
  apply hj
  apply trace_injective (ResidueField R) (χ:=χ) (m:=m)
  rw [map_zero,map_zero,he,map_smul,rationalMap_tmul,trace_kummer hp.ne' hq.ne hg hT,
    (pointTate_zero hp.ne' hq.ne T).mpr ht,TensorProduct.tmul_zero,smul_zero]

end DotsCurve.Center
#print axioms DotsCurve.Center.trace_injective
#print axioms DotsCurve.Center.quadratic_bound
#print axioms DotsCurve.Center.center_has_point
