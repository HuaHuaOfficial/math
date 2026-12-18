import DotsTransferBound
import DotsShaPrimary

/-! CP118. Exact remaining arithmetic input to this route.
'Diagram' and 'CenterInput' are obligations, not existence theorems. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Matrix Module IsLocalRing
open scoped Classical DotsCurve.Center.System TensorProduct

def Diagram (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsLocalRing R)
    (_ : Algebra ℤ_[2] (ResidueField R)) (_ : Module.Flat ℤ_[2] (ResidueField R))
    (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (u ℓ z : Fin n → R) (c : R),
    adjointOnCycles A u ℓ ∧
    ∃ hz : A *ᵥ z = 0, (strict A u ℓ c).det ≠ 0 ∧
      (∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det) ∧
    ∃ j : (fiber A (residue R)).ker →ₗ[ResidueField R]
      RationalTate (ResidueField R) (pairSystem m χ).Sel, Function.Injective j ∧
    ∃ (σ : Γ ℚ) (P : overQuadratic m χ), χ σ ≠ 1 ∧
      ∀ g, (pairSystem m χ).Kummer (P.val,act m σ P.val) g →
        ∃ b : ResidueField R, j (specialClass hz) = b • ((1 : ResidueField R) ⊗ₜ[ℤ_[2]] g)

def CenterInput : Prop :=
  ∀ (K : ℕ) (ε m : ℚ), Sample K ε m →
    ∃ χ : Quad ℚ, Subsingleton (Tate (twistSystem m χ).Sel) ∧ Diagram m χ

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ}

theorem Diagram.trace_nontorsion (d : Diagram m χ) (s : Sample K ε m)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    ∃ (σ : Γ ℚ) (P : overQuadratic m χ) (T : Points m),
      χ σ ≠ 1 ∧ base m T = P.val + act m σ P.val ∧ ¬IsOfFinAddOrder T := by
  obtain ⟨R,rr,rd,rl,ra,rf,n,A,u,ℓ,z,c,ha,hz,hne,hc,j,hj,σ,P,hσ,he⟩ := d
  obtain ⟨hp,hq,-,-,-,-,-,-,-,-,hfg,-⟩ := s.gates
  have hQ := paired_fixed hσ P
  obtain ⟨g,hg,-⟩ := pairKummer_exists hp.ne' hq.ne hQ
  obtain ⟨b,hb⟩ := he g hg
  let k := (rationalMap (ResidueField R) (traceSel m χ)).comp j
  have hk : Function.Injective k := (trace_rational_injective (ResidueField R) ht).comp hj
  obtain ⟨hfin,-,hr⟩ := sample_rational_tate (ResidueField R) s
  have hs := (LinearMap.finrank_le_finrank_of_injective hk).trans hr
  have hn := (specialization hs ha hz hne hc).1
  obtain ⟨T,hT⟩ := trace_point hQ
  refine ⟨σ,P,T,hσ,hT,fun htor => hn (hk ?_)⟩
  rw [map_zero,LinearMap.comp_apply,hb,map_smul,rationalMap_tmul,
    trace_kummer hp.ne' hq.ne hg hT,(pointTate_zero hp.ne' hq.ne T).mpr htor,
    TensorProduct.tmul_zero,smul_zero]

theorem Diagram.ranks (d : Diagram m χ) (s : Sample K ε m)
    (ht : Subsingleton (Tate (twistSystem m χ).Sel)) :
    finrank ℤ (Points m) = 1 ∧ finrank ℤ_[2] (Characters (SelInf m)) = 1 ∧
    Subsingleton (ShaPrimary m) := by
  obtain ⟨-, -,T,-,-,hT⟩ := d.trace_nontorsion s ht
  obtain ⟨hp,hq,-,-,-,-,-,-,h8,-,-,-,-,he,-⟩ := s.gates
  have h := he.mpr ⟨T,hT⟩
  have hh := (sha_primary_iff_rank hp.ne' hq.ne h8).mpr h
  exact ⟨h,((sample_character_rank s).2.2.mp Finite.of_subsingleton).symm.trans h,hh⟩

theorem CenterInput.rank (h : CenterInput) : SampleRank := by
  intro K ε m s
  obtain ⟨χ,ht,d⟩ := h K ε m s
  rw [(d.ranks s ht).1]
  exact Nat.zero_lt_one

theorem threshold_of_center (hs : DotsTerminal.AllPrimeSelections) (hc : CenterInput) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_sample_rank hs hc.rank

theorem five_of_center (hs : DotsTerminal.AllPrimeSelections) (hc : CenterInput) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) :=
  five_of_sample_rank hs hc.rank

end DotsCurve.Center
#print axioms DotsCurve.Center.Diagram.trace_nontorsion
#print axioms DotsCurve.Center.Diagram.ranks
#print axioms DotsCurve.Center.CenterInput.rank

#print axioms DotsCurve.Center.threshold_of_center
#print axioms DotsCurve.Center.five_of_center
