import DotsCompanionTrace

/-! CP140. Arithmetic data supplied to the center-comparison problem.
We prove the choice theorem and the reduction, not analytic realization
of the diagram of CP118/CP126. The chosen prime may be arbitrarily large. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Module
open scoped Classical TensorProduct DotsCurve.Center.System
variable {m ε : ℚ} {K : ℕ}

def CompanionData (T : ℕ) (m : ℚ) (p : ℕ) [Fact p.Prime] (χ : Quad ℚ) : Prop :=
  T < p ∧ p % 16 = 7 ∧ AstraTwisted.Companion (1-m) m p ∧
  (∀ (q : ℕ) [Fact q.Prime], q ≤ T → IsSquare (-(p:ℚ_[q]))) ∧
  Cuts (-(p:ℚ)) χ ∧ (∃ σ, χ σ ≠ 1) ∧ finrank ℚ (cutField χ) = 2 ∧
  Subsingleton (Tate (twistSystem m χ).Sel) ∧
  FiniteDimensional ℚ_[2] (RationalTate ℚ_[2] ((ordinary m).HSel χ)) ∧
  finrank ℚ_[2] (RationalTate ℚ_[2] ((ordinary m).HSel χ)) =
    finrank ℤ_[2] (Characters (SelInf m)) ∧
  finrank ℚ_[2] (RationalTate ℚ_[2] ((ordinary m).HSel χ)) ≤ 1

theorem actual_quadratic_data (s : Sample K ε m) (T : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData T m p χ := by
  obtain ⟨p,hp,hT,hmod,hc,hl⟩ := AstraTwisted.sample_companion s T
  obtain ⟨χ,hχ,σ,hσ⟩ := companion_character p
  exact ⟨p,hp,χ,hT,hmod,hc,hl,hχ,⟨σ,hσ⟩,degree_two χ hσ,companion_tate s hc hχ,
    companion_corank ℚ_[2] s hc hχ hσ⟩

/-- A sufficient, still unproved, direct analytic input. No claim that
every companion must work: a weaker existence version may also use the
two lemmas of CP138 and CP139 directly. -/
def QuadraticCenterInput : Prop :=
  ∀ (K : ℕ) (ε m : ℚ), Sample K ε m → ∃ T : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (χ : Quad ℚ), CompanionData T m p χ → Diagram m χ

theorem QuadraticCenterInput.toCenter (h : QuadraticCenterInput) : CenterInput := by
  intro K ε m s
  obtain ⟨T,hT⟩ := h K ε m s
  obtain ⟨p,hp,χ,hc⟩ := actual_quadratic_data s T
  exact ⟨χ,hc.2.2.2.2.2.2.2.1,hT p χ hc⟩

theorem threshold_of_quadratic (hp : DotsTerminal.AllPrimeSelections) (hc : QuadraticCenterInput) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_center hp hc.toCenter

theorem five_of_quadratic (hp : DotsTerminal.AllPrimeSelections) (hc : QuadraticCenterInput) :
    ∀ N : ℕ, N ≥ 2 →
    ∃ a b c d e : ℕ,
      a > 0 ∧ b > 0 ∧ c > 0 ∧ d > 0 ∧ e > 0 ∧
      (a : ℚ) / (b + c + d + e) +
      (b : ℚ) / (a + c + d + e) +
      (c : ℚ) / (a + b + d + e) +
      (d : ℚ) / (a + b + c + e) +
      (e : ℚ) / (a + b + c + d) = (N : ℚ) :=
  five_of_center hp hc.toCenter

end DotsCurve.Center
#print axioms DotsCurve.Center.actual_quadratic_data
#print axioms DotsCurve.Center.QuadraticCenterInput.toCenter
#print axioms DotsCurve.Center.threshold_of_quadratic
#print axioms DotsCurve.Center.five_of_quadratic
