import ReceiverIsogeny
import ReceiverWeights

/-! No loss of a factor two at a detected J-level. The back-composite
is [2]; the extra division is made on E before applying the isogeny
back to J. No Mordell-Weil finite generation over a quadratic field is
used, nor any injectivity claim about the finite-level isogeny. -/
noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module G5.AstraIso
open scoped Classical DotsCurve.Center.System TensorProduct

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {σ : Γ ℚ}

abbrev Jsys (m : ℚ) := nonsplit m (-1)

/-- One J certificate gives an E certificate with an *actual* point
over the same quadratic field and nonzero next-level E class. -/
theorem j_level_to_E (hm : m ≠ 0) (hl : m ≠ 1) (hσ : χ σ ≠ 1)
    {P : (Jsys m).A} (hP : ∀ τ, χ τ = 1 → (Jsys m).ρ τ P = P)
    {n : ℕ} {x : (Jsys m).HSel χ} (hx : x ≠ 0)
    (he : (Jsys m).HLevel χ P n x) :
    ∃ y : (ordinary m).HSel χ, y ≠ 0 ∧
      (ordinary m).HLevel χ ((systemG hm hl).f P) (n+1) y := by
  let Q : overQuadratic m χ := ⟨(systemG hm hl).f P,fun τ ht =>
    ((systemG hm hl).eq τ P).symm.trans (congrArg _ (hP τ ht))⟩
  obtain ⟨g,hg,_⟩ := pairKummer_exists hm hl (paired_fixed hσ Q)
  let G := pairMap χ (systemF hm hl)
  let u := towerLevel g (n+1)
  refine ⟨(ordinary m).shapiro χ u,?_,System.Kummer.restrict hg (n+1)⟩
  intro hzero
  have hu : u = 0 := (ordinary m).shapiro_injective χ hσ (hzero.trans (map_zero _).symm)
  have h2 : (Jsys m).HLevel χ ((2:ℕ) • P) (n+1) x := by
    obtain ⟨R,f,hR,hf,rfl⟩ := he
    exact ⟨R,f,by rw [pow_succ',mul_smul,hR],hf,rfl⟩
  have h3 := (System.Kummer.restrict (hg.push G)) (n+1)
  have ee : (G.f (Q.val,act m σ Q.val)).1 = (2:ℕ) • P :=
    (geo_dual hm hl (rfl : (-1:ℚ) = -1) P).trans (two_nsmul P).symm
  rw [ee] at h3
  apply hx
  apply (h2.unique h3).trans
  change (Jsys m).shapiro χ (G.onSel u) = 0
  rw [hu,map_zero,map_zero]

theorem j_split_to_E (hm : m ≠ 0) (hl : m ≠ 1) (hσ : χ σ ≠ 1)
    {x : (Jsys m).HSel χ} (hx : x ≠ 0) (hs : Splits (Jsys m) χ x) :
    Test m χ := by
  obtain ⟨_,_,hP,h⟩ := (split_iff_level _).mp hs
  obtain ⟨y,hy,_,f,_,he,hf⟩ := j_level_to_E hm hl hσ hP hx h
  exact ⟨y,hy,f,hf,_,he.symm⟩

/-- Only one nonzero J class, even one of order two, needs the comparison.
One need NOT assume the old J class stays nonzero under the dual isogeny. -/
def OneJOrbit (m : ℚ) : Prop :=
  ∃ (T p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData T m p χ ∧
    ∃ (f : (Jsys m).hcycles χ) (U : Subgroup χ.ker) (_ : U.FiniteIndex),
      U.index • (Jsys m).hcls χ f ≠ 0 ∧ OrbitComparison f U

theorem OneJOrbit.toTest (h : OneJOrbit m) (s : Sample K ε m) : OneCompanion m := by
  obtain ⟨T,p,hp,χ,hc,f,U,hU,hn,hf⟩ := h
  obtain ⟨σ,hσ⟩ := hc.2.2.2.2.2.1
  exact ⟨T,p,hp,χ,hc,j_split_to_E s.gates.1.ne' s.gates.2.1.ne hσ hn
    (splits_of_subgroup hf.primitive)⟩

theorem threshold_J_orbit (h : Cofinal OneJOrbit) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 := by
  apply threshold_one
  intro N hN ε hε
  obtain ⟨m,s,hm⟩ := h N hN ε hε
  exact ⟨m,s,hm.toTest s⟩

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.j_level_to_E
#print axioms DotsCurve.Center.Receiver.j_split_to_E
#print axioms DotsCurve.Center.Receiver.OneJOrbit.toTest
#print axioms DotsCurve.Center.Receiver.threshold_J_orbit