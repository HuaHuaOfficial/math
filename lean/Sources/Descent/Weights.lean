import ReceiverBoundary

/-! Finite-orbit comparison at constant coefficients. This step takes
weighted geometric division data, not a global point or a Kummer tower.
The finite-level Heegner construction of the equality is not proved here. -/

noncomputable section
namespace DotsCurve.Center.Receiver
open AstraSelmer AddCommGroup Module
open scoped Classical DotsCurve.Center.System TensorProduct

variable {m : ℚ} {χ : Quad ℚ} {D : System} {U : Subgroup χ.ker}

theorem mod_smul {A : Type} [AddCommGroup A] {a : A} {n : ℤ}
    (ha : n • a = 0) (w : ℤ) : w • a = (w % n) • a := by
  calc
    _ = (w % n + n * (w / n)) • a := by rw [Int.emod_add_mul_ediv]
    _ = _ := by rw [add_smul,mul_comm,mul_smul,ha,smul_zero,add_zero]

/-- The subgroup may move with the layer. No group action law for the
chosen reindexings is necessary. Weights need only agree modulo the
denominator. The comparison may be made after any surjective inflation
and up to an arbitrary cochain coboundary. -/
def OrbitComparison (f : D.hcycles χ) (U : Subgroup χ.ker) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (B : Type) (r : B → U)
    (n : ℕ) (R : I → D.A) (w : I → ℤ) (t : B → Equiv.Perm I) (b : D.A),
    Function.Surjective r ∧
    (∀ s i, D.ρ (r s).val.val ((2:ℤ)^n • R i) = (2:ℤ)^n • R (t s i)) ∧
    (∀ s i, w (t s i) % (2:ℤ)^n = w i % (2:ℤ)^n) ∧
    ∀ s, f.val (r s).val.val = D.ρ (r s).val.val b - b +
      ∑ i, w i • (D.ρ (r s).val.val (R i) - R (t s i))

theorem OrbitComparison.primitive {f : D.hcycles χ} (h : OrbitComparison f U) :
    OnSubgroup f U := by
  obtain ⟨I,hI,B,r,n,R,w,t,b,hs,he,hw,hf⟩ := h
  let v (i : I) := w i % (2:ℤ)^n
  refine ⟨b + ∑ i, v i • R i,?_⟩
  intro σ hσ
  obtain ⟨s,hg⟩ := hs ⟨σ,hσ⟩
  have hg' : (r s).val = σ := congrArg Subtype.val hg
  rw [←hg',hf s]
  have hdiv (i : I) : (2:ℤ)^n • (D.ρ (r s).val.val (R i) - R (t s i)) = 0 := by
    rw [smul_sub,←map_zsmul,he s i,sub_self]
  have hwt (i : I) :
      w i • (D.ρ (r s).val.val (R i) - R (t s i)) =
      D.ρ (r s).val.val (v i • R i) - v (t s i) • R (t s i) := by
    rw [mod_smul (hdiv i),smul_sub,map_zsmul]
    unfold v
    rw [hw]
  simp_rw [hwt]
  have hh : (∑ i, v (t s i) • R (t s i)) = ∑ i, v i • R i :=
    Equiv.sum_comp (t s) (fun i => v i • R i)
  rw [Finset.sum_sub_distrib,hh,map_add,map_sum]
  abel

theorem OrbitComparison.test {f : (ordinary m).hcycles χ} [U.FiniteIndex]
    (h : OrbitComparison f U) (hne : U.index • (ordinary m).hcls χ f ≠ 0) :
    Test m χ := test_of_subgroup h.primitive hne

/-- The genuine centre may be compared using different finite orbits,
different weights and different extensions at each precision. -/
def OrbitTower (g : Tate ((ordinary m).HSel χ)) : Prop :=
  ∀ n : ℕ, ∃ (k : ℕ) (f : (ordinary m).hcycles χ)
    (U : Subgroup χ.ker) (_ : U.FiniteIndex) (q : ℕ),
    Odd q ∧ U.index ∣ q * 2^k ∧ (ordinary m).hcls χ f = towerLevel g (n+k) ∧
    OrbitComparison f U

theorem OrbitTower.toDefect {g : Tate ((ordinary m).HSel χ)} (h : OrbitTower g) :
    DefectTest g := by
  intro n
  obtain ⟨k,f,U,hU,q,ho,hi,he,hf⟩ := h n
  exact ⟨k,f,U,hU,q,ho,hi,he,hf.primitive⟩

def OneOrbit (m : ℚ) : Prop :=
  ∃ (T p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData T m p χ ∧
    ∃ (f : (ordinary m).hcycles χ) (U : Subgroup χ.ker) (_ : U.FiniteIndex),
      U.index • (ordinary m).hcls χ f ≠ 0 ∧ OrbitComparison f U

theorem threshold_orbit (h : Cofinal OneOrbit) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 := by
  apply threshold_one
  intro N hN ε hε
  obtain ⟨m,s,T,p,hp,χ,hc,f,U,hU,hn,hf⟩ := h N hN ε hε
  exact ⟨m,s,T,p,hp,χ,hc,hf.test hn⟩

end DotsCurve.Center.Receiver
#print axioms DotsCurve.Center.Receiver.OrbitComparison.primitive
#print axioms DotsCurve.Center.Receiver.OrbitComparison.test
#print axioms DotsCurve.Center.Receiver.OrbitTower.toDefect
#print axioms DotsCurve.Center.Receiver.threshold_orbit