import ReciprocalSums.TameSymbols.Cup

/-!
# Scalar characters and twisted cochains at finite Artin precision

The coefficient ring is the ordinary power series ring over 𝔽₂. All
conditions below refer only to the indicated coefficients, allowing
arbitrary lifts of truncated series to the power series ring.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower PowerSeries Filter
open scoped Classical Topology
abbrev PS := PowerSeries (ZMod 2)
variable {K : Type} [Field K] {P c : Γ K → PS}

def ActTo (n : ℕ) (P : Γ K → PS) : Prop :=
  (∀ σ, coeff 0 (P σ)=1) ∧
  ∀ i ≤ n, Loc (fun σ => coeff i (P σ)) ∧
    ∀ σ τ, coeff i (P (σ*τ))=coeff i (P σ * P τ)

def CocTo (n : ℕ) (P c : Γ K → PS) : Prop :=
  ∀ i ≤ n, Loc (fun σ => coeff i (c σ)) ∧
    ∀ σ τ, coeff i (c (σ*τ))=coeff i (c σ + P σ * c τ)

theorem mul0 (a b : PS) : coeff 0 (a*b)=coeff 0 a*coeff 0 b := by
  rw [coeff_zero_eq_constantCoeff,map_mul]

theorem mul1 (a b : PS) : coeff 1 (a*b)=coeff 0 a*coeff 1 b+coeff 1 a*coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a*coeff j b)]
  simp [Finset.sum_range_succ]

theorem mul2 (a b : PS) : coeff 2 (a*b)=coeff 0 a*coeff 2 b+coeff 1 a*coeff 1 b+
    coeff 2 a*coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a*coeff j b)]
  simp [Finset.sum_range_succ]

theorem mul3 (a b : PS) : coeff 3 (a*b)=coeff 0 a*coeff 3 b+coeff 1 a*coeff 2 b+
    coeff 2 a*coeff 1 b+coeff 3 a*coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a*coeff j b)]
  simp [Finset.sum_range_succ]

theorem mul4 (a b : PS) : coeff 4 (a*b)=coeff 0 a*coeff 4 b+coeff 1 a*coeff 3 b+
    coeff 2 a*coeff 2 b+coeff 3 a*coeff 1 b+coeff 4 a*coeff 0 b := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i a*coeff j b)]
  simp [Finset.sum_range_succ]

theorem coc_constant {n m : ℕ} (hp : ActTo n P) (hc : CocTo m P c) :
    CharOn ⊤ (fun σ => coeff 0 (c σ)) := by
  refine ⟨(hc 0 (Nat.zero_le _)).1,?_⟩
  intro σ _ τ _
  dsimp only
  rw [(hc 0 (Nat.zero_le _)).2,map_add,mul0,hp.1,one_mul]

theorem coc_cup {n m : ℕ} {χ ψ : Quad K} (hp : ActTo n P) (hc : CocTo m P c)
    (hm : 1 ≤ m) (hx : ∀ σ, coeff 1 (P σ)=bits χ σ)
    (hy : ∀ σ, coeff 0 (c σ)=bits ψ σ) : CupZero χ ψ := by
  refine ⟨_,(hc 1 hm).1,?_⟩
  intro σ _ τ _
  dsimp only
  rw [(hc 1 hm).2,map_add,mul1,hp.1,one_mul,hx,hy]
  exact (by decide : ∀ a b d : ZMod 2, d=a+b-(a+(b+d))) _ _ _

end ReciprocalSums.TameSymbols
