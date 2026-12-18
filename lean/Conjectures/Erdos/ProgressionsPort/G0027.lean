import Conjectures.Erdos.ProgressionsPort.G0023
import Conjectures.Erdos.ProgressionsPort.G0024
import Conjectures.Erdos.ProgressionsPort.G0025

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.SquarefreePolynomialPermutation
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def squarefreePermute (e : ι ≃ κ) :
    SquarefreePolynomial ι L ≃ₗ[ℚ] SquarefreePolynomial κ L :=
  squarefreePolynomialEquiv.trans
    ((LinearEquiv.funCongrLeft ℚ L (SquarefreeIndex.permute e).symm).trans
      squarefreePolynomialEquiv.symm)

theorem squarefreePermute_coefficient (e : ι ≃ κ) (x : SquarefreePolynomial ι L)
    (a : SquarefreeIndex κ) :
    squarefreePolynomialEquiv (squarefreePermute e x) a =
      squarefreePolynomialEquiv x ((SquarefreeIndex.permute e).symm a) := by
  change squarefreePolynomialEquiv (squarefreePolynomialEquiv.symm _) a = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem squarefreePermute_monomial (e : ι ≃ κ) (a : SquarefreeIndex ι) (v : L) :
    squarefreePermute e (squarefreeMonomial a v) =
      squarefreeMonomial (SquarefreeIndex.permute e a) v := by
  apply squarefreePolynomialEquiv.injective
  ext b
  obtain ⟨b, rfl⟩ := (SquarefreeIndex.permute e).surjective b
  rw [squarefreePermute_coefficient, Equiv.symm_apply_apply]
  by_cases h : a = b
  · subst b
    rw [squarefreePolynomialEquiv_monomial_self, squarefreePolynomialEquiv_monomial_self]
  · rw [squarefreePolynomialEquiv_monomial_ne a b h,
      squarefreePolynomialEquiv_monomial_ne _ _
        (fun he => h ((SquarefreeIndex.permute e).injective he))]

theorem squarefreePermute_symm_apply (e : ι ≃ κ) (x : SquarefreePolynomial ι L) :
    squarefreePermute e.symm (squarefreePermute e x) = x := by
  apply squarefreePolynomialEquiv.injective
  ext a
  rw [squarefreePermute_coefficient, squarefreePermute_coefficient]
  change squarefreePolynomialEquiv x
    ((SquarefreeIndex.permute e).symm (SquarefreeIndex.permute e a)) = _
  rw [Equiv.symm_apply_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHQuotientChart
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s H : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem eq_one_of_subgroup_grid_of_small_coordinates (e : Basis ι ℝ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Γ)
    (hsmall : ∀ i, |e.repr g.coord i| < 1 / (l : ℝ)) : g = 1 := by
  apply ext
  apply e.equivFun.injective
  simpa only [coord_one, map_zero] using
    eq_zero_of_mem_realDenominatorGrid_of_abs_lt hl (hgrid g hg) hsmall

variable [IsScalarTower ℚ ℝ L]
  [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]

theorem quotient_coordinate_injOn_of_radius
    (e : Basis ι ℝ L) (c : ι → ι → ι → ℚ)
    (hstructure : ∀ i j k, algebraMap ℚ ℝ (c i j k) = e.repr ⁅e i, e j⁆ k)
    (hc : ∀ i j k, RationalHeightLE (c i j k) H)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hgrid : ∀ g ∈ Γ, e.equivFun g.coord ∈ realDenominatorGrid l)
    {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hsep : bchBoxCoordinateBound s (Fintype.card ι) H 1 * (2 * r) < 1 / (l : ℝ))
    (z : NilpotentLieBCHGroup L s hnil) :
    Set.InjOn (fun v : ι → ℝ => (QuotientGroup.mk (z * (basisHomeomorph e).symm v) : _ ⧸ Γ))
      {v | ∀ i, |v i| ≤ r} := by
  intro x hx y hy hxy
  let u := (basisHomeomorph (hnil := hnil) e).symm x
  let v := (basisHomeomorph (hnil := hnil) e).symm y
  have hu : e.equivFun u.coord = x := (basisHomeomorph (hnil := hnil) e).apply_symm_apply x
  have hv : e.equivFun v.coord = y := (basisHomeomorph (hnil := hnil) e).apply_symm_apply y
  have hur (i) : |e.repr u.coord i| ≤ r := by simpa only [← hu, Basis.equivFun_apply] using hx i
  have hvr (i) : |e.repr v.coord i| ≤ r := by simpa only [← hv, Basis.equivFun_apply] using hy i
  have hmem : u⁻¹ * v ∈ Γ := by
    have h := QuotientGroup.eq.mp hxy
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using h
  have hone : u⁻¹ * v = 1 := by
    apply eq_one_of_subgroup_grid_of_small_coordinates e Γ l hl hgrid _ hmem
    intro k
    have hbound := lieBCH_sub_coordinates_bound e c hstructure hc hnil (-u.coord) (-v.coord)
      (B := 1) (δ := 2 * r) le_rfl (by positivity)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using (hur i).trans hr1)
      (fun i => by simpa only [map_neg, Finsupp.neg_apply, abs_neg] using (hvr i).trans hr1)
      (fun i => by
        simp only [map_neg, Finsupp.neg_apply, neg_sub_neg]
        exact (abs_sub _ _).trans (by linarith [hur i, hvr i])) k
    simpa only [coord_mul, coord_inv, neg_neg] using hbound.trans_lt hsep
  have huv : u = v := inv_mul_eq_one.mp hone
  exact hu.symm.trans ((congrArg (fun g => e.equivFun g.coord) huv).trans hv)

end Erdos3.NilpotentLieBCHGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquarefreeAdaptedLieAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

theorem squarefreeAdapted_lie_mem (x y : SquarefreePolynomial ι L)
    (hx : x ∈ F.squarefreeAdaptedModule π) (hy : y ∈ F.squarefreeAdaptedModule π) :
    ⁅x, y⁆ ∈ F.squarefreeAdaptedModule π := by
  classical
  rw [← sum_squarefreeMonomial x, ← sum_squarefreeMonomial y, sum_lie_sum]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  by_cases ha : a.val = 0
  · rw [(hx a).2 ha, map_zero, zero_lie]
    exact (F.squarefreeAdaptedModule π).zero_mem
  by_cases hb : b.val = 0
  · rw [(hy b).2 hb, map_zero, lie_zero]
    exact (F.squarefreeAdaptedModule π).zero_mem
  by_cases hab : Disjoint a.val.support b.val.support
  · rw [squarefreeMonomial_lie_disjoint a b hab]
    apply F.squarefreeMonomial_mem_adapted π
    · change a.val + b.val ≠ 0
      intro he
      apply ha
      ext i
      have hi := congrArg (fun c : ι →₀ ℕ => c i) he
      simp only [Finsupp.add_apply, Finsupp.zero_apply] at hi ⊢
      omega
    · change ⁅squarefreePolynomialEquiv x a, squarefreePolynomialEquiv y b⁆ ∈
        F.layer (blockDegree π (a.val + b.val))
      rw [blockDegree_add]
      exact F.lie_mem (hx a).1 (hy b).1
  · rw [squarefreeMonomial_lie_overlap a b hab]
    exact (F.squarefreeAdaptedModule π).zero_mem

noncomputable def squarefreeAdaptedSubalgebra : LieSubalgebra ℚ (SquarefreePolynomial ι L) :=
  { F.squarefreeAdaptedModule π with
    lie_mem' := fun hx hy => F.squarefreeAdapted_lie_mem π _ _ hx hy }

abbrev SquarefreeAlgebra := ↥(F.squarefreeAdaptedSubalgebra π)

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SquarefreeSupportPermutation
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def squarefreeSupportModule (P : SquarefreeIndex ι → Prop) :
    Submodule ℚ (SquarefreePolynomial ι L) where
  carrier := {x | ∀ a, ¬P a → squarefreePolynomialEquiv x a = 0}
  zero_mem' := by
    intro a _
    exact congrFun (map_zero squarefreePolynomialEquiv) a
  add_mem' := by
    intro x y hx hy a ha
    rw [map_add, Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' := by
    intro r x hx a ha
    rw [map_smul, Pi.smul_apply, hx a ha, smul_zero]

theorem mem_squarefreeSupportModule (P : SquarefreeIndex ι → Prop)
    (x : SquarefreePolynomial ι L) :
    x ∈ squarefreeSupportModule P ↔ ∀ a, ¬P a → squarefreePolynomialEquiv x a = 0 := Iff.rfl

theorem squarefreeSupportModule_mono {P Q : SquarefreeIndex ι → Prop}
    (h : ∀ a, P a → Q a) :
    squarefreeSupportModule (L := L) P ≤ squarefreeSupportModule Q := by
  intro x hx a ha
  exact hx a (fun hp => ha (h a hp))

theorem squarefreeSupportModule_eq_top {P : SquarefreeIndex ι → Prop}
    (h : ∀ a, P a) : squarefreeSupportModule (L := L) P = ⊤ := by
  apply top_unique
  intro x _ a ha
  exact False.elim (ha (h a))

theorem squarefreeSupportModule_eq_bot {P : SquarefreeIndex ι → Prop}
    (h : ∀ a, ¬P a) : squarefreeSupportModule (L := L) P = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply squarefreePolynomialEquiv.injective
  ext a
  exact hx a (h a)

theorem squarefreeMonomial_mem_support {P : SquarefreeIndex ι → Prop}
    (a : SquarefreeIndex ι) (ha : P a) (v : L) :
    squarefreeMonomial a v ∈ squarefreeSupportModule P := by
  intro b hb
  exact squarefreePolynomialEquiv_monomial_ne a b
    (fun he => hb (he ▸ ha)) v

end Erdos3

end

section

namespace Erdos3

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

theorem squarefreePermute_mem_support_iff (e : ι ≃ κ)
    (P : SquarefreeIndex ι → Prop) (Q : SquarefreeIndex κ → Prop)
    (hPQ : ∀ a, Q (SquarefreeIndex.permute e a) ↔ P a) (x : SquarefreePolynomial ι L) :
    squarefreePermute e x ∈ squarefreeSupportModule Q ↔ x ∈ squarefreeSupportModule P := by
  constructor
  · intro hx a ha
    have hq : ¬Q (SquarefreeIndex.permute e a) := fun h => ha ((hPQ a).mp h)
    have hz := hx (SquarefreeIndex.permute e a) hq
    simpa only [squarefreePermute_coefficient, Equiv.symm_apply_apply] using hz
  · intro hx b hb
    rw [squarefreePermute_coefficient]
    apply hx
    intro hp
    apply hb
    have hq := (hPQ ((SquarefreeIndex.permute e).symm b)).mpr hp
    simpa only [Equiv.apply_symm_apply] using hq

omit [Fintype ι] [Fintype κ] in
theorem SquarefreeIndex.permutedBound_le_iff (e : ι ≃ κ) (c : ι → ℕ) (a : SquarefreeIndex ι) :
    (fun j => c (e.symm j)) ≤ (fun j => (permute e a).val j) ↔
      c ≤ (fun i => a.val i) := by
  constructor
  · intro h i
    simpa only [permute_apply, Equiv.symm_apply_apply] using h (e i)
  · intro h j
    exact h (e.symm j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealSquarefreeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

noncomputable def realSquarefreePolynomialEquiv :
    (ℝ ⊗[ℚ] SquarefreePolynomial ι L) ≃ₗ[ℝ] (SquarefreeIndex ι → ℝ ⊗[ℚ] L) := by
  classical
  exact ((squarefreePolynomialEquiv (ι := ι) (L := L)).baseChange ℚ ℝ _ _).trans
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : SquarefreeIndex ι => L))

theorem realSquarefreePolynomialEquiv_tmul (r : ℝ) (x : SquarefreePolynomial ι L)
    (c : SquarefreeIndex ι) :
    realSquarefreePolynomialEquiv (r ⊗ₜ[ℚ] x) c = r ⊗ₜ[ℚ] squarefreePolynomialEquiv x c := rfl

theorem realSquarefreeMonomial_self (a : SquarefreeIndex ι) (x : ℝ ⊗[ℚ] L) :
    realSquarefreePolynomialEquiv ((squarefreeMonomial a).baseChange ℝ x) a = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, realSquarefreePolynomialEquiv_tmul,
      squarefreePolynomialEquiv_monomial_self]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

theorem realSquarefreeMonomial_ne (a c : SquarefreeIndex ι) (hac : a ≠ c) (x : ℝ ⊗[ℚ] L) :
    realSquarefreePolynomialEquiv ((squarefreeMonomial a).baseChange ℝ x) c = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, realSquarefreePolynomialEquiv_tmul,
      squarefreePolynomialEquiv_monomial_ne a c hac, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy, add_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreeRankSunflower
noncomputable section
namespace OAI

section

namespace Erdos3

variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

structure DegreeRankLieFiltration (s r : ℕ) where
  rank_le_degree : r ≤ s
  layer : ℕ → ℕ → Submodule ℚ L
  lex_antitone : ∀ {d e i j}, d < e ∨ d = e ∧ i ≤ j → layer e j ≤ layer d i
  one_eq_top : layer 1 0 = ⊤
  rank_zero_eq_one : ∀ d, layer d 0 = layer d 1
  overshoot : ∀ d i, d < i → layer d i = layer (d + 1) 0
  lie_mem : ∀ {d e i j} {x y : L}, x ∈ layer d i → y ∈ layer e j →
    ⁅x, y⁆ ∈ layer (d + e) (i + j)
  terminal : layer s (r + 1) = ⊥

namespace DegreeRankLieFiltration

variable {L} {s r : ℕ} (F : DegreeRankLieFiltration L s r)

theorem degree_antitone (i : ℕ) : Antitone (fun d => F.layer d i) := by
  intro d e hde
  rcases lt_or_eq_of_le hde with h | rfl
  · exact F.lex_antitone (Or.inl h)
  · exact le_rfl

theorem rank_antitone (d : ℕ) : Antitone (F.layer d) := by
  intro i j hij
  exact F.lex_antitone (Or.inr ⟨rfl, hij⟩)

theorem zero_eq_top : F.layer 0 0 = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.degree_antitone 0 (by omega)

theorem layer_eq_bot_of_past_top {d i : ℕ} (h : s < d ∨ s = d ∧ r < i) :
    F.layer d i = ⊥ := by
  apply bot_unique
  apply le_trans (b := F.layer s (r + 1))
  · apply F.lex_antitone
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, by omega⟩
  · exact F.terminal.le

def associatedDegree : NilpotentLieFiltration L s where
  layer d := F.layer d 0
  antitone := F.degree_antitone 0
  one_eq_top := F.one_eq_top
  lie_mem hx hy := F.lie_mem hx hy
  terminal := F.layer_eq_bot_of_past_top (Or.inl (by omega))

@[simp] theorem associatedDegree_layer (d : ℕ) : F.associatedDegree.layer d = F.layer d 0 := rfl

theorem layer_le_associatedDegree (d i : ℕ) : F.layer d i ≤ F.associatedDegree.layer d :=
  F.rank_antitone d (Nat.zero_le i)

end DegreeRankLieFiltration

namespace NilpotentLieFiltration

variable {L} {s : ℕ} (F : NilpotentLieFiltration L s)

def canonicalDegreeRank : DegreeRankLieFiltration L s s where
  rank_le_degree := le_rfl
  layer := F.rankLayer
  lex_antitone := F.rankLayer_lex_antitone
  one_eq_top := by rw [F.rankLayer_zero, F.one_eq_top]
  rank_zero_eq_one d := by rw [F.rankLayer_zero, F.rankLayer_one]
  overshoot d i h := by rw [F.rankLayer_eq_next_of_degree_lt_rank h, F.rankLayer_zero]
  lie_mem := F.rankLayer_lie_mem
  terminal := F.rankLayer_top_terminal (s + 1) (by omega)

@[simp] theorem canonicalDegreeRank_associatedDegree_layer (d : ℕ) :
    F.canonicalDegreeRank.associatedDegree.layer d = F.layer d := F.rankLayer_zero d

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {ι : Type*} [Nonempty ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s r : ℕ}

def pi (F : ∀ i, DegreeRankLieFiltration (L i) s r) :
    DegreeRankLieFiltration (∀ i, L i) s r where
  rank_le_degree := (F (Classical.choice inferInstance)).rank_le_degree
  layer d j := Submodule.pi Set.univ (fun i => (F i).layer d j)
  lex_antitone h := Submodule.pi_mono (fun i _ => (F i).lex_antitone h)
  one_eq_top := by simp only [one_eq_top, Submodule.pi_top]
  rank_zero_eq_one d := by simp only [rank_zero_eq_one]
  overshoot d j h := congrArg (Submodule.pi Set.univ)
    (funext (fun i => (F i).overshoot d j h))
  lie_mem hx hy i hi := (F i).lie_mem (hx i hi) (hy i hi)
  terminal := by simp only [terminal, Submodule.pi_univ_bot]

@[simp] theorem mem_pi_layer (F : ∀ i, DegreeRankLieFiltration (L i) s r)
    (d j : ℕ) (x : ∀ i, L i) :
    x ∈ (pi F).layer d j ↔ ∀ i, x i ∈ (F i).layer d j := by
  simp [pi, Submodule.mem_pi]

theorem pi_associatedDegree (F : ∀ i, DegreeRankLieFiltration (L i) s r) :
    (pi F).associatedDegree = NilpotentLieFiltration.pi (fun i => (F i).associatedDegree) := rfl

def piLayerEquiv (F : ∀ i, DegreeRankLieFiltration (L i) s r) (d j : ℕ) :
    (∀ i, (F i).layer d j) ≃ₗ[ℚ] (pi F).layer d j where
  toFun x := ⟨fun i => x i, (mem_pi_layer F d j _).mpr (fun i => (x i).property)⟩
  invFun x i := ⟨x.val i, (mem_pi_layer F d j _).mp x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def rankFlag (n : ℕ) : Submodule ℚ L := F.layer (n / (s + 1)) (n % (s + 1))

theorem rankFlag_antitone : Antitone F.rankFlag := by
  intro i j hij
  have hd : i / (s + 1) ≤ j / (s + 1) := Nat.div_le_div_right hij
  rcases lt_or_eq_of_le hd with h | h
  · exact F.lex_antitone (Or.inl h)
  · apply F.lex_antitone (Or.inr ⟨h, ?_⟩)
    have hi := Nat.mod_add_div i (s + 1)
    have hj := Nat.mod_add_div j (s + 1)
    rw [h] at hi
    omega

@[simp] theorem rankFlag_zero : F.rankFlag 0 = ⊤ := by
  simpa only [rankFlag, Nat.zero_div, Nat.zero_mod] using F.zero_eq_top

theorem rankFlag_mul (d : ℕ) : F.rankFlag (d * (s + 1)) = F.layer d 0 := by
  simp [rankFlag, Nat.mul_mod_left]

theorem rankFlag_terminal : F.rankFlag ((s + 1) * (s + 1)) = ⊥ := by
  rw [F.rankFlag_mul]
  exact F.layer_eq_bot_of_past_top (Or.inl (by omega))

theorem rankFlag_lie_mem {n : ℕ} {x y : L} (hy : y ∈ F.rankFlag n) :
    ⁅x, y⁆ ∈ F.rankFlag (n + 1) := by
  have hx : x ∈ F.layer 1 0 := by simp only [F.one_eq_top, Submodule.mem_top]
  have hbr : ⁅x, y⁆ ∈ F.layer (n / (s + 1) + 1) (n % (s + 1)) := by
    simpa only [add_comm 1, zero_add] using F.lie_mem hx hy
  have hzero : ⁅x, y⁆ ∈ F.layer (n / (s + 1) + 1) 0 :=
    F.rank_antitone _ (Nat.zero_le _) hbr
  rw [← F.rankFlag_mul] at hzero
  apply F.rankFlag_antitone _ hzero
  have hmod : n % (s + 1) < s + 1 := Nat.mod_lt n (by omega)
  have heq := Nat.mod_add_div n (s + 1)
  rw [add_mul, one_mul, Nat.mul_comm (n / (s + 1)) (s + 1)]
  omega

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (F : NilpotentLieFiltration L s) (G : DegreeRankLieFiltration M t r)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ d, ∀ x ∈ F.layer d, φ x ∈ G.layer d 0)

include hφ in
theorem FilteredLieTree.map_eval_mem_degreeRank {d k : ℕ} (a : FilteredLieTree F d k) :
    φ a.eval ∈ G.layer d k := by
  induction a with
  | leaf hd x hx =>
    rw [FilteredLieTree.eval_leaf, ← G.rank_zero_eq_one]
    exact hφ _ x hx
  | bracket a b ha hb =>
    rw [FilteredLieTree.eval_bracket, φ.map_lie]
    exact G.lie_mem ha hb

include hφ in
theorem NilpotentLieFiltration.map_rankLayer {d k : ℕ} {x : L}
    (hx : x ∈ F.rankLayer d k) : φ x ∈ G.layer d k := by
  have hle : F.rankLayer d k ≤ (G.layer d k).comap φ.toLinearMap := by
    apply sup_le
    · intro y hy
      exact G.lex_antitone (Or.inl (Nat.lt_succ_self d)) (hφ (d + 1) y hy)
    · apply Submodule.span_le.mpr
      rintro y ⟨n, hn, a, rfl⟩
      exact G.rank_antitone d hn (a.map_eval_mem_degreeRank F G φ hφ)
  exact hle hx

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def rankSubgroup (d r : ℕ) : Subgroup F.Group :=
  NilpotentLieBCHGroup.subgroup (F.rankIdeal d r).toLieSubalgebra

@[simp] theorem mem_rankSubgroup (d r : ℕ) (x : F.Group) :
    x ∈ F.rankSubgroup d r ↔ x.coord ∈ F.rankLayer d r := Iff.rfl

theorem rankSubgroup_normal (d r : ℕ) : (F.rankSubgroup d r).Normal :=
  NilpotentLieBCHGroup.subgroup_ideal_normal (F.rankIdeal d r)

theorem rankSubgroup_le_subgroup (d r : ℕ) : F.rankSubgroup d r ≤ F.subgroup d :=
  fun _ hx => F.rankLayer_le_layer d r hx

theorem rankSubgroup_zero (d : ℕ) : F.rankSubgroup d 0 = F.subgroup d := by
  ext x
  change x.coord ∈ F.rankLayer d 0 ↔ x.coord ∈ F.layer d
  rw [F.rankLayer_zero]

theorem rankSubgroup_one (d : ℕ) : F.rankSubgroup d 1 = F.subgroup d := by
  ext x
  change x.coord ∈ F.rankLayer d 1 ↔ x.coord ∈ F.layer d
  rw [F.rankLayer_one]

theorem rankSubgroup_lex_antitone {d e r t : ℕ} (h : d < e ∨ d = e ∧ r ≤ t) :
    F.rankSubgroup e t ≤ F.rankSubgroup d r := fun _ hx => F.rankLayer_lex_antitone h hx

theorem rankSubgroup_overshoot {d r : ℕ} (h : d < r) :
    F.rankSubgroup d r = F.subgroup (d + 1) := by
  ext x
  change x.coord ∈ F.rankLayer d r ↔ x.coord ∈ F.layer (d + 1)
  rw [F.rankLayer_eq_next_of_degree_lt_rank h]

theorem rankSubgroup_commutator_mem {d e r t : ℕ} {x y : F.Group}
    (hx : x ∈ F.rankSubgroup d r) (hy : y ∈ F.rankSubgroup e t) :
    x * y * x⁻¹ * y⁻¹ ∈ F.rankSubgroup (d + e) (r + t) :=
  NilpotentLieBCHGroup.commutator_mem_ideal (F.rankIdeal (d + e) (r + t)) x y
    (F.rankLayer_lie_mem hx hy)

theorem rankSubgroup_eq_bot_of_degree_gt {d : ℕ} (hd : s < d) (r : ℕ) :
    F.rankSubgroup d r = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply NilpotentLieBCHGroup.ext
  change x.coord = 0
  have h := (F.mem_rankSubgroup d r x).mp hx
  simpa only [F.rankLayer_eq_bot_of_degree_gt hd r, Submodule.mem_bot] using h

theorem rankSubgroup_top_terminal : F.rankSubgroup s (s + 1) = ⊥ := by
  rw [F.rankSubgroup_overshoot (by omega), F.subgroup_terminal]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def polynomialFiltration : DegreeRankLieFiltration (VectorPolynomial σ ℚ L) s r where
  rank_le_degree := F.rank_le_degree
  layer d i := coefficientSubmodule (F.layer d i)
  lex_antitone := fun h _ hp α => F.lex_antitone h (hp α)
  one_eq_top := by
    apply top_unique
    intro p _ α
    rw [F.one_eq_top]
    trivial
  rank_zero_eq_one d := by rw [F.rank_zero_eq_one]
  overshoot d i hi := by rw [F.overshoot d i hi]
  lie_mem := by
    intro d e i j p q hp hq
    apply (eval_mem_iff_coefficients (F.layer (d + e) (i + j)) ⁅p, q⁆).mp
    intro t
    have hp' := (eval_mem_iff_coefficients (F.layer d i) p).mpr hp t
    have hq' := (eval_mem_iff_coefficients (F.layer e j) q).mpr hq t
    change evalLie t ⁅p, q⁆ ∈ F.layer (d + e) (i + j)
    rw [LieHom.map_lie]
    exact F.lie_mem hp' hq'
  terminal := by
    apply bot_unique
    intro p hp
    change p = 0
    apply coefficients.injective
    ext α
    simpa only [F.terminal, Submodule.mem_bot, map_zero, Finsupp.zero_apply] using hp α

@[simp] theorem polynomialFiltration_layer (d i : ℕ) :
    (F.polynomialFiltration (σ := σ)).layer d i = coefficientSubmodule (F.layer d i) := rfl

theorem monomial_mem_polynomialFiltration (d i : ℕ) (α : σ →₀ ℕ) {x : L}
    (hx : x ∈ F.layer d i) :
    monomial (R := ℚ) α x ∈ (F.polynomialFiltration (σ := σ)).layer d i :=
  monomial_mem_coefficientSubmodule (F.layer d i) α hx

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem lieTreeEval_mem (v : I → L) (d k : I → ℕ)
    (hv : ∀ i, v i ∈ F.layer (d i) (k i)) (a : FreeMagma I) :
    lieTreeEval v a ∈ F.layer (lieTreeWeight d a) (lieTreeWeight k a) := by
  induction a using FreeMagma.rec with
  | of i => exact hv i
  | mul a b ha hb => exact F.lie_mem ha hb

theorem lieTreeEval_mem_length (v : I → L) (d : I → ℕ)
    (hv : ∀ i, v i ∈ F.layer (d i) 1) (a : FreeMagma I) :
    lieTreeEval v a ∈ F.layer (lieTreeWeight d a) a.length := by
  induction a using FreeMagma.rec with
  | of i => exact hv i
  | mul a b ha hb => exact F.lie_mem ha hb

theorem lieTreeEval_sub_mem (v w : I → L) (d : I → ℕ)
    (hv : ∀ i, v i ∈ F.layer (d i) 1) (hw : ∀ i, w i ∈ F.layer (d i) 1)
    (hvw : ∀ i, v i - w i ∈ F.layer (d i) 2) (a : FreeMagma I) :
    lieTreeEval v a - lieTreeEval w a ∈
      F.layer (lieTreeWeight d a) (a.length + 1) := by
  induction a using FreeMagma.rec with
  | of i => exact hvw i
  | mul a b ha hb =>
    have h₁ := F.lie_mem ha (F.lieTreeEval_mem_length v d hv b)
    have h₂ := F.lie_mem (F.lieTreeEval_mem_length w d hw a) hb
    have heq : lieTreeEval v (a.mul b) - lieTreeEval w (a.mul b) =
        ⁅lieTreeEval v a - lieTreeEval w a, lieTreeEval v b⁆ +
          ⁅lieTreeEval w a, lieTreeEval v b - lieTreeEval w b⁆ := by
      simp only [lieTreeEval, sub_lie, lie_sub]
      abel
    rw [heq]
    apply Submodule.add_mem
    · simpa only [lieTreeWeight, FreeMagma.length, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using h₁
    · simpa only [lieTreeWeight, FreeMagma.length, Nat.add_assoc] using h₂

theorem top_lieTreeEval_congr (v w : I → L) (d : I → ℕ)
    (hv : ∀ i, v i ∈ F.layer (d i) 1) (hw : ∀ i, w i ∈ F.layer (d i) 1)
    (hvw : ∀ i, v i - w i ∈ F.layer (d i) 2) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r) :
    lieTreeEval v a = lieTreeEval w a := by
  have h := F.lieTreeEval_sub_mem v w d hv hw hvw a
  rw [hd, hr, F.terminal, Submodule.mem_bot] at h
  exact sub_eq_zero.mp h

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem rankFlag_encode (i j : ℕ) (hj : j ≤ s) :
    F.rankFlag (i * (s + 1) + j) = F.layer i j := by
  have hA : 0 < s + 1 := by omega
  have hjA : j < s + 1 := by omega
  unfold rankFlag
  rw [Nat.mul_comm i (s + 1), Nat.mul_add_div hA, Nat.div_eq_of_lt hjA,
    add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hjA]

theorem rankFlag_encode_lt (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s) :
    i * (s + 1) + j < (s + 1) * (s + 1) := by
  have h := Nat.mul_le_mul_right (s + 1) hi
  nlinarith

theorem rankFlag_decode_lt {k : ℕ} (hk : k < (s + 1) * (s + 1)) :
    k / (s + 1) ≤ s ∧ k % (s + 1) ≤ s := by
  have hA : 0 < s + 1 := by omega
  have hdiv := (Nat.div_lt_iff_lt_mul hA).mpr hk
  have hmod : k % (s + 1) < s + 1 := Nat.mod_lt k hA
  omega

theorem layer_eq_rankFlag (i j : ℕ) :
    ∃ k : Fin ((s + 1) * (s + 1) + 1), F.layer i j = F.rankFlag k.val := by
  by_cases hi : i ≤ s
  · by_cases hj : j ≤ s
    · exact ⟨⟨i * (s + 1) + j, by have := rankFlag_encode_lt i j hi hj; omega⟩,
        (F.rankFlag_encode i j hj).symm⟩
    · rw [F.overshoot i j (by omega)]
      refine ⟨⟨(i + 1) * (s + 1), ?_⟩, (F.rankFlag_mul (i + 1)).symm⟩
      have h := Nat.mul_le_mul_right (s + 1) (show i + 1 ≤ s + 1 by omega)
      omega
  · refine ⟨⟨(s + 1) * (s + 1), by omega⟩, ?_⟩
    rw [F.rankFlag_terminal, F.layer_eq_bot_of_past_top (Or.inl (by omega))]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def higherHorizontalKernel (i : ℕ) : Submodule ℚ (F.layer i 1) :=
  (F.layer i 2).comap (F.layer i 1).subtype

abbrev HigherHorizontal (i : ℕ) := (F.layer i 1) ⧸ F.higherHorizontalKernel i

def higherHorizontalMk (i : ℕ) : F.layer i 1 →ₗ[ℚ] F.HigherHorizontal i :=
  (F.higherHorizontalKernel i).mkQ

theorem higherHorizontalMk_eq (i : ℕ) (x y : F.layer i 1) :
    F.higherHorizontalMk i x = F.higherHorizontalMk i y ↔ x.val - y.val ∈ F.layer i 2 :=
  Submodule.Quotient.eq (F.higherHorizontalKernel i)

theorem higherHorizontalMk_surjective (i : ℕ) : Function.Surjective (F.higherHorizontalMk i) :=
  (F.higherHorizontalKernel i).mkQ_surjective

noncomputable def higherHorizontalRepresentative (i : ℕ) (v : F.HigherHorizontal i) : F.layer i 1 := by
  classical
  exact if v = 0 then 0 else Classical.choose (F.higherHorizontalMk_surjective i v)

@[simp] theorem higherHorizontalRepresentative_zero (i : ℕ) :
    F.higherHorizontalRepresentative i 0 = 0 := by
  classical
  simp [higherHorizontalRepresentative]

theorem higherHorizontalMk_representative (i : ℕ) (v : F.HigherHorizontal i) :
    F.higherHorizontalMk i (F.higherHorizontalRepresentative i v) = v := by
  classical
  by_cases hv : v = 0
  · simp [higherHorizontalRepresentative, hv]
  · simpa [higherHorizontalRepresentative, hv] using
      Classical.choose_spec (F.higherHorizontalMk_surjective i v)

noncomputable def horizontalTreeValue (d : I → ℕ) (a : FreeMagma I)
    (v : ∀ i, F.HigherHorizontal (d i)) : L :=
  lieTreeEval (fun i => (F.higherHorizontalRepresentative (d i) (v i)).val) a

theorem horizontalTreeValue_mem (d : I → ℕ) (a : FreeMagma I)
    (v : ∀ i, F.HigherHorizontal (d i)) :
    F.horizontalTreeValue d a v ∈ F.layer (lieTreeWeight d a) a.length :=
  F.lieTreeEval_mem_length _ d (fun i => (F.higherHorizontalRepresentative (d i) (v i)).property) a

theorem horizontalTreeValue_mk (d : I → ℕ) (a : FreeMagma I)
    (hd : lieTreeWeight d a = s) (hr : a.length = r) (v : ∀ i, F.layer (d i) 1) :
    F.horizontalTreeValue d a (fun i => F.higherHorizontalMk (d i) (v i)) =
      lieTreeEval (fun i => (v i).val) a := by
  apply F.top_lieTreeEval_congr _ _ d
    (fun i => (F.higherHorizontalRepresentative (d i) (F.higherHorizontalMk (d i) (v i))).property)
    (fun i => (v i).property) _ a hd hr
  intro i
  exact (F.higherHorizontalMk_eq (d i) _ _).mp (F.higherHorizontalMk_representative _ _)

theorem horizontalTreeValue_zero_of_leaf (d : I → ℕ) (a : FreeMagma I)
    (v : ∀ i, F.HigherHorizontal (d i)) {i : I} (hi : i ∈ lieTreeSupport a)
    (hv : v i = 0) : F.horizontalTreeValue d a v = 0 := by
  apply lieTreeEval_eq_zero_of_leaf _ a hi
  simp only [hv, higherHorizontalRepresentative_zero, ZeroMemClass.coe_zero]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def fourHorizontalLayer (d : ℕ) : Submodule ℚ (Fin 4 → L) :=
  Submodule.pi Set.univ (fun _ => F.layer d 1)

theorem mem_fourHorizontalLayer (d : ℕ) (v : Fin 4 → L) :
    v ∈ F.fourHorizontalLayer d ↔ ∀ k, v k ∈ F.layer d 1 := by
  simp [fourHorizontalLayer, Submodule.mem_pi]

def fourHorizontalMap (d : ℕ) : F.fourHorizontalLayer d →ₗ[ℚ] (Fin 4 → F.HigherHorizontal d) where
  toFun v k := F.higherHorizontalMk d ⟨v.val k, (F.mem_fourHorizontalLayer d v.val).mp v.property k⟩
  map_add' x y := by
    funext k
    exact map_add (F.higherHorizontalMk d)
      ⟨x.val k, (F.mem_fourHorizontalLayer d x.val).mp x.property k⟩
      ⟨y.val k, (F.mem_fourHorizontalLayer d y.val).mp y.property k⟩
  map_smul' c x := by
    funext k
    exact map_smul (F.higherHorizontalMk d) c
      ⟨x.val k, (F.mem_fourHorizontalLayer d x.val).mp x.property k⟩

def fourHorizontalImage (K : LieSubalgebra ℚ (Fin 4 → L)) (d : ℕ) :
    Submodule ℚ (Fin 4 → F.HigherHorizontal d) :=
  (K.toSubmodule.comap (F.fourHorizontalLayer d).subtype).map (F.fourHorizontalMap d)

theorem mem_fourHorizontalImage (K : LieSubalgebra ℚ (Fin 4 → L)) (d : ℕ)
    (v : Fin 4 → F.HigherHorizontal d) :
    v ∈ F.fourHorizontalImage K d ↔
      ∃ w : F.fourHorizontalLayer d, w.val ∈ K ∧ F.fourHorizontalMap d w = v := Iff.rfl

theorem fourHorizontalImage_frequency {E : Type*} [AddCommGroup E] [Module ℚ E]
    (K : LieSubalgebra ℚ (Fin 4 → L)) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, (∀ k, x k ∈ F.layer s r) →
      η (x 0) + η (x 1) - η (x 2) - η (x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, Fin 4 → F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ F.fourHorizontalImage K (d i)) :
    η (F.horizontalTreeValue d a (fun i => v i 0)) +
      η (F.horizontalTreeValue d a (fun i => v i 1)) -
      η (F.horizontalTreeValue d a (fun i => v i 2)) -
      η (F.horizontalTreeValue d a (fun i => v i 3)) = 0 := by
  classical
  have hlift (i : I) := (F.mem_fourHorizontalImage K (d i) (v i)).mp (hv i)
  choose w hwK hwm using hlift
  let u (i : I) : Fin 4 → L := (w i).val
  let lifted (k : Fin 4) (i : I) : F.layer (d i) 1 :=
    ⟨u i k, (F.mem_fourHorizontalLayer (d i) (w i).val).mp (w i).property k⟩
  have hmap (k : Fin 4) :
      (fun i => F.higherHorizontalMk (d i) (lifted k i)) = (fun i => v i k) := by
    funext i
    exact congrFun (hwm i) k
  have hvalue (k : Fin 4) : F.horizontalTreeValue d a (fun i => v i k) = lieTreeEval u a k := by
    rw [← hmap k]
    exact (F.horizontalTreeValue_mk d a hd hr (lifted k)).trans (lieTreeEval_pi u a k).symm
  have htree : lieTreeEval u a ∈ K := by
    have hmem (t : FreeMagma I) : lieTreeEval u t ∈ K := by
      induction t using FreeMagma.rec with
      | of i => exact hwK i
      | mul a b ha hb => exact K.lie_mem ha hb
    exact hmem a
  have htop (k : Fin 4) : lieTreeEval u a k ∈ F.layer s r := by
    rw [lieTreeEval_pi]
    simpa only [hd, hr] using F.lieTreeEval_mem_length (fun i => u i k) d
      (fun i => (lifted k i).property) a
  rw [hvalue 0, hvalue 1, hvalue 2, hvalue 3]
  exact hK _ htree htop

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

variable {I L E : Type*} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup E] [Module ℚ E]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r)

theorem sunflower_horizontal_bracket
    (K : LieSubalgebra ℚ (Fin 4 → L)) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, (∀ k, x k ∈ F.layer s r) →
      η (x 0) + η (x 1) - η (x 2) - η (x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, F.HigherHorizontal (d i))
    (hv : ∀ i, v i ∈ fourFirstProjection (F.fourHorizontalImage K (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : v i ∈ fourDependentProjection (F.fourHorizontalImage K (d i)))
    (hvj : v j ∈ fourDependentProjection (F.fourHorizontalImage K (d j))) :
    η (F.horizontalTreeValue d a v) = 0 :=
  four_dependent_inputs_vanish (lieTreeSupport a) (F.horizontalTreeValue d a)
    (fun u k hk hu => F.horizontalTreeValue_zero_of_leaf d a u (i := k) hk hu)
    η (map_zero η) (fun k => F.fourHorizontalImage K (d k))
    (F.fourHorizontalImage_frequency K η hK d a hd hr) v hv i j hij hi hj hvi hvj

theorem sunflower_representative_bracket
    (K : LieSubalgebra ℚ (Fin 4 → L)) (η : L →ₗ[ℚ] E)
    (hK : ∀ x ∈ K, (∀ k, x k ∈ F.layer s r) →
      η (x 0) + η (x 1) - η (x 2) - η (x 3) = 0)
    (d : I → ℕ) (a : FreeMagma I) (hd : lieTreeWeight d a = s) (hr : a.length = r)
    (v : ∀ i, F.layer (d i) 1)
    (hv : ∀ i, F.higherHorizontalMk (d i) (v i) ∈
      fourFirstProjection (F.fourHorizontalImage K (d i)))
    (i j : I) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : F.higherHorizontalMk (d i) (v i) ∈
      fourDependentProjection (F.fourHorizontalImage K (d i)))
    (hvj : F.higherHorizontalMk (d j) (v j) ∈
      fourDependentProjection (F.fourHorizontalImage K (d j))) :
    η (lieTreeEval (fun i => (v i).val) a) = 0 := by
  have h := F.sunflower_horizontal_bracket K η hK d a hd hr
    (fun k => F.higherHorizontalMk (d k) (v k)) hv i j hij hi hj hvi hvj
  rwa [F.horizontalTreeValue_mk d a hd hr v] at h

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SquarefreeAlgebraCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound) (π : ι → σ)

noncomputable def squarefreeCoefficientLayer (a : SquarefreeIndex ι) : Submodule ℚ L := by
  classical
  exact if a.val = 0 then ⊥ else F.layer (blockDegree π a.val)

theorem mem_squarefreeCoefficientLayer (a : SquarefreeIndex ι) (v : L) :
    v ∈ F.squarefreeCoefficientLayer π a ↔
      v ∈ F.layer (blockDegree π a.val) ∧ (a.val = 0 → v = 0) := by
  classical
  by_cases ha : a.val = 0 <;> simp [squarefreeCoefficientLayer, ha, F.zero_eq_top]

noncomputable def squarefreeAlgebraEquiv :
    F.SquarefreeAlgebra π ≃ₗ[ℚ] ((a : SquarefreeIndex ι) → F.squarefreeCoefficientLayer π a) where
  toFun x a := ⟨squarefreePolynomialEquiv x.val a,
    (F.mem_squarefreeCoefficientLayer π a _).mpr (x.property a)⟩
  invFun f := ⟨squarefreePolynomialEquiv.symm (fun a => (f a).val), by
    intro a
    simpa only [LinearEquiv.apply_symm_apply] using
      (F.mem_squarefreeCoefficientLayer π a _).mp (f a).property⟩
  left_inv x := by
    apply Subtype.ext
    exact squarefreePolynomialEquiv.symm_apply_apply x.val
  right_inv f := by
    ext a
    exact congrFun (squarefreePolynomialEquiv.apply_symm_apply (fun b => (f b).val)) a
  map_add' x y := by
    ext a
    exact congrFun (map_add squarefreePolynomialEquiv x.val y.val) a
  map_smul' r x := by
    ext a
    exact congrFun (map_smul squarefreePolynomialEquiv r x.val) a

theorem squarefreeAlgebraEquiv_apply (x : F.SquarefreeAlgebra π) (a : SquarefreeIndex ι) :
    (F.squarefreeAlgebraEquiv π x a).val = squarefreePolynomialEquiv x.val a := rfl

instance squarefreeAlgebraFiniteDimensional [FiniteDimensional ℚ L] :
    FiniteDimensional ℚ (F.SquarefreeAlgebra π) :=
  FiniteDimensional.of_injective (F.squarefreeAlgebraEquiv π).toLinearMap
    (F.squarefreeAlgebraEquiv π).injective

theorem squarefreeAlgebra_finrank [FiniteDimensional ℚ L] :
    Module.finrank ℚ (F.SquarefreeAlgebra π) =
      ∑ a : SquarefreeIndex ι, Module.finrank ℚ (F.squarefreeCoefficientLayer π a) := by
  rw [(F.squarefreeAlgebraEquiv π).finrank_eq, Module.finrank_pi_fintype]

theorem squarefreeAlgebra_finrank_le [FiniteDimensional ℚ L] :
    Module.finrank ℚ (F.SquarefreeAlgebra π) ≤
      2 ^ Fintype.card ι * Module.finrank ℚ L := by
  rw [F.squarefreeAlgebra_finrank π]
  calc
    _ ≤ ∑ _a : SquarefreeIndex ι, Module.finrank ℚ L :=
      Finset.sum_le_sum fun a _ => (F.squarefreeCoefficientLayer π a).finrank_le
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_squarefreeIndex, Nat.cast_id]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.SquarefreeSupportBracket
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem squarefreeSupportModule_lie_mem {P Q R : SquarefreeIndex ι → Prop}
    (h : ∀ a b (hab : Disjoint a.val.support b.val.support),
      P a → Q b → R (a.disjointAdd b hab))
    {x y : SquarefreePolynomial ι L}
    (hx : x ∈ squarefreeSupportModule P) (hy : y ∈ squarefreeSupportModule Q) :
    ⁅x, y⁆ ∈ squarefreeSupportModule R := by
  classical
  rw [← sum_squarefreeMonomial x, ← sum_squarefreeMonomial y, sum_lie_sum]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  by_cases ha : P a
  · by_cases hb : Q b
    · by_cases hab : Disjoint a.val.support b.val.support
      · rw [squarefreeMonomial_lie_disjoint a b hab]
        exact squarefreeMonomial_mem_support _ (h a b hab ha hb) _
      · rw [squarefreeMonomial_lie_overlap a b hab]
        exact (squarefreeSupportModule R).zero_mem
    · rw [hy b hb, map_zero, lie_zero]
      exact (squarefreeSupportModule R).zero_mem
  · rw [hx a ha, map_zero, zero_lie]
    exact (squarefreeSupportModule R).zero_mem

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealBlockPolynomialEval
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def blockMonomial (π : ι → σ) (a : σ → ℕ) : L →ₗ[ℚ] SquarefreePolynomial ι L := by
  classical
  exact squarefreePolynomialEquiv.symm.toLinearMap.comp
    (LinearMap.pi fun c : SquarefreeIndex ι => if blockDegree π c.val = a then LinearMap.id else 0)

theorem blockMonomial_coefficient [DecidableEq σ] (π : ι → σ) (a : σ → ℕ)
    (x : L) (c : SquarefreeIndex ι) :
    squarefreePolynomialEquiv (blockMonomial π a x) c =
      if blockDegree π c.val = a then x else 0 := by
  classical
  simp only [blockMonomial, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split_ifs <;> rfl

noncomputable def factorialBlockMonomial (π : ι → σ) (a : σ → ℕ) :
    L →ₗ[ℚ] SquarefreePolynomial ι L :=
  (multidegreeFactorial a : ℚ) • blockMonomial π a

theorem factorialBlockMonomial_coefficient [DecidableEq σ] (π : ι → σ) (a : σ → ℕ)
    (x : L) (c : SquarefreeIndex ι) :
    squarefreePolynomialEquiv (factorialBlockMonomial π a x) c =
      if blockDegree π c.val = a then (multidegreeFactorial a : ℚ) • x else 0 := by
  simp only [factorialBlockMonomial, LinearMap.smul_apply, map_smul, Pi.smul_apply,
    blockMonomial_coefficient, smul_ite, smul_zero]

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def blockPolynomialEval (π : ι → σ) (p : VectorPolynomial σ ℚ L)
    (x : σ → ℚ) : SquarefreePolynomial ι L :=
  ∑ a ∈ (coefficients p).support,
    (a.prod fun i n => x i ^ n) • factorialBlockMonomial π (fun i => a i) (coefficients p a)

theorem blockPolynomialEval_coefficient (π : ι → σ) (p : VectorPolynomial σ ℚ L)
    (x : σ → ℚ) (c : SquarefreeIndex ι) :
    squarefreePolynomialEquiv (blockPolynomialEval π p x) c =
      ((blockExponent π c.val).prod fun i n => x i ^ n) •
        ((multidegreeFactorial (blockDegree π c.val) : ℚ) •
          coefficients p (blockExponent π c.val)) := by
  classical
  simp only [blockPolynomialEval, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single (blockExponent π c.val)]
  · simp only [factorialBlockMonomial_coefficient, blockExponent_apply, ite_true]
  · intro a _ ha
    rw [factorialBlockMonomial_coefficient]
    have hca : blockDegree π c.val ≠ (fun i => a i) := by
      intro h
      apply ha
      ext i
      exact (congrFun h i).symm
    rw [ite_eq_right hca, smul_zero]
  · intro hc
    rw [Finsupp.notMem_support_iff.mp hc, map_zero, map_zero, Pi.zero_apply, smul_zero]

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct BigOperators

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

theorem realFactorialBlockMonomial_coefficient [DecidableEq σ] (π : ι → σ) (a : σ → ℕ)
    (x : ℝ ⊗[ℚ] L) (c : SquarefreeIndex ι) :
    realSquarefreePolynomialEquiv ((factorialBlockMonomial π a).baseChange ℝ x) c =
      if blockDegree π c.val = a then (multidegreeFactorial a : ℚ) • x else 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, realSquarefreePolynomialEquiv_tmul,
      factorialBlockMonomial_coefficient]
    by_cases h : blockDegree π c.val = a
    · simp only [h, ite_true, TensorProduct.tmul_smul]
    · simp only [h, ite_false, TensorProduct.tmul_zero]
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy]
    split_ifs <;> simp only [smul_add, add_zero]

noncomputable def realBlockPolynomialEval (π : ι → σ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (x : σ → ℚ) : ℝ ⊗[ℚ] SquarefreePolynomial ι L :=
  ∑ a ∈ (coefficients p).support,
    (a.prod fun i n => x i ^ n) • (factorialBlockMonomial π (fun i => a i)).baseChange ℝ (coefficients p a)

theorem realBlockPolynomialEval_coefficient (π : ι → σ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (x : σ → ℚ) (c : SquarefreeIndex ι) :
    realSquarefreePolynomialEquiv (realBlockPolynomialEval π p x) c =
      ((blockExponent π c.val).prod fun i n => x i ^ n) •
        ((multidegreeFactorial (blockDegree π c.val) : ℚ) •
          coefficients p (blockExponent π c.val)) := by
  classical
  simp only [realBlockPolynomialEval, map_sum, Finset.sum_apply, map_rat_smul, Pi.smul_apply]
  rw [Finset.sum_eq_single (blockExponent π c.val)]
  · simp only [realFactorialBlockMonomial_coefficient, blockExponent_apply, ite_true]
  · intro a _ ha
    rw [realFactorialBlockMonomial_coefficient]
    have hca : blockDegree π c.val ≠ (fun i => a i) := by
      intro h
      apply ha
      ext i
      exact (congrFun h i).symm
    rw [ite_eq_right hca, smul_zero]
  · intro hc
    rw [Finsupp.notMem_support_iff.mp hc, map_zero, map_zero, Pi.zero_apply, smul_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BoundedAdaptedBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem span_inter_eq_of_spanning_family {η : Type*} (P : Submodule K V)
    (v : η → P) (hspan : Submodule.span K (Set.range v) = ⊤)
    (S : Set V) (hv : ∀ i, (v i : V) ∈ S) :
    Submodule.span K (S ∩ (P : Set V)) = P := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ hx => hx.2)
  · have hmap := congrArg (Submodule.map P.subtype) hspan
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hmap
    conv_lhs => rw [← hmap]
    apply Submodule.span_mono
    rintro x ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨hv i, (v i).property⟩

theorem exists_sorted_flag_basis_from_spanning_set [FiniteDimensional K V] {n : ℕ}
    (P : Fin n → Submodule K V) (hP : Antitone P) (S : Set V)
    (hS : Submodule.span K S = ⊤)
    (hspan : ∀ i, Submodule.span K (S ∩ (P i : Set V)) = P i) :
    ∃ (e : Basis (Fin (finrank K V)) K V) (w : Fin (finrank K V) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ n) ∧ (∀ j, e j ∈ S) ∧
      ∀ i, P i = Submodule.span K (e '' {j | i.val < w j}) := by
  classical
  obtain ⟨B, hBS, hBli, hBspan, T, hT, hTB, hTspan⟩ :=
    exists_nested_independent_spanning_sets n P S hP hspan
  have hsp : ⊤ ≤ Submodule.span K (Set.range ((↑) : B → V)) := by
    simp only [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hBspan, hS, le_refl]
  let b : Basis B K V := Basis.mk hBli.linearIndependent_restrict hsp
  let : Finite B := Module.Finite.finite_basis b
  let : Fintype B := Fintype.ofFinite B
  let ρ : B ≃ Fin (finrank K V) := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let u : Fin (finrank K V) → ℕ := fun j => nestedSupportWeight T (ρ.symm j).val
  let σ := Tuple.sort u
  let e := b.reindex (ρ.trans σ.symm)
  let w : Fin (finrank K V) → ℕ := fun j => u (σ j)
  have he (j : Fin (finrank K V)) : e j = (ρ.symm (σ j)).val := by
    simp [e, b, Basis.reindex_apply]
  refine ⟨e, w, Tuple.monotone_sort u, fun j => nestedSupportWeight_le T _, ?_, ?_⟩
  · intro j
    rw [he]
    exact hBS (ρ.symm (σ j)).property
  · intro i
    rw [← hTspan i]
    congr 1
    ext x
    constructor
    · intro hx
      let k : B := ⟨x, hTB i hx⟩
      refine ⟨σ.symm (ρ k), ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, w, u, Equiv.apply_symm_apply,
          Equiv.symm_apply_apply] using (mem_nestedSupport_iff T hT i x).mp hx
      · simp only [he, Equiv.apply_symm_apply, Equiv.symm_apply_apply, k]
    · rintro ⟨j, hj, rfl⟩
      rw [he]
      exact (mem_nestedSupport_iff T hT i _).mpr hj

end Erdos3

end

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}

def basisTail (e : Basis (Fin d) ℚ L) (i : ℕ) : Submodule ℚ L where
  carrier := {x | ∀ j : Fin d, j.val < i → e.repr x j = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro j hj
    simp only [map_add, Finsupp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' c x hx := by
    intro j hj
    simp only [map_smul, Finsupp.smul_apply, hx j hj, smul_zero]

theorem basisTail_antitone (e : Basis (Fin d) ℚ L) : Antitone (basisTail e) :=
  fun _ _ hij _ hx k hk => hx k (lt_of_lt_of_le hk hij)

theorem basisTail_zero (e : Basis (Fin d) ℚ L) : basisTail e 0 = ⊤ := by
  apply top_unique
  intro x _ j hj
  omega

theorem basisTail_terminal (e : Basis (Fin d) ℚ L) : basisTail e d = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply e.repr.injective
  ext j
  simpa only [map_zero, Finsupp.zero_apply] using hx j j.isLt

theorem basisTail_eq_span (e : Basis (Fin d) ℚ L) (i : ℕ) :
    basisTail e i = Submodule.span ℚ (e '' {j : Fin d | i ≤ j.val}) := by
  ext x
  rw [e.mem_span_image]
  constructor
  · intro hx j hj
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (hx j (Nat.lt_of_not_ge h))
  · intro hx j hj
    by_contra h
    exact (not_le_of_gt hj) (hx (Finsupp.mem_support_iff.mpr h))

theorem basis_mem_tail (e : Basis (Fin d) ℚ L) (j : Fin d) {i : ℕ} (hij : i ≤ j.val) :
    e j ∈ basisTail e i := by
  rw [basisTail_eq_span]
  exact Submodule.subset_span ⟨j, hij, rfl⟩

theorem mem_basisTail_succ_iff (e : Basis (Fin d) ℚ L) (j : Fin d) (x : L) :
    x ∈ basisTail e (j.val + 1) ↔ x ∈ basisTail e j.val ∧ e.repr x j = 0 := by
  constructor
  · intro hx
    exact ⟨basisTail_antitone e (Nat.le_succ j.val) hx, hx j (Nat.lt_succ_self j.val)⟩
  · rintro ⟨hx, hj⟩ k hk
    by_cases hkj : k = j
    · simpa only [hkj] using hj
    · apply hx k
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega

theorem sub_coordinate_mem_tail (e : Basis (Fin d) ℚ L) (j : Fin d) {x : L}
    (hx : x ∈ basisTail e j.val) :
    x - e.repr x j • e j ∈ basisTail e (j.val + 1) := by
  classical
  intro k hk
  by_cases hkj : k = j
  · subst k
    simp
  · have hlt : k.val < j.val := by
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega
    simp only [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
      hx k hlt, Basis.repr_self, Finsupp.single_eq_of_ne hkj, smul_zero, sub_zero]

def IsCentralLieBasis (e : Basis (Fin d) ℚ L) : Prop :=
  ∀ (j : Fin d) (a : L), ⁅a, e j⁆ ∈ basisTail e (j.val + 1)

namespace IsCentralLieBasis

variable {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
include he

theorem lie_mem_tail_succ (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i) :
    ⁅a, b⁆ ∈ basisTail e (i + 1) := by
  classical
  rw [← e.sum_repr b, lie_sum]
  apply Submodule.sum_mem
  intro j _
  rw [lie_smul]
  by_cases hj : j.val < i
  · rw [hb j hj, zero_smul]
    exact (basisTail e (i + 1)).zero_mem
  · exact (basisTail e (i + 1)).smul_mem _
      (basisTail_antitone e (Nat.add_le_add_right (Nat.le_of_not_gt hj) 1) (he j a))

def tailIdeal (i : ℕ) : LieIdeal ℚ L :=
  { basisTail e i with
    lie_mem := by
      intro a b hb
      exact basisTail_antitone e (Nat.le_succ i) (he.lie_mem_tail_succ i a hb) }

theorem coordinate_lie_eq_zero (i j k : Fin d) (hkj : k.val ≤ j.val) :
    e.repr ⁅e i, e j⁆ k = 0 := he j (e i) k (Nat.lt_succ_of_le hkj)

end IsCentralLieBasis

theorem centralLieBasis_of_sorted_filtration {s : ℕ} (F : NilpotentLieFiltration L s)
    (e : Basis (Fin d) ℚ L) (w : Fin d → ℕ) (hw : Monotone w)
    (hlayer : ∀ i, F.layer i = Submodule.span ℚ (e '' {j | i ≤ w j})) :
    IsCentralLieBasis e := by
  intro j a
  have ha : a ∈ F.layer 1 := by simp [F.one_eq_top]
  have hj : e j ∈ F.layer (w j) := by
    rw [hlayer]
    exact Submodule.subset_span ⟨j, by simp, rfl⟩
  have hbr := F.lie_mem ha hj
  rw [hlayer] at hbr
  rw [basisTail_eq_span]
  apply Submodule.span_mono (Set.image_mono ?_) hbr
  intro k hk
  change j.val + 1 ≤ k.val
  change 1 + w j ≤ w k at hk
  by_contra h
  have hkj : k ≤ j := by change k.val ≤ j.val; omega
  have hweight := hw hkj
  omega

end Erdos3

end

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d n : ℕ}

theorem finite_flag_weight_le (P : ℕ → Submodule ℚ L) (e : Basis (Fin d) ℚ L)
    (w : Fin d → ℕ) (hn : P n = ⊥)
    (hspan : P n = Submodule.span ℚ (e '' {j | n < w j})) (j : Fin d) : w j ≤ n := by
  by_contra h
  have hj : e j ∈ P n := by
    rw [hspan]
    exact Submodule.subset_span ⟨j, Nat.lt_of_not_ge h, rfl⟩
  rw [hn] at hj
  exact e.ne_zero j (by simpa only [Submodule.mem_bot] using hj)

theorem centralLieBasis_of_finite_flag (P : ℕ → Submodule ℚ L)
    (e : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hzero : P 0 = ⊤) (hterminal : P n = ⊥)
    (hstep : ∀ i, ∀ {x y : L}, y ∈ P i → ⁅x, y⁆ ∈ P (i + 1))
    (hw : Monotone w)
    (hspan : ∀ i : Fin (n + 1), P i.val = Submodule.span ℚ (e '' {j | i.val < w j})) :
    IsCentralLieBasis e := by
  intro j a
  have hjn : w j ≤ n := finite_flag_weight_le P e w hterminal (hspan ⟨n, by omega⟩) j
  have hbr : ⁅a, e j⁆ ∈ P (w j) := by
    cases hweight : w j with
    | zero => simp only [hzero, Submodule.mem_top]
    | succ k =>
        apply hstep k
        rw [hspan ⟨k, by omega⟩]
        exact Submodule.subset_span ⟨j, by change k < w j; omega, rfl⟩
  rw [hspan ⟨w j, by omega⟩] at hbr
  rw [basisTail_eq_span]
  apply Submodule.span_mono (Set.image_mono ?_) hbr
  intro k hk
  change j.val + 1 ≤ k.val
  change w j < w k at hk
  by_contra h
  have hkj : k ≤ j := by change k.val ≤ j.val; omega
  exact (not_lt_of_ge (hw hkj)) hk

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

include F

omit [FiniteDimensional ℚ L] in
theorem layer_eq_span_of_weighted_flag {d : ℕ} (e : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
    (hbound : ∀ j, w j ≤ s + 1)
    (hlayer : ∀ i : Fin (s + 1),
      F.layer (i.val + 1) = Submodule.span ℚ (e '' {j | i.val < w j})) :
    ∀ i, F.layer i = Submodule.span ℚ (e '' {j | i ≤ w j}) := by
  intro i
  cases i with
  | zero =>
      have hzero : F.layer 0 = ⊤ := by
        apply top_unique
        rw [← F.one_eq_top]
        exact F.antitone (by omega)
      simp only [hzero, Nat.zero_le, Set.ofPred_true, Set.image_univ, e.span_eq]
  | succ i =>
      by_cases hi : i < s + 1
      · simpa only [Nat.succ_le_iff] using hlayer ⟨i, hi⟩
      · have htail : F.layer (i + 1) = ⊥ := by
          apply bot_unique
          simpa only [F.terminal] using F.antitone (show s + 1 ≤ i + 1 by omega)
        have hempty : {j | i + 1 ≤ w j} = (∅ : Set (Fin d)) := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have := hbound j
          omega
        rw [htail, hempty, Set.image_empty, Submodule.span_empty]

theorem exists_sorted_adapted_basis :
    ∃ (e : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ s + 1) ∧
      ∀ i, F.layer i = Submodule.span ℚ (e '' {j | i ≤ w j}) := by
  let P : Fin (s + 1) → Submodule ℚ L := fun i => F.layer (i.val + 1)
  have hP : Antitone P := fun i j hij => F.antitone (Nat.add_le_add_right hij 1)
  obtain ⟨e, w, hw, hbound, hlayer⟩ := exists_sorted_weighted_flag_basis P hP
  exact ⟨e, w, hw, hbound, F.layer_eq_span_of_weighted_flag e w hbound hlayer⟩

theorem exists_central_basis :
    ∃ e : Basis (Fin (finrank ℚ L)) ℚ L, IsCentralLieBasis e := by
  obtain ⟨e, w, hw, _, hlayer⟩ := F.exists_sorted_adapted_basis
  exact ⟨e, centralLieBasis_of_sorted_filtration F e w hw hlayer⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

noncomputable def weightCut {d : ℕ} (w : Fin d → ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun j => w j ≤ k)).card

theorem weightCut_le {d : ℕ} (w : Fin d → ℕ) (k : ℕ) : weightCut w k ≤ d := by
  classical
  simpa only [weightCut, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_le (s := (Finset.univ : Finset (Fin d))) (p := fun j => w j ≤ k))

theorem weight_gt_iff_cut_le {d : ℕ} (w : Fin d → ℕ) (hw : Monotone w) (k : ℕ) (j : Fin d) :
    k < w j ↔ weightCut w k ≤ j.val := by
  classical
  let A := Finset.univ.filter (fun i => w i ≤ k)
  constructor
  · intro hj
    have hA : A ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      have hiw : w i ≤ k := (Finset.mem_filter.mp hi).2
      by_contra h
      have := hw (le_of_not_gt h)
      omega
    have hcard := Finset.card_le_card hA
    simpa only [A, Fin.card_Iio, weightCut] using hcard
  · intro hj
    by_contra h
    have hjw : w j ≤ k := le_of_not_gt h
    have hA : Finset.Iic j ⊆ A := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hw (Finset.mem_Iic.mp hi)).trans hjw⟩
    have hcard := Finset.card_le_card hA
    rw [Fin.card_Iic] at hcard
    change j.val + 1 ≤ weightCut w k at hcard
    omega

theorem span_weight_gt_eq_basisTail {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ) (hw : Monotone w) (k : ℕ) :
    Submodule.span ℚ (b '' {j | k < w j}) = basisTail b (weightCut w k) := by
  rw [basisTail_eq_span]
  apply congrArg (Submodule.span ℚ)
  apply congrArg (fun S : Set (Fin d) => b '' S)
  ext j
  exact weight_gt_iff_cut_le w hw k j

end Erdos3

end

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {d : ℕ}

def realBasisTail (e : Basis (Fin d) ℝ L) (i : ℕ) : Submodule ℝ L where
  carrier := {x | ∀ j : Fin d, j.val < i → e.repr x j = 0}
  zero_mem' := by simp
  add_mem' hx hy := by
    intro j hj
    simp only [map_add, Finsupp.add_apply, hx j hj, hy j hj, zero_add]
  smul_mem' c x hx := by
    intro j hj
    simp only [map_smul, Finsupp.smul_apply, hx j hj, smul_zero]

theorem realBasisTail_antitone (e : Basis (Fin d) ℝ L) : Antitone (realBasisTail e) :=
  fun _ _ hij _ hx k hk => hx k (lt_of_lt_of_le hk hij)

theorem realBasisTail_zero (e : Basis (Fin d) ℝ L) : realBasisTail e 0 = ⊤ := by
  apply top_unique
  intro x _ j hj
  omega

theorem realBasisTail_terminal (e : Basis (Fin d) ℝ L) : realBasisTail e d = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  apply e.repr.injective
  ext j
  simpa only [map_zero, Finsupp.zero_apply] using hx j j.isLt

theorem realBasisTail_eq_span (e : Basis (Fin d) ℝ L) (i : ℕ) :
    realBasisTail e i = Submodule.span ℝ (e '' {j : Fin d | i ≤ j.val}) := by
  ext x
  rw [e.mem_span_image]
  constructor
  · intro hx j hj
    by_contra h
    exact (Finsupp.mem_support_iff.mp hj) (hx j (Nat.lt_of_not_ge h))
  · intro hx j hj
    by_contra h
    exact (not_le_of_gt hj) (hx (Finsupp.mem_support_iff.mpr h))

theorem real_basis_mem_tail (e : Basis (Fin d) ℝ L) (j : Fin d) {i : ℕ} (hij : i ≤ j.val) :
    e j ∈ realBasisTail e i := by
  rw [realBasisTail_eq_span]
  exact Submodule.subset_span ⟨j, hij, rfl⟩

theorem mem_realBasisTail_succ_iff (e : Basis (Fin d) ℝ L) (j : Fin d) (x : L) :
    x ∈ realBasisTail e (j.val + 1) ↔ x ∈ realBasisTail e j.val ∧ e.repr x j = 0 := by
  constructor
  · intro hx
    exact ⟨realBasisTail_antitone e (Nat.le_succ j.val) hx, hx j (Nat.lt_succ_self j.val)⟩
  · rintro ⟨hx, hj⟩ k hk
    by_cases hkj : k = j
    · simpa only [hkj] using hj
    · apply hx k
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega

theorem real_sub_coordinate_mem_tail (e : Basis (Fin d) ℝ L) (j : Fin d) {x : L}
    (hx : x ∈ realBasisTail e j.val) :
    x - e.repr x j • e j ∈ realBasisTail e (j.val + 1) := by
  classical
  intro k hk
  by_cases hkj : k = j
  · subst k
    simp
  · have hlt : k.val < j.val := by
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      omega
    simp only [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
      hx k hlt, Basis.repr_self, Finsupp.single_eq_of_ne hkj, smul_zero, sub_zero]

def IsRealCentralLieBasis (e : Basis (Fin d) ℝ L) : Prop :=
  ∀ (j : Fin d) (a : L), ⁅a, e j⁆ ∈ realBasisTail e (j.val + 1)

namespace IsRealCentralLieBasis

variable {e : Basis (Fin d) ℝ L} (he : IsRealCentralLieBasis e)
include he

theorem lie_mem_tail_succ (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i) :
    ⁅a, b⁆ ∈ realBasisTail e (i + 1) := by
  classical
  rw [← e.sum_repr b, lie_sum]
  apply Submodule.sum_mem
  intro j _
  rw [lie_smul]
  by_cases hj : j.val < i
  · rw [hb j hj, zero_smul]
    exact (realBasisTail e (i + 1)).zero_mem
  · exact (realBasisTail e (i + 1)).smul_mem _
      (realBasisTail_antitone e (Nat.add_le_add_right (Nat.le_of_not_gt hj) 1) (he j a))

noncomputable def tailIdeal [LieAlgebra ℚ L] [IsScalarTower ℚ ℝ L] (i : ℕ) : LieIdeal ℚ L :=
  { (realBasisTail e i).restrictScalars ℚ with
    lie_mem := by
      intro a b hb
      exact realBasisTail_antitone e (Nat.le_succ i) (he.lie_mem_tail_succ i a hb) }

theorem coordinate_lie_eq_zero (i j k : Fin d) (hkj : k.val ≤ j.val) :
    e.repr ⁅e i, e j⁆ k = 0 := he j (e i) k (Nat.lt_succ_of_le hkj)

end IsRealCentralLieBasis

end Erdos3

namespace Erdos3

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}

theorem IsCentralLieBasis.real_baseChange {e : Basis (Fin d) ℚ L}
    (he : IsCentralLieBasis e) : IsRealCentralLieBasis (e.baseChange ℝ) := by
  intro j a
  induction a using TensorProduct.inductionOn with
  | tmul r a =>
      intro k hk
      simp only [Basis.baseChange_apply, LieAlgebra.ExtendScalars.bracket_tmul,
        mul_one, Basis.baseChange_repr_tmul, he j a k hk, zero_smul]
  | add a b ha hb =>
      rw [add_lie]
      exact (realBasisTail (e.baseChange ℝ) (j.val + 1)).add_mem ha hb

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)

theorem exists_bounded_sorted_adapted_basis {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤) {H : ℕ}
    (hv : ∀ i j k, RationalHeightLE (e.repr (v i j : L) k) H) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ),
      Monotone w ∧ (∀ j, w j ≤ s + 1) ∧ IsCentralLieBasis b ∧
      (∀ j k, RationalHeightLE (e.repr (b j) k) H) ∧
      ∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j}) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let S : Set L := {x | ∀ k, RationalHeightLE (e.repr x k) H}
  let P : Fin (s + 1) → Submodule ℚ L := fun i => F.layer (i.val + 1)
  have hP : Antitone P := fun i j hij => F.antitone (Nat.add_le_add_right hij 1)
  have hSP (i : Fin (s + 1)) : Submodule.span ℚ (S ∩ (P i : Set L)) = P i :=
    span_inter_eq_of_spanning_family (P i) (v i) (hspan i) S (hv i)
  have hS : Submodule.span ℚ S = ⊤ := by
    apply top_unique
    calc
      ⊤ = P 0 := F.one_eq_top.symm
      _ = Submodule.span ℚ (S ∩ (P 0 : Set L)) := (hSP 0).symm
      _ ≤ Submodule.span ℚ S := Submodule.span_mono Set.inter_subset_left
  obtain ⟨b, w, hw, hbound, hbS, hbP⟩ :=
    exists_sorted_flag_basis_from_spanning_set P hP S hS hSP
  have hlayer := F.layer_eq_span_of_weighted_flag b w hbound hbP
  exact ⟨b, w, hw, hbound, centralLieBasis_of_sorted_filtration F b w hw hlayer, hbS, hlayer⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.BCHOrderedReduction
noncomputable section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he hnil

theorem bch_remainder_mem_tail (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i) :
    lieBCH s a b - (a + b) ∈ basisTail e (i + 1) :=
  lieBCH_sub_add_mem hnil (he.tailIdeal (i + 1)) a b (he.lie_mem_tail_succ i a hb)

theorem bch_low_coordinate (i : ℕ) (a : L) {b : L} (hb : b ∈ basisTail e i)
    (k : Fin d) (hk : k.val ≤ i) :
    e.repr (lieBCH s a b) k = e.repr a k + e.repr b k := by
  have h := he.bch_remainder_mem_tail hnil i a hb k (Nat.lt_succ_of_le hk)
  rw [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply] at h
  exact sub_eq_zero.mp h

theorem peel_mem_tail (j : Fin d) (g : NilpotentLieBCHGroup L s hnil)
    (hg : g.coord ∈ basisTail e j.val) :
    (((⟨e.repr g.coord j • e j⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * g).coord) ∈
      basisTail e (j.val + 1) := by
  change lieBCH s (-(e.repr g.coord j • e j)) g.coord ∈ _
  have herr := he.bch_remainder_mem_tail hnil j.val (-(e.repr g.coord j • e j)) hg
  have hlin : -(e.repr g.coord j • e j) + g.coord ∈ basisTail e (j.val + 1) := by
    simpa only [sub_eq_add_neg, add_comm] using sub_coordinate_mem_tail e j hg
  simpa only [sub_add_cancel] using (basisTail e (j.val + 1)).add_mem herr hlin

theorem leading_coordinate (j : Fin d) (t : ℚ) (r : NilpotentLieBCHGroup L s hnil)
    (hr : r.coord ∈ basisTail e (j.val + 1)) :
    e.repr (((⟨t • e j⟩ : NilpotentLieBCHGroup L s hnil) * r).coord) j = t := by
  change e.repr (lieBCH s (t • e j) r.coord) j = t
  rw [he.bch_low_coordinate hnil j.val (t • e j)
    (basisTail_antitone e (Nat.le_succ j.val) hr) j le_rfl]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, hr j (Nat.lt_succ_self j.val), add_zero]

end Erdos3.IsCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.OrderedBasisCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem mem_drop_finRange_iff {d i : ℕ} {j : Fin d} :
    j ∈ (List.finRange d).drop i ↔ i ≤ j.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k, hk, heq⟩
    have hval : i + k = j.val := by simpa using congrArg Fin.val heq
    omega
  · intro hij
    refine ⟨j.val - i, ?_, ?_⟩
    · simp only [List.length_finRange]
      omega
    · apply Fin.ext
      simp only [List.getElem_finRange, Fin.val_cast]
      omega

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def orderedBasisTailProduct (i : ℕ) (t : Fin d → ℚ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).drop i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

noncomputable def orderedBasisProduct (t : Fin d → ℚ) : NilpotentLieBCHGroup L s hnil :=
  orderedBasisTailProduct e hnil 0 t

theorem orderedBasisTailProduct_terminal {i : ℕ} (hi : d ≤ i) (t : Fin d → ℚ) :
    orderedBasisTailProduct e hnil i t = 1 := by
  simp only [orderedBasisTailProduct,
    List.drop_eq_nil_of_le (as := List.finRange d) (i := i) (by simpa using hi),
    List.map_nil, List.prod_nil]

theorem orderedBasisTailProduct_step (j : Fin d) (t : Fin d → ℚ) :
    orderedBasisTailProduct e hnil j.val t =
      (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil) * orderedBasisTailProduct e hnil (j.val + 1) t := by
  unfold orderedBasisTailProduct
  rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]

theorem orderedBasisTailProduct_congr (i : ℕ) {t u : Fin d → ℚ}
    (h : ∀ j : Fin d, i ≤ j.val → t j = u j) :
    orderedBasisTailProduct e hnil i t = orderedBasisTailProduct e hnil i u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  rw [h j (mem_drop_finRange_iff.mp hj)]

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem orderedBasisTailProduct_mem_tail (i : ℕ) (t : Fin d → ℚ) :
    (orderedBasisTailProduct e hnil i t).coord ∈ basisTail e i := by
  change orderedBasisTailProduct e hnil i t ∈
    NilpotentLieBCHGroup.subgroup (he.tailIdeal i).toLieSubalgebra
  unfold orderedBasisTailProduct
  apply list_prod_mem
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact (basisTail e i).smul_mem _ (basis_mem_tail e j (mem_drop_finRange_iff.mp hj))

theorem orderedBasisTailProduct_leading (j : Fin d) (t : Fin d → ℚ) :
    e.repr (orderedBasisTailProduct e hnil j.val t).coord j = t j := by
  rw [orderedBasisTailProduct_step]
  exact he.leading_coordinate hnil j (t j) _ (he.orderedBasisTailProduct_mem_tail hnil _ t)

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he

theorem exists_orderedBasisTailProduct_aux (k i : ℕ) (hik : i + k = d)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ basisTail e i) :
    ∃ t : Fin d → ℚ, orderedBasisTailProduct e hnil i t = g := by
  classical
  induction k generalizing i g with
  | zero =>
      have hi : i = d := by omega
      subst i
      refine ⟨fun _ => 0, ?_⟩
      rw [orderedBasisTailProduct_terminal e hnil le_rfl]
      apply NilpotentLieBCHGroup.ext
      have hz : g.coord = 0 := by
        simpa only [basisTail_terminal, Submodule.mem_bot] using hg
      exact hz.symm
  | succ k ih =>
      have hi : i < d := by omega
      let j : Fin d := ⟨i, hi⟩
      let c : ℚ := e.repr g.coord j
      let a : NilpotentLieBCHGroup L s hnil := ⟨c • e j⟩
      let r := a⁻¹ * g
      have hr : r.coord ∈ basisTail e (i + 1) := he.peel_mem_tail hnil j g hg
      obtain ⟨t, ht⟩ := ih (i + 1) (by omega) r hr
      let u := Function.update t j c
      have huj : u j = c := by simp [u]
      have hu : orderedBasisTailProduct e hnil (i + 1) u =
          orderedBasisTailProduct e hnil (i + 1) t := by
        apply orderedBasisTailProduct_congr
        intro l hl
        have hlj : l ≠ j := by
          intro h
          subst l
          change i + 1 ≤ i at hl
          omega
        exact Function.update_of_ne hlj ..
      refine ⟨u, ?_⟩
      change orderedBasisTailProduct e hnil j.val u = g
      rw [orderedBasisTailProduct_step, huj]
      change a * orderedBasisTailProduct e hnil (i + 1) u = g
      rw [hu, ht]
      exact mul_inv_cancel_left a g

theorem exists_orderedBasisTailProduct {i : ℕ} (hi : i ≤ d)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ basisTail e i) :
    ∃ t : Fin d → ℚ, orderedBasisTailProduct e hnil i t = g :=
  he.exists_orderedBasisTailProduct_aux hnil (d - i) i (Nat.add_sub_of_le hi) g hg

theorem orderedBasisProduct_surjective : Function.Surjective (orderedBasisProduct e hnil) := by
  intro g
  exact he.exists_orderedBasisTailProduct hnil (Nat.zero_le d) g (by simp [basisTail_zero])

theorem orderedBasisTailProduct_eq_of_product_eq {t u : Fin d → ℚ}
    (h : orderedBasisProduct e hnil t = orderedBasisProduct e hnil u)
    (i : ℕ) (hi : i ≤ d) :
    orderedBasisTailProduct e hnil i t = orderedBasisTailProduct e hnil i u := by
  induction i with
  | zero => exact h
  | succ i ih =>
      have hid : i < d := by omega
      let j : Fin d := ⟨i, hid⟩
      have ht := ih (by omega)
      change orderedBasisTailProduct e hnil j.val t =
        orderedBasisTailProduct e hnil j.val u at ht
      have hc : t j = u j := by
        have hc := congrArg (fun g => e.repr g.coord j) ht
        simpa only [he.orderedBasisTailProduct_leading hnil j] using hc
      rw [orderedBasisTailProduct_step, orderedBasisTailProduct_step, hc] at ht
      exact mul_left_cancel ht

theorem orderedBasisProduct_injective : Function.Injective (orderedBasisProduct e hnil) := by
  intro t u h
  funext j
  have ht := he.orderedBasisTailProduct_eq_of_product_eq hnil h j.val (Nat.le_of_lt j.isLt)
  have hc := congrArg (fun g => e.repr g.coord j) ht
  simpa only [he.orderedBasisTailProduct_leading hnil j] using hc

noncomputable def orderedBasisEquiv : (Fin d → ℚ) ≃ NilpotentLieBCHGroup L s hnil :=
  Equiv.ofBijective (orderedBasisProduct e hnil)
    ⟨he.orderedBasisProduct_injective hnil, he.orderedBasisProduct_surjective hnil⟩

theorem orderedBasisEquiv_apply (t : Fin d → ℚ) :
    he.orderedBasisEquiv hnil t = orderedBasisProduct e hnil t := rfl

theorem orderedBasisProduct_coordinates (g : NilpotentLieBCHGroup L s hnil) :
    orderedBasisProduct e hnil ((he.orderedBasisEquiv hnil).symm g) = g :=
  (he.orderedBasisEquiv hnil).apply_symm_apply g

end Erdos3.IsCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PowerIndexFromOrderedGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G : Type*} [Group G] {d : ℕ}

def orderedGroupTailProduct (a : Fin d → G) (i : ℕ) : G :=
  (((List.finRange d).drop i).map a).prod

def orderedGroupProduct (a : Fin d → G) : G := orderedGroupTailProduct a 0

def orderedZpowProduct (a : Fin d → G) (z : Fin d → ℤ) : G :=
  orderedGroupProduct (fun j => a j ^ z j)

theorem orderedGroupTailProduct_terminal (a : Fin d → G) {i : ℕ} (hi : d ≤ i) :
    orderedGroupTailProduct a i = 1 := by
  simp only [orderedGroupTailProduct,
    List.drop_eq_nil_of_le (as := List.finRange d) (i := i) (by simpa using hi),
    List.map_nil, List.prod_nil]

theorem orderedGroupTailProduct_step (a : Fin d → G) (j : Fin d) :
    orderedGroupTailProduct a j.val = a j * orderedGroupTailProduct a (j.val + 1) := by
  unfold orderedGroupTailProduct
  rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]

theorem orderedGroupTailProduct_congr (i : ℕ) {a b : Fin d → G}
    (h : ∀ j : Fin d, i ≤ j.val → a j = b j) :
    orderedGroupTailProduct a i = orderedGroupTailProduct b i := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  exact h j (mem_drop_finRange_iff.mp hj)

theorem orderedGroupProduct_map {H : Type*} [Group H] (f : G →* H) (a : Fin d → G) :
    f (orderedGroupProduct a) = orderedGroupProduct (fun j => f (a j)) := by
  simp only [orderedGroupProduct, orderedGroupTailProduct, List.drop_zero,
    map_list_prod, List.map_map, Function.comp_def]

theorem orderedZpowProduct_map {H : Type*} [Group H] (f : G →* H)
    (a : Fin d → G) (z : Fin d → ℤ) :
    f (orderedZpowProduct a z) = orderedZpowProduct (fun j => f (a j)) z := by
  simp only [orderedZpowProduct, orderedGroupProduct_map, map_zpow]

theorem orderedZpowProduct_mem (Γ : Subgroup G) (a : Fin d → G)
    (ha : ∀ j, a j ∈ Γ) (z : Fin d → ℤ) : orderedZpowProduct a z ∈ Γ := by
  apply list_prod_mem
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact Γ.zpow_mem (ha j) _

theorem exists_bounded_ordered_exponents (a : Fin d → G) (m : ℕ) (hm : 0 < m)
    (ha : ∀ j, a j ^ m = 1) (z : Fin d → ℤ) :
    ∃ r : Fin d → Fin m, orderedGroupProduct (fun j => a j ^ (r j).val) =
      orderedZpowProduct a z := by
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have hnonneg (j : Fin d) : 0 ≤ z j % (m : ℤ) := Int.emod_nonneg _ (ne_of_gt hmz)
  let r : Fin d → Fin m := fun j => ⟨(z j % (m : ℤ)).toNat, by
    have hlt := Int.emod_lt_of_pos (z j) hmz
    omega⟩
  refine ⟨r, ?_⟩
  unfold orderedZpowProduct
  apply congrArg orderedGroupProduct
  funext j
  rw [zpow_eq_zpow_emod' (z j) (ha j)]
  change a j ^ (z j % (m : ℤ)).toNat = a j ^ (z j % (m : ℤ))
  rw [← zpow_natCast, Int.toNat_of_nonneg (hnonneg j)]

end Erdos3

end

section

namespace Erdos3

variable {G : Type*} [Group G] {d : ℕ}

theorem powerSubgroup_index_le_of_ordered_generators (a : Fin d → G)
    (hgen : Function.Surjective (orderedZpowProduct a)) (m : ℕ) (hm : 0 < m) :
    (powerSubgroup G m).FiniteIndex ∧ (powerSubgroup G m).index ≤ m ^ d := by
  let Q := G ⧸ powerSubgroup G m
  let q : G →* Q := QuotientGroup.mk' _
  let f : (Fin d → Fin m) → Q := fun r => orderedGroupProduct (fun j => q (a j) ^ (r j).val)
  have hpow (j : Fin d) : q (a j) ^ m = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_powerSubgroup (a j) m)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z, rfl⟩ := hgen g
    obtain ⟨r, hr⟩ := exists_bounded_ordered_exponents (fun j => q (a j)) m hm hpow z
    refine ⟨r, ?_⟩
    change orderedGroupProduct (fun j => q (a j) ^ (r j).val) = q (orderedZpowProduct a z)
    rw [orderedZpowProduct_map]
    exact hr
  let : Finite Q := Finite.of_surjective f hf
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  change Nat.card Q ≤ m ^ d
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using
    Nat.card_le_card_of_surjective f hf

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeOrderedGenerators
noncomputable section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))

include he

def leadingCoordinateSubgroup (j : Fin d) : AddSubgroup ℚ where
  carrier := {q | ∃ g ∈ Γ, g.coord ∈ basisTail e j.val ∧ e.repr g.coord j = q}
  zero_mem' := ⟨1, Γ.one_mem, (basisTail e j.val).zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨g, hg, hgt, rfl⟩ ⟨h, hh, hht, rfl⟩
    refine ⟨g * h, Γ.mul_mem hg hh, ?_, ?_⟩
    · exact (NilpotentLieBCHGroup.subgroup (he.tailIdeal j.val).toLieSubalgebra).mul_mem hgt hht
    · exact he.bch_low_coordinate hnil j.val g.coord hht j le_rfl
  neg_mem' := by
    rintro a ⟨g, hg, hgt, rfl⟩
    exact ⟨g⁻¹, Γ.inv_mem hg, (basisTail e j.val).neg_mem hgt, by simp⟩

theorem leadingCoordinateSubgroup_le_zmultiples (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (j : Fin d) :
    he.leadingCoordinateSubgroup hnil Γ j ≤ AddSubgroup.zmultiples ((l : ℚ)⁻¹) := by
  rintro q ⟨g, hg, _, rfl⟩
  obtain ⟨z, hz⟩ := (mem_denominatorGrid_iff l hl _).mp
    (hgrid ((bchSubgroupCoordinates_repr e Γ g).mpr hg))
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨z j, ?_⟩
  simpa only [zsmul_eq_mul, div_eq_mul_inv, Basis.equivFun_apply] using (hz j).symm

theorem leadingCoordinateSubgroup_isAddCyclic (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (j : Fin d) :
    IsAddCyclic (he.leadingCoordinateSubgroup hnil Γ j) :=
  AddSubgroup.isAddCyclic_of_le (he.leadingCoordinateSubgroup_le_zmultiples hnil Γ l hl hgrid j)

theorem exists_tail_generator (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (j : Fin d) :
    ∃ a ∈ Γ, a.coord ∈ basisTail e j.val ∧
      ∀ g ∈ Γ, g.coord ∈ basisTail e j.val →
        ∃ n : ℤ, ((a ^ n)⁻¹ * g).coord ∈ basisTail e (j.val + 1) := by
  let H := he.leadingCoordinateSubgroup hnil Γ j
  let : IsAddCyclic H := he.leadingCoordinateSubgroup_isAddCyclic hnil Γ l hl hgrid j
  obtain ⟨q, hq⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp inferInstance
  have hqmem : q ∈ H := hq ▸ AddSubgroup.mem_zmultiples q
  obtain ⟨a, ha, hat, haq⟩ := hqmem
  refine ⟨a, ha, hat, ?_⟩
  intro g hg hgt
  have hcoord : e.repr g.coord j ∈ H := ⟨g, hg, hgt, rfl⟩
  rw [← hq] at hcoord
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hcoord
  refine ⟨n, (mem_basisTail_succ_iff e j _).mpr ⟨?_, ?_⟩⟩
  · let T := NilpotentLieBCHGroup.subgroup (hnil := hnil) (he.tailIdeal j.val).toLieSubalgebra
    exact T.mul_mem (T.inv_mem (T.zpow_mem hat n)) hgt
  · change e.repr (lieBCH s (-((a ^ n).coord)) g.coord) j = 0
    rw [he.bch_low_coordinate hnil j.val _ hgt j le_rfl]
    simp only [map_neg, Finsupp.neg_apply, NilpotentLieBCHGroup.coord_zpow,
      map_zsmul, Finsupp.smul_apply, haq, hn, neg_add_cancel]

end Erdos3.IsCentralLieBasis

end

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))

include he

theorem exists_ordered_lattice_generators (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ a : Fin d → NilpotentLieBCHGroup L s hnil,
      (∀ j, a j ∈ Γ) ∧ (∀ j, (a j).coord ∈ basisTail e j.val) ∧
      ∀ g ∈ Γ, ∃ z : Fin d → ℤ, orderedZpowProduct a z = g := by
  classical
  choose a ha hat hpeel using fun j => he.exists_tail_generator hnil Γ l hl hgrid j
  have hfactor (k i : ℕ) (hik : i + k = d)
      (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Γ) (hgt : g.coord ∈ basisTail e i) :
      ∃ z : Fin d → ℤ, orderedGroupTailProduct (fun j => a j ^ z j) i = g := by
    induction k generalizing i g with
    | zero =>
        have hi : i = d := by omega
        subst i
        refine ⟨fun _ => 0, ?_⟩
        rw [orderedGroupTailProduct_terminal _ le_rfl]
        apply NilpotentLieBCHGroup.ext
        have hz : g.coord = 0 := by
          simpa only [basisTail_terminal, Submodule.mem_bot] using hgt
        exact hz.symm
    | succ k ih =>
        have hi : i < d := by omega
        let j : Fin d := ⟨i, hi⟩
        obtain ⟨n, hn⟩ := hpeel j g hg hgt
        let r := (a j ^ n)⁻¹ * g
        have hr : r ∈ Γ := Γ.mul_mem (Γ.inv_mem (Γ.zpow_mem (ha j) n)) hg
        obtain ⟨z, hz⟩ := ih (i + 1) (by omega) r hr hn
        let u := Function.update z j n
        have huj : u j = n := by simp [u]
        have hu : orderedGroupTailProduct (fun j => a j ^ u j) (i + 1) =
            orderedGroupTailProduct (fun j => a j ^ z j) (i + 1) := by
          apply orderedGroupTailProduct_congr
          intro v hv
          have hvj : v ≠ j := by
            intro h
            subst v
            change i + 1 ≤ i at hv
            omega
          change a v ^ Function.update z j n v = a v ^ z v
          rw [Function.update_of_ne hvj]
        refine ⟨u, ?_⟩
        change orderedGroupTailProduct (fun j => a j ^ u j) j.val = g
        rw [orderedGroupTailProduct_step, huj]
        change a j ^ n * orderedGroupTailProduct (fun j => a j ^ u j) (i + 1) = g
        rw [hu, hz]
        exact mul_inv_cancel_left (a j ^ n) g
  refine ⟨a, ha, hat, ?_⟩
  intro g hg
  exact hfactor d 0 (by omega) g hg (by simp [basisTail_zero])

theorem exists_surjective_orderedZpowProduct (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ a : Fin d → Γ, Function.Surjective (orderedZpowProduct a) := by
  obtain ⟨a, ha, _, hgen⟩ := he.exists_ordered_lattice_generators hnil Γ l hl hgrid
  refine ⟨fun j => ⟨a j, ha j⟩, ?_⟩
  intro g
  obtain ⟨z, hz⟩ := hgen g g.property
  refine ⟨z, Subtype.ext ?_⟩
  change Γ.subtype (orderedZpowProduct (fun j => ⟨a j, ha j⟩) z) = g.val
  rw [orderedZpowProduct_map]
  exact hz

end Erdos3.IsCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CentralBasisPowerCover
noncomputable section
namespace OAI

section

namespace Erdos3.IsCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  {e : Basis (Fin d) ℚ L} (he : IsCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))

include he

theorem subgroupPowerCover_index_le (l : ℕ) (hl : 0 < l)
    (hgrid : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (m : ℕ) (hm : 0 < m) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).FiniteIndex ∧
      (subgroupPowerCover Γ m).relIndex Γ ≤ m ^ d := by
  obtain ⟨a, ha⟩ := he.exists_surjective_orderedZpowProduct hnil Γ l hl hgrid
  have h := powerSubgroup_index_le_of_ordered_generators a ha m hm
  simpa only [Subgroup.relIndex, subgroupPowerCover_subgroupOf] using h

theorem powerCover_of_central_basis
    (Λ₀ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m₀ m : ℕ)
    (hl : 0 < l) (hm : 0 < m)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (htarget : scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates e Λ₀)
    (hdiv : l * m₀ ∣ m) :
    subgroupPowerCover Γ m ≤ Λ₀ ∧ subgroupPowerCover Γ m ≤ Γ ∧
      ((subgroupPowerCover Γ m).subgroupOf Γ).Characteristic ∧
      ((subgroupPowerCover Γ m).subgroupOf Γ).Normal ∧
      ((subgroupPowerCover Γ m).subgroupOf Γ).FiniteIndex ∧
      (subgroupPowerCover Γ m).relIndex Γ ≤ m ^ d ∧
      scaledIntegerGrid (m * l) ⊆ bchSubgroupCoordinates e (subgroupPowerCover Γ m) ∧
      bchSubgroupCoordinates e (subgroupPowerCover Γ m) ⊆ denominatorGrid (m * l) := by
  obtain ⟨hfinite, hindex⟩ := he.subgroupPowerCover_index_le hnil Γ l hl houter m hm
  exact ⟨subgroupPowerCover_le_of_grid e Γ Λ₀ l m₀ m houter htarget hdiv,
    subgroupPowerCover_le Γ m, inferInstance, inferInstance, hfinite, hindex,
    subgroupPowerCover_grid e Γ l m hinner houter⟩

end Erdos3.IsCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FilteredLatticePowerIndex
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

theorem subgroupPowerCover_index_le (e : Basis ι ℚ L) (Γ : Subgroup F.Group)
    (l : ℕ) (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (m : ℕ) (hm : 0 < m) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).FiniteIndex ∧
      (subgroupPowerCover Γ m).relIndex Γ ≤ m ^ Fintype.card ι := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b, hb⟩ := F.exists_central_basis
  obtain ⟨N, hN, hgrid⟩ := exists_bchSubgroup_outer_grid_change_basis e b Γ l hl houter
  simpa only [finrank_eq_card_basis e] using
    hb.subgroupPowerCover_index_le F.lowerCentralSeries_eq_bot Γ N hN hgrid m hm

theorem exists_ordered_integral_generators (e : Basis ι ℚ L) (Γ : Subgroup F.Group)
    (l : ℕ) (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) :
    ∃ a : Fin (Fintype.card ι) → Γ, Function.Surjective (orderedZpowProduct a) := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b, hb⟩ := F.exists_central_basis
  obtain ⟨N, hN, hgrid⟩ := exists_bchSubgroup_outer_grid_change_basis e b Γ l hl houter
  rw [← finrank_eq_card_basis e]
  exact hb.exists_surjective_orderedZpowProduct F.lowerCentralSeries_eq_bot Γ N hN hgrid

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RealGridRationalLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realDenominatorGrid_exists_rational {ι : Type*} (l : ℕ) (hl : 0 < l)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) :
    ∃ y : ι → ℚ, y ∈ denominatorGrid l ∧ (fun i => (y i : ℝ)) = x := by
  obtain ⟨z, hz⟩ := hx
  let y : ι → ℚ := fun i => (z i : ℚ) / l
  have hy : (fun i => (y i : ℝ)) = x := by
    funext i
    change (((z i : ℚ) / l : ℚ) : ℝ) = x i
    push_cast
    apply (div_eq_iff (show (l : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hl.ne')).mpr
    have hi := congrFun hz i
    change (z i : ℝ) = (l : ℝ) * x i at hi
    simpa only [mul_comm] using hi
  refine ⟨y, (real_cast_mem_denominatorGrid_iff l y).mp ?_, hy⟩
  rw [hy]
  exact ⟨z, hz⟩

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem real_grid_exists_rationalLieInclusion (e : Basis ι ℚ L) (l : ℕ) (hl : 0 < l)
    (x : ℝ ⊗[ℚ] L) (hx : (e.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    ∃ a : L, e.equivFun a ∈ denominatorGrid l ∧ rationalLieInclusion a = x := by
  obtain ⟨y, hy, heq⟩ := realDenominatorGrid_exists_rational l hl _ hx
  refine ⟨e.equivFun.symm y, ?_, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hy
  · apply (e.baseChange ℝ).equivFun.injective
    funext i
    calc
      _ = (e.equivFun (e.equivFun.symm y) i : ℝ) :=
        rationalLieInclusion_coordinates e (e.equivFun.symm y) i
      _ = (y i : ℝ) := by rw [LinearEquiv.apply_symm_apply]
      _ = _ := congrFun heq i

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realification_grid_iff (e : Basis ι ℚ L) (l : ℕ) (hl : 0 < l)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l ↔
      ∃ a : NilpotentLieBCHGroup L s hnil,
        e.equivFun a.coord ∈ denominatorGrid l ∧ realificationHom a = g := by
  constructor
  · intro hg
    obtain ⟨a, ha, heq⟩ := real_grid_exists_rationalLieInclusion e l hl g.coord hg
    exact ⟨⟨a⟩, ha, ext heq⟩
  · rintro ⟨a, ha, rfl⟩
    rw [realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
    exact ha

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftedSmoothProductAmplitudeTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem shiftedSmoothProductPMF_translation_test_le {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : (I → ℤ) → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1) (v : I → ℤ) :
    ‖(∑' x, ((shiftedSmoothProductPMF a S hS hZ x).toReal : ℂ) * φ (x + v)) -
      ∑' x, ((shiftedSmoothProductPMF a S hS hZ x).toReal : ℂ) * φ x‖ ≤
        4 * (3 : ℝ) ^ Fintype.card I *
          (((Fintype.card I : ℝ) * probabilityProfileLipschitz) * ‖rectangularLatticePoint 0 S v‖) := by
  have ht := normalized_rectangular_translation_test_le (smoothProductProfile I)
    (smoothProductProfile_lipschitz I) a S hS1 zero_le_one
    (smoothProductProfile_zero_outside I)
    (shiftedSmoothProductMass_lower a S hS hδ hδ1 hmesh hsmall) φ hφ v
  simpa only [shiftedSmoothProductPMF_toReal, NNReal.coe_mul, NNReal.coe_natCast,
    show 2 * (1 : ℝ) + 1 = 3 by norm_num] using ht

theorem shiftedSmoothProductPMF_shift_transfer {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (shift : X → I → ℤ) {r B : ℝ}
    (hshift : ∀ u, ‖rectangularLatticePoint 0 S (shift u)‖ ≤ r)
    (f : (I → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hlocal : ∀ x, ‖𝔼 u, f (x + shift u)‖ ≤ B) :
    ‖∑' x, ((shiftedSmoothProductPMF a S hS hZ x).toReal : ℂ) * f x‖ ≤
      4 * (3 : ℝ) ^ Fintype.card I * ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r + B := by
  apply finite_probability_shift_transfer (fun x => (shiftedSmoothProductPMF a S hS hZ x).toReal)
    (rectangularWeightIndices a S 1) (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ)
    (fun _ => ENNReal.toReal_nonneg) (shiftedSmoothProductPMF_toReal_sum a S hS hZ) shift f _ hlocal
  intro u
  apply (shiftedSmoothProductPMF_translation_test_le a S hS hZ hS1 hδ hδ1 hmesh hsmall f hf (shift u)).trans
  calc
    _ ≤ 4 * (3 : ℝ) ^ Fintype.card I *
        (((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r) := by
      gcongr
      exact hshift u
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal

theorem shiftedSmoothProductPMF_shift_transfer_amplitude {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (shift : X → I → ℤ) {r β : ℝ}
    (hshift : ∀ u, ‖rectangularLatticePoint 0 S (shift u)‖ ≤ r)
    (f : (I → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hlocal : ∀ x, ‖𝔼 u, f (x + shift u)‖ ≤ β)
    (F : (I → ℤ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {η : ℝ} (hvariation : ∀ x u, ‖F (x + shift u) - F x‖ ≤ η) :
    ‖∑' x, ((shiftedSmoothProductPMF a S hS hZ x).toReal : ℂ) * (F x * f x)‖ ≤
      4 * (3 : ℝ) ^ Fintype.card I * ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r + η + β := by
  have hproduct (x) : ‖F x * f x‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (hF x) (hf x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hlocalProduct (x) : ‖𝔼 u, F (x + shift u) * f (x + shift u)‖ ≤ η + β :=
    norm_local_average_amplitude_le (fun u => x + shift u) f F x hf (hF x) (hvariation x) (hlocal x)
  simpa only [add_assoc] using shiftedSmoothProductPMF_shift_transfer a S hS hZ hS1
    hδ hδ1 hmesh hsmall shift hshift (fun x => F x * f x) hproduct hlocalProduct

theorem shiftedSmoothProductPMF_shift_transfer_lipschitz_amplitude {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (shift : X → I → ℤ) {r β : ℝ}
    (hshift : ∀ u, ‖rectangularLatticePoint 0 S (shift u)‖ ≤ r)
    (f : (I → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hlocal : ∀ x, ‖𝔼 u, f (x + shift u)‖ ≤ β)
    (F : (I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (hLip : LipschitzWith Lip F) :
    ‖∑' x, ((shiftedSmoothProductPMF a S hS hZ x).toReal : ℂ) *
      (F (rectangularLatticePoint a S x) * f x)‖ ≤
      4 * (3 : ℝ) ^ Fintype.card I * ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r +
        (Lip : ℝ) * r + β := by
  exact shiftedSmoothProductPMF_shift_transfer_amplitude a S hS hZ hS1 hδ hδ1 hmesh hsmall
    shift hshift f hf hlocal (fun x => F (rectangularLatticePoint a S x)) (fun _ => hF _)
    (fun x u => normalizedSpatialAmplitude_shift_le_of_norm_le F hLip a S x (shift u) (hshift u))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MultidegreePredecessor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem multidegree_exists_predecessor {σ : Type*} [Fintype σ] [DecidableEq σ]
    (b : σ → ℕ) (hb : 0 < ∑ i, b i) :
    ∃ a : σ → ℕ, a < b ∧ (∑ i, a i) + 1 = ∑ i, b i := by
  have hne : b ≠ 0 := by intro h; simp only [h, Pi.zero_apply, Finset.sum_const_zero] at hb; omega
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hbi : b i ≠ 0 := by simpa only [Pi.zero_apply] using hi
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hbi
  let a : σ → ℕ := Function.update b i k
  have heq : b = a + Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [a, hk]
    · simp [a, Function.update_of_ne hji, Pi.single_eq_of_ne hji]
  have hle : a ≤ b := by rw [heq]; exact fun j => Nat.le_add_right _ _
  have hnot : ¬b ≤ a := by
    intro h
    have hh := h i
    simp only [a, Function.update_self, hk] at hh
    omega
  refine ⟨a, lt_iff_le_not_ge.mpr ⟨hle, hnot⟩, ?_⟩
  rw [heq]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  simp

theorem multidegree_exists_predecessor_above {σ : Type*} [Fintype σ] [DecidableEq σ]
    (b : σ → ℕ) (n : ℕ) (hb : n + 1 ≤ ∑ i, b i) :
    ∃ a : σ → ℕ, a < b ∧ n ≤ ∑ i, a i := by
  obtain ⟨a, hab, ha⟩ := multidegree_exists_predecessor b (by omega)
  exact ⟨a, hab, by omega⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MultidegreeDilationDegree
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def dilationPairDegreeLayer (q : ℚ) (n : ℕ) : Submodule ℚ (L × L) :=
  ⨆ (a : σ → ℕ) (_ha : n ≤ ∑ i, a i), F.dilationPairLayer q a

theorem dilationPairLayer_le_degree (q : ℚ) (n : ℕ) (a : σ → ℕ) (ha : n ≤ ∑ i, a i) :
    F.dilationPairLayer q a ≤ F.dilationPairDegreeLayer q n :=
  le_iSup_of_le a (le_iSup_of_le ha le_rfl)

theorem dilationPairDegreeLayer_le_ordinary (q : ℚ) (n : ℕ) :
    F.dilationPairDegreeLayer q n ≤ F.ordinary.dilationPairLayer q n := by
  apply iSup_le
  intro a
  apply iSup_le
  intro ha
  exact (F.dilationPairLayer_le_ordinary q a).trans (F.ordinary.dilationPairLayer_antitone q ha)

theorem dilationPairDegree_higher (q : ℚ) (n : ℕ) (c d : ℚ) {x : L}
    (hx : x ∈ F.ordinary.layer (n + 1)) : (c • x, d • x) ∈ F.dilationPairDegreeLayer q n := by
  let φ : L →ₗ[ℚ] L × L := (c • LinearMap.id).prod (d • LinearMap.id)
  have hφ : F.ordinary.layer (n + 1) ≤ (F.dilationPairDegreeLayer q n).comap φ := by
    rw [F.degree_eq]
    apply iSup_le
    intro b
    apply iSup_le
    intro hb x hx
    obtain ⟨a, hab, ha⟩ := multidegree_exists_predecessor_above b n hb
    apply F.dilationPairLayer_le_degree q n a ha
    exact F.dilationPairLayer_of_strictUpper q a
      ((F.strictUpperLayer a).smul_mem c (F.layer_le_strictUpperLayer hab hx))
      ((F.strictUpperLayer a).smul_mem d (F.layer_le_strictUpperLayer hab hx))
  exact hφ hx

theorem dilationPairDegree_diagonal (q : ℚ) (n : ℕ) {x : L}
    (hx : x ∈ F.ordinary.layer n) : (q ^ n • x, x) ∈ F.dilationPairDegreeLayer q n := by
  let φ : L →ₗ[ℚ] L × L := ((q ^ n) • LinearMap.id).prod LinearMap.id
  have hφ : F.ordinary.layer n ≤ (F.dilationPairDegreeLayer q n).comap φ := by
    rw [F.degree_eq]
    apply iSup_le
    intro a
    apply iSup_le
    intro ha x hx
    change (q ^ n • x, x) ∈ F.dilationPairDegreeLayer q n
    by_cases hna : n = ∑ i, a i
    · apply F.dilationPairLayer_le_degree q n a ha
      simpa only [hna] using F.dilationPairLayer_diagonal q a hx
    · have hhigh : x ∈ F.ordinary.layer (n + 1) :=
        F.ordinary.antitone (by omega : n + 1 ≤ ∑ i, a i) (F.layer_le_ordinary a hx)
      simpa only [one_smul] using F.dilationPairDegree_higher q n (q ^ n) 1 hhigh
  exact hφ hx

theorem dilationPairDegreeLayer_eq (q : ℚ) (n : ℕ) :
    F.dilationPairDegreeLayer q n = F.ordinary.dilationPairLayer q n := by
  apply le_antisymm (F.dilationPairDegreeLayer_le_ordinary q n)
  intro x hx
  have hleft : (x.1 - q ^ n • x.2, (0 : L)) ∈ F.dilationPairDegreeLayer q n := by
    simpa only [one_smul, zero_smul, scaledPairDifference_apply] using
      F.dilationPairDegree_higher q n 1 0 hx.2.2
  have hright := F.dilationPairDegree_diagonal q n hx.2.1
  have heq : x = (x.1 - q ^ n • x.2, (0 : L)) + (q ^ n • x.2, x.2) := by
    apply Prod.ext <;> simp
  rw [heq]
  exact (F.dilationPairDegreeLayer q n).add_mem hleft hright

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.DegreeRankBCH
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def layerIdeal (d i : ℕ) : LieIdeal ℚ L :=
  { F.layer d i with
    lie_mem := by
      intro x y hy
      have hx : x ∈ F.layer 1 0 := by simp only [F.one_eq_top, Submodule.mem_top]
      exact F.lex_antitone (Or.inl (show d < 1 + d by omega)) (F.lie_mem hx hy) }

@[simp] theorem mem_layerIdeal (d i : ℕ) (x : L) :
    x ∈ F.layerIdeal d i ↔ x ∈ F.layer d i := Iff.rfl

abbrev Group := F.associatedDegree.Group

def subgroup (d i : ℕ) : Subgroup F.Group :=
  NilpotentLieBCHGroup.subgroup (F.layerIdeal d i).toLieSubalgebra

@[simp] theorem mem_subgroup (d i : ℕ) (x : F.Group) :
    x ∈ F.subgroup d i ↔ x.coord ∈ F.layer d i := Iff.rfl

theorem subgroup_normal (d i : ℕ) : (F.subgroup d i).Normal :=
  NilpotentLieBCHGroup.subgroup_ideal_normal (F.layerIdeal d i)

theorem subgroup_lex_antitone {d e i j : ℕ} (h : d < e ∨ d = e ∧ i ≤ j) :
    F.subgroup e j ≤ F.subgroup d i := fun _ hx => F.lex_antitone h hx

theorem subgroup_zero (d : ℕ) : F.subgroup d 0 = F.associatedDegree.subgroup d := by
  ext x
  rfl

theorem subgroup_one (d : ℕ) : F.subgroup d 1 = F.associatedDegree.subgroup d := by
  ext x
  change x.coord ∈ F.layer d 1 ↔ x.coord ∈ F.layer d 0
  rw [F.rank_zero_eq_one]

theorem subgroup_le_associatedDegree (d i : ℕ) : F.subgroup d i ≤ F.associatedDegree.subgroup d :=
  fun _ hx => F.layer_le_associatedDegree d i hx

theorem subgroup_commutator_mem {d e i j : ℕ} {x y : F.Group}
    (hx : x ∈ F.subgroup d i) (hy : y ∈ F.subgroup e j) :
    x * y * x⁻¹ * y⁻¹ ∈ F.subgroup (d + e) (i + j) :=
  NilpotentLieBCHGroup.commutator_mem_ideal (F.layerIdeal (d + e) (i + j)) x y (F.lie_mem hx hy)

theorem subgroup_eq_bot_of_past_top {d i : ℕ} (h : s < d ∨ s = d ∧ r < i) :
    F.subgroup d i = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply NilpotentLieBCHGroup.ext
  change x.coord = 0
  have hm := (F.mem_subgroup d i x).mp hx
  simpa only [F.layer_eq_bot_of_past_top h, Submodule.mem_bot] using hm

theorem subgroup_terminal : F.subgroup s (r + 1) = ⊥ :=
  F.subgroup_eq_bot_of_past_top (Or.inr ⟨rfl, by omega⟩)

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorCoefficientScaling
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem DegreeLE.smul {I V : Type*} [AddCommGroup V] [Module ℝ V]
    {w : I → ℕ} {d : ℕ} {p : VectorPolynomial I ℝ V}
    (hp : DegreeLE w d p) (r : ℝ) : DegreeLE w d (r • p) := by
  intro α hα
  simp only [map_smul, Finsupp.smul_apply, hp α hα, smul_zero]

theorem coefficients_smul_mem {I J : Type*} (U : Submodule ℝ (J → ℝ))
    (p : VectorPolynomial I ℝ (J → ℝ)) (hm : ∀ d, coefficients p d ∈ U) (r : ℝ) :
    ∀ d, coefficients (r • p) d ∈ U := by
  intro d
  simpa only [map_smul, Finsupp.smul_apply] using U.smul_mem r (hm d)

theorem integerRowPolynomial_smul {I J : Type*} [Fintype J]
    (a : J → ℤ) (p : VectorPolynomial I ℝ (J → ℝ)) (r : ℝ) :
    integerRowPolynomial a (r • p) = r • integerRowPolynomial a p := by
  ext α
  simp only [integerRowPolynomial_coeff, MvPolynomial.coeff_smul, map_smul,
    Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationTopDegree
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {X R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem coefficients_translate_mem (U : Submodule R V) (a : X → R)
    (p : VectorPolynomial X R V) (hp : ∀ d, coefficients p d ∈ U) (d : X →₀ ℕ) :
    coefficients (translate a p) d ∈ U := by
  rw [coefficients_translate]
  exact Submodule.sum_mem U (fun b _ => U.smul_mem _ (hp b))

theorem coefficients_translate_sub_eq_zero_of_degreeLE
    (w : X → ℕ) (hw : ∀ i, 0 < w i) (a : X → R) {n : ℕ}
    (p : VectorPolynomial X R V) (hp : DegreeLE w n p)
    (d : X →₀ ℕ) (hd : n ≤ Finsupp.weight w d) :
    coefficients (translate a p - p) d = 0 := by
  classical
  rw [coefficients_translate_sub]
  apply Finset.sum_eq_zero
  intro b hb
  have hbdeg := (degreeLE_iff w n p).mp hp b hb
  have hc : (polynomialTranslate a (MvPolynomial.monomial b 1) -
      MvPolynomial.monomial b 1).coeff d = 0 := by
    by_contra hne
    have hlt := (polynomialTranslate_monomial_bounds a w hw b).2
      (MvPolynomial.mem_support_iff.mpr hne)
    exact (not_lt_of_ge (hbdeg.trans hd)) hlt
  rw [hc, zero_smul]

theorem degreeLE_translate (w : X → ℕ) (hw : ∀ i, 0 < w i) (a : X → R) {n : ℕ}
    (p : VectorPolynomial X R V) (hp : DegreeLE w n p) :
    DegreeLE w n (translate a p) := by
  intro d hd
  have h := coefficients_translate_sub_eq_zero_of_degreeLE w hw a p hp d hd.le
  simpa only [map_sub, Finsupp.sub_apply, hp d hd, sub_zero] using h

theorem homogeneousPart_translate (a : X → R) {n : ℕ}
    (p : VectorPolynomial X R V) (hp : DegreeLE (1 : X → ℕ) n p) :
    homogeneousPart n (translate a p) = homogeneousPart n p := by
  classical
  apply coefficients.injective
  ext d
  simp only [coefficients_homogeneousPart]
  split
  · rename_i hd
    have hdw : n ≤ Finsupp.weight (1 : X → ℕ) d := by
      simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd.ge
    have h := coefficients_translate_sub_eq_zero_of_degreeLE (1 : X → ℕ)
      (fun _ => by norm_num) a p hp d hdw
    simpa only [map_sub, Finsupp.sub_apply, sub_eq_zero] using h
  · rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AdaptedBasisGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

theorem inverse_basis_entries_height (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H) :
    ∀ i j, RationalHeightLE (b.repr (e i) j) (rationalSolveHeight (Fintype.card κ) H) := by
  classical
  let A := LinearMap.toMatrix b e (LinearMap.id : L →ₗ[ℚ] L)
  let C := LinearMap.toMatrix e b (LinearMap.id : L →ₗ[ℚ] L)
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact hb j i
  have hli : LinearIndependent ℚ A.col :=
    Matrix.mulVec_injective_iff.mp (basisMatrix_injective b e LinearMap.id Function.injective_id)
  obtain ⟨P, hPA, hPH⟩ := exists_bounded_rational_left_inverse A hli hH hA
  have hAC : A * C = 1 := by
    dsimp only [A, C]
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hPC : P = C := by
    calc
      P = P * 1 := (Matrix.mul_one P).symm
      _ = P * (A * C) := by rw [hAC]
      _ = (P * A) * C := (Matrix.mul_assoc P A C).symm
      _ = C := by rw [hPA, Matrix.one_mul]
  intro i j
  have h := hPH j i
  rw [hPC] at h
  simpa only [C, LinearMap.toMatrix_apply, LinearMap.id_apply] using h

theorem basis_change_structure_height (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {H : ℕ} (hH : 1 ≤ H) (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∀ i j k, RationalHeightLE (lieStructureConstants b i j k)
      (rationalLieStructureHeight (Fintype.card ι) (max H (rationalSolveHeight (Fintype.card κ) H))) := by
  classical
  obtain ⟨_, _, _, h⟩ := exists_bounded_lie_embedding_retraction b e
    (LieHom.id : L →ₗ⁅ℚ⁆ L) Function.injective_id hH hc (by
      intro i j
      rw [LinearMap.toMatrix_apply]
      exact hb j i)
  exact h

theorem exists_basis_change_grid_exp_bound (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hb : ∀ j i, RationalHeightLE (e.repr (b j) i) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hr : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ ∧
      bchSubgroupCoordinates b Γ ⊆ denominatorGrid N := by
  classical
  have hid : NilpotentLieBCHGroup.map (hnil := hnil) (hM := hnil)
      (LieHom.id : L →ₗ⁅ℚ⁆ L) = MonoidHom.id _ := by
    ext g
    rfl
  simpa only [hid, Subgroup.comap_id] using exists_bchSubgroup_comap_grid_exp_bound
    (hM := hnil) b e (LieHom.id : L →ₗ⁅ℚ⁆ L) Function.injective_id Γ hH hl
      (by intro i j; rw [LinearMap.toMatrix_apply]; exact hb j i)
      hinner houter hp hd hr hHp hlp

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)

theorem exists_adapted_basis_and_grid {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤)
    (Γ : Subgroup F.Group) {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hv : ∀ i j k, RationalHeightLE (e.repr (v i j : L) k) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      Monotone w ∧ IsCentralLieBasis b ∧
      (∀ i, F.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, RationalHeightLE (e.repr (b j) i) H) ∧
      (∀ i j, RationalHeightLE (b.repr (e i) j) (rationalSolveHeight (finrank ℚ L) H)) ∧
      (∀ i j k, ((lieStructureConstants b i j k).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 11) ∧
        ((lieStructureConstants b i j k).den : ℝ) ≤ Real.exp ((p + 2) ^ 11)) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ ∧
      bchSubgroupCoordinates b Γ ⊆ denominatorGrid N := by
  obtain ⟨b, w, hw, _, hcentral, hb, hlayer⟩ := F.exists_bounded_sorted_adapted_basis e v hspan hv
  have hr : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis e] using hd
  obtain ⟨N, hN, hNp, hin, hout⟩ :=
    exists_basis_change_grid_exp_bound e b Γ hH hl hb hinner houter hp hd hr hHp hlp
  have hbinv := inverse_basis_entries_height e b hH hb
  have hstructure := basis_change_structure_height e b hH hb hc
  have hbudget := rationalLieStructureHeight_inverse_budget (Fintype.card ι)
    (Fintype.card (Fin (finrank ℚ L))) H hp hd hr hHp
  refine ⟨b, w, N, hw, hcentral, hlayer, hb, ?_, ?_, hN, hNp, hin, hout⟩
  · simpa only [Fintype.card_fin] using hbinv
  · intro i j k
    exact ⟨(Nat.cast_le.mpr (hstructure i j k).1).trans hbudget,
      (Nat.cast_le.mpr (hstructure i j k).2).trans hbudget⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IndependentIntegerSiteDirections
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators TensorProduct Classical

theorem exists_integer_site_directions {α K W : Type*} [Fintype α] [DecidableEq α] [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (root : K → ℤ) (difference : α → K → ℤ) (selection : α → K)
    (hdet : (integerDifferencePivot difference selection).det ≠ 0)
    {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (Λ : VectorPolynomial (Option K) ℝ W →ₗ[ℝ] ℝ) (h : ℕ)
    (hnonfactor : ¬ ∃ M : (Finset α → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p → Λ p = M (VectorPolynomial.siteEvaluation
        (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ integerCubeWitnessBound (Fintype.card α) H D) ∧
      (∀ s : Finset α, ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      ∃ w : W, Λ ((map (Int.castRingHom ℝ) (∏ i, rowPolynomial (rows i))) ⊗ₜ[ℝ] w) ≠ 0 := by
  obtain ⟨forms, hlen, hforms, hz, hΛ⟩ := exists_integral_vector_mode_witness
    root difference selection hdet hH hD hroot hdiff Λ h hnonfactor
  subst h
  let rows := fun i : Fin forms.length => polynomialLinearRow (forms.get i)
  have hmem (i : Fin forms.length) : forms.get i ∈ forms := List.get_mem _ _
  have hpoly (i : Fin forms.length) : rowPolynomial (rows i) = forms.get i :=
    (homogeneous_eq_rowPolynomial _ (hforms _ (hmem i)).1).symm
  have hprod : (∏ i : Fin forms.length, rowPolynomial (rows i)) = forms.prod := by
    simp_rw [hpoly]
    rw [← Fin.prod_ofFn, List.ofFn_get]
  refine ⟨rows, ?_, ?_, ?_⟩
  · intro i k
    exact (integer_coefficient_le_mass (forms.get i) (Finsupp.single k 1)).trans (hforms _ (hmem i)).2
  · intro s
    obtain ⟨i, hi⟩ := List.exists_mem_iff_get.mp (hz s)
    refine ⟨i, ?_⟩
    change (∑ k, polynomialLinearRow (forms.get i) k * affineSite root difference s k) = 0
    rw [← homogeneous_eval_eq_row _ (hforms _ (hmem i)).1]
    exact hi
  · rw [hprod]
    exact hΛ

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators TensorProduct Classical

theorem integer_difference_exists_pivot {K : Type*} [Fintype K] {q : ℕ}
    (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ))) :
    ∃ selection : Fin q → K, (integerDifferencePivot difference selection).det ≠ 0 := by
  let A : Matrix K (Fin q) ℝ := fun k i => difference i k
  obtain ⟨selection, hdet⟩ := exists_nonzero_row_minor A hlin
  have he : A.submatrix selection id = (realDifferencePivot
      (fun i k => (difference i k : ℝ)) selection).transpose := rfl
  rw [he, Matrix.det_transpose, ← integerDifferencePivot_det_cast] at hdet
  exact ⟨selection, fun hz => hdet (by rw [hz, Int.cast_zero])⟩

theorem exists_integer_site_directions_of_independent {K W : Type*} [Fintype K] {q : ℕ}
    [AddCommGroup W] [Module ℝ W]
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {H D : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (Λ : VectorPolynomial (Option K) ℝ W →ₗ[ℝ] ℝ) (h : ℕ)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p → Λ p = M (VectorPolynomial.siteEvaluation
        (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ integerCubeWitnessBound q H D) ∧
      (∀ s : Finset (Fin q), ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      ∃ w : W, Λ ((map (Int.castRingHom ℝ) (∏ i, rowPolynomial (rows i))) ⊗ₜ[ℝ] w) ≠ 0 := by
  obtain ⟨selection, hdet⟩ := integer_difference_exists_pivot difference hlin
  simpa only [Fintype.card_fin] using exists_integer_site_directions
    root difference selection hdet hH hD hroot hdiff Λ h hnonfactor

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedAmbientModeWitness
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators TensorProduct Classical

theorem exists_bounded_ambient_mode_witness {K J : Type*} [Fintype K] [Fintype J] {q : ℕ}
    (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {H D C : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (Λ : VectorPolynomial (Option K) ℝ (J → ℝ) →ₗ[ℝ] ℝ) (h : ℕ)
    (hbound : VectorPolynomial.MonomialRowBound Λ h C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p →
        Λ (VectorPolynomial.map W.subtype p) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ P : Fin h → MvPolynomial (Option K) ℤ,
      (∀ i, (P i).IsHomogeneous 1 ∧
        realPolynomialMass (map (Int.castRingHom ℝ) (P i)) ≤ integerCubeWitnessBound q H D) ∧
      (∀ s : Finset (Fin q), ∃ i, eval (affineSite root difference s) (P i) = 0) ∧
      (∀ j, |VectorPolynomial.contractedRow Λ (map (Int.castRingHom ℝ) (∏ i, P i)) j| ≤
        C * integerCubeWitnessBound q H D ^ h) ∧
      ∃ w : W, (∑ j, VectorPolynomial.contractedRow Λ
        (map (Int.castRingHom ℝ) (∏ i, P i)) j * w.val j) ≠ 0 := by
  obtain ⟨selection, hdet⟩ := integer_difference_exists_pivot difference hlin
  obtain ⟨forms, hlen, hforms, hz, w, hw⟩ := exists_integral_vector_mode_witness
    root difference selection hdet hH hD hroot hdiff
    (Λ.comp (VectorPolynomial.map W.subtype)) h hnonfactor
  simp only [Fintype.card_fin] at hforms
  subst h
  let P : Fin forms.length → MvPolynomial (Option K) ℤ := forms.get
  have hmem (i : Fin forms.length) : P i ∈ forms := List.get_mem _ _
  have hprod : (∏ i, P i) = forms.prod := by
    rw [← Fin.prod_ofFn, List.ofFn_get]
  refine ⟨P, (fun i => hforms _ (hmem i)), ?_, ?_, w, ?_⟩
  · intro s
    exact List.exists_mem_iff_get.mp (hz s)
  · intro j
    rw [map_prod]
    exact VectorPolynomial.contractedRow_prod_bound Λ
      (fun i => map (Int.castRingHom ℝ) (P i))
      (fun i => (hforms _ (hmem i)).1.map _) (fun i => (hforms _ (hmem i)).2) hC hbound j
  · rw [VectorPolynomial.contractedRow_apply, hprod]
    exact hw

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientScaleGap
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_unoccupied_coefficient_gap {I : Type*} [Fintype I]
    (x : I → ℝ) (b : I → ℕ → ℝ) (hb : ∀ i, Monotone (b i)) :
    ∃ j : Fin (Fintype.card I + 1), ∀ i, ¬(b i j.val < x i ∧ x i < b i (j.val + 1)) := by
  classical
  by_contra h
  push Not at h
  choose f hf using h
  have hinj : Function.Injective f := by
    intro a c hac
    apply Fin.ext
    rcases lt_trichotomy a.val c.val with hlt | heq | hgt
    · have hstep := hb (f a) (show a.val + 1 ≤ c.val by omega)
      have hc := (hf c).1
      rw [← hac] at hc
      linarith [(hf a).2]
    · exact heq
    · have hstep := hb (f c) (show c.val + 1 ≤ a.val by omega)
      have ha := (hf a).1
      rw [hac] at ha
      linarith [(hf c).2]
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

theorem exists_integer_coefficient_scale_gap {I : Type*} [Fintype I]
    (K : I → ℝ) (h : I → ℕ) (L₀ A : ℕ) (hL₀ : 0 < L₀) (hA : 1 ≤ A) :
    ∃ L : ℕ, 0 < L ∧ L₀ ≤ L ∧ L ≤ L₀ * A ^ Fintype.card I ∧
      ∀ i, (L : ℝ) ^ h i < K i → ((A : ℝ) * L) ^ h i ≤ K i := by
  let b : I → ℕ → ℝ := fun i j => ((L₀ * A ^ j : ℕ) : ℝ) ^ h i
  have hb : ∀ i, Monotone (b i) := by
    intro i j k hjk
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast Nat.mul_le_mul_left L₀ (Nat.pow_le_pow_right (by omega : 0 < A) hjk)
  obtain ⟨j, hj⟩ := exists_unoccupied_coefficient_gap K b hb
  refine ⟨L₀ * A ^ j.val, Nat.mul_pos hL₀ (pow_pos (by omega) _), ?_, ?_, ?_⟩
  · have hp : 1 ≤ A ^ j.val := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
    nlinarith
  · exact Nat.mul_le_mul_left L₀ (Nat.pow_le_pow_right (by omega) (by omega : j.val ≤ Fintype.card I))
  · intro i hi
    have hbound : b i (j.val + 1) ≤ K i := le_of_not_gt (fun hlt => hj i ⟨hi, hlt⟩)
    have he : ((L₀ * A ^ (j.val + 1) : ℕ) : ℝ) = (A : ℝ) * (L₀ * A ^ j.val : ℕ) := by
      push_cast
      rw [pow_succ]
      ring
    simpa only [b, he] using hbound

theorem coefficient_gap_principal_width {K L A γ : ℝ} {h : ℕ}
    (hL : 0 < L) (hA : 1 ≤ A) (hγ : 0 < γ) (hh : 1 ≤ h)
    (hgap : (A * L) ^ h ≤ K)
    (hwidth : 16 * (probabilityProfileLipschitz : ℝ) ≤ γ * A) :
    8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / L ^ h) := by
  have hpow : A ≤ A ^ h := by simpa only [pow_one] using pow_le_pow_right₀ hA hh
  have hratio : A ≤ K / L ^ h := (le_div_iff₀ (pow_pos hL h)).mpr (by
    calc
      A * L ^ h ≤ A ^ h * L ^ h := mul_le_mul_of_nonneg_right hpow (pow_pos hL h).le
      _ = (A * L) ^ h := (mul_pow A L h).symm
      _ ≤ K := hgap)
  have hm := mul_le_mul_of_nonneg_left hratio hγ.le
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealBCHOrderedReduction
noncomputable section
namespace OAI

section

namespace Erdos3.IsRealCentralLieBasis

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] [IsScalarTower ℚ ℝ L] {d s : ℕ}
  {e : Basis (Fin d) ℝ L} (he : IsRealCentralLieBasis e)
  (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

include he hnil

theorem bch_remainder_mem_tail (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i) :
    lieBCH s a b - (a + b) ∈ realBasisTail e (i + 1) :=
  lieBCH_sub_add_mem hnil (he.tailIdeal (i + 1)) a b (he.lie_mem_tail_succ i a hb)

theorem bch_low_coordinate (i : ℕ) (a : L) {b : L} (hb : b ∈ realBasisTail e i)
    (k : Fin d) (hk : k.val ≤ i) :
    e.repr (lieBCH s a b) k = e.repr a k + e.repr b k := by
  have h := he.bch_remainder_mem_tail hnil i a hb k (Nat.lt_succ_of_le hk)
  rw [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply] at h
  exact sub_eq_zero.mp h

theorem peel_mem_tail (j : Fin d) (g : NilpotentLieBCHGroup L s hnil)
    (hg : g.coord ∈ realBasisTail e j.val) :
    (((⟨e.repr g.coord j • e j⟩ : NilpotentLieBCHGroup L s hnil)⁻¹ * g).coord) ∈
      realBasisTail e (j.val + 1) := by
  change lieBCH s (-(e.repr g.coord j • e j)) g.coord ∈ _
  have herr := he.bch_remainder_mem_tail hnil j.val (-(e.repr g.coord j • e j)) hg
  have hlin : -(e.repr g.coord j • e j) + g.coord ∈ realBasisTail e (j.val + 1) := by
    simpa only [sub_eq_add_neg, add_comm] using real_sub_coordinate_mem_tail e j hg
  simpa only [sub_add_cancel] using (realBasisTail e (j.val + 1)).add_mem herr hlin

theorem leading_coordinate (j : Fin d) (t : ℝ) (r : NilpotentLieBCHGroup L s hnil)
    (hr : r.coord ∈ realBasisTail e (j.val + 1)) :
    e.repr (((⟨t • e j⟩ : NilpotentLieBCHGroup L s hnil) * r).coord) j = t := by
  change e.repr (lieBCH s (t • e j) r.coord) j = t
  rw [he.bch_low_coordinate hnil j.val (t • e j)
    (realBasisTail_antitone e (Nat.le_succ j.val) hr) j le_rfl]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, hr j (Nat.lt_succ_self j.val), add_zero]

end Erdos3.IsRealCentralLieBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealOrderedBasisProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] {d s : ℕ}
  (e : Basis (Fin d) ℝ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realOrderedBasisTailProduct (i : ℕ) (t : Fin d → ℝ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).drop i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

noncomputable def realOrderedBasisProduct (t : Fin d → ℝ) : NilpotentLieBCHGroup L s hnil :=
  realOrderedBasisTailProduct e hnil 0 t

theorem realOrderedBasisTailProduct_terminal {i : ℕ} (hi : d ≤ i) (t : Fin d → ℝ) :
    realOrderedBasisTailProduct e hnil i t = 1 := by
  simp only [realOrderedBasisTailProduct,
    List.drop_eq_nil_of_le (as := List.finRange d) (i := i) (by simpa using hi),
    List.map_nil, List.prod_nil]

theorem realOrderedBasisTailProduct_step (j : Fin d) (t : Fin d → ℝ) :
    realOrderedBasisTailProduct e hnil j.val t =
      (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil) * realOrderedBasisTailProduct e hnil (j.val + 1) t := by
  unfold realOrderedBasisTailProduct
  rw [List.drop_eq_getElem_cons (by simp), List.map_cons, List.prod_cons]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]

theorem realOrderedBasisTailProduct_congr (i : ℕ) {t u : Fin d → ℝ}
    (h : ∀ j : Fin d, i ≤ j.val → t j = u j) :
    realOrderedBasisTailProduct e hnil i t = realOrderedBasisTailProduct e hnil i u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  rw [h j (mem_drop_finRange_iff.mp hj)]

noncomputable def realOrderedBasisPrefixProduct (i : ℕ) (t : Fin d → ℝ) :
    NilpotentLieBCHGroup L s hnil :=
  (((List.finRange d).take i).map fun j => (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).prod

theorem realOrderedBasisProduct_eq_prefix_mul_tail (i : ℕ) (t : Fin d → ℝ) :
    realOrderedBasisProduct e hnil t =
      realOrderedBasisPrefixProduct e hnil i t * realOrderedBasisTailProduct e hnil i t := by
  unfold realOrderedBasisProduct realOrderedBasisPrefixProduct realOrderedBasisTailProduct
  rw [List.drop_zero, ← List.prod_append, ← List.map_append, List.take_append_drop]

theorem realOrderedBasisPrefixProduct_congr (i : ℕ) {t u : Fin d → ℝ}
    (h : ∀ j : Fin d, j.val < i → t j = u j) :
    realOrderedBasisPrefixProduct e hnil i t = realOrderedBasisPrefixProduct e hnil i u := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  obtain ⟨k, hk, hkj⟩ := List.mem_take_iff_getElem.mp hj
  have hval : k = j.val := by simpa using congrArg Fin.val hkj
  rw [h j (by omega)]

variable [IsScalarTower ℚ ℝ L]

namespace IsRealCentralLieBasis

variable {e} (he : IsRealCentralLieBasis e)
include he

theorem realOrderedBasisTailProduct_mem_tail (i : ℕ) (t : Fin d → ℝ) :
    (realOrderedBasisTailProduct e hnil i t).coord ∈ realBasisTail e i := by
  change realOrderedBasisTailProduct e hnil i t ∈
    NilpotentLieBCHGroup.subgroup (he.tailIdeal i).toLieSubalgebra
  unfold realOrderedBasisTailProduct
  apply list_prod_mem
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
  exact (realBasisTail e i).smul_mem _ (real_basis_mem_tail e j (mem_drop_finRange_iff.mp hj))

theorem realOrderedBasisTailProduct_leading (j : Fin d) (t : Fin d → ℝ) :
    e.repr (realOrderedBasisTailProduct e hnil j.val t).coord j = t j := by
  rw [realOrderedBasisTailProduct_step]
  exact he.leading_coordinate hnil j (t j) _ (he.realOrderedBasisTailProduct_mem_tail hnil _ t)

theorem mul_tail_coordinate (a b : NilpotentLieBCHGroup L s hnil) (j : Fin d)
    (hb : b.coord ∈ realBasisTail e (j.val + 1)) :
    e.repr (a * b).coord j = e.repr a.coord j := by
  change e.repr (lieBCH s a.coord b.coord) j = _
  rw [he.bch_low_coordinate hnil (j.val + 1) a.coord hb j (Nat.le_succ _),
    hb j (Nat.lt_succ_self _), add_zero]

theorem mul_basis_coordinate (a : NilpotentLieBCHGroup L s hnil) (j : Fin d) (t : ℝ) :
    e.repr (a * (⟨t • e j⟩ : NilpotentLieBCHGroup L s hnil)).coord j =
      e.repr a.coord j + t := by
  change e.repr (lieBCH s a.coord (t • e j)) j = _
  rw [he.bch_low_coordinate hnil j.val a.coord
    ((realBasisTail e j.val).smul_mem t (real_basis_mem_tail e j le_rfl)) j le_rfl]
  simp only [map_smul, Finsupp.smul_apply, Basis.repr_self, Finsupp.single_eq_same,
    smul_eq_mul, mul_one]

theorem mul_realOrderedBasisProduct_coordinate (a : NilpotentLieBCHGroup L s hnil)
    (t : Fin d → ℝ) (j : Fin d) :
    e.repr (a * realOrderedBasisProduct e hnil t).coord j =
      e.repr (a * realOrderedBasisPrefixProduct e hnil j.val t).coord j + t j := by
  calc
    _ = e.repr (((a * realOrderedBasisPrefixProduct e hnil j.val t) *
        (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)) *
        realOrderedBasisTailProduct e hnil (j.val + 1) t).coord j := by
      rw [realOrderedBasisProduct_eq_prefix_mul_tail e hnil j.val,
        realOrderedBasisTailProduct_step]
      simp only [mul_assoc]
    _ = e.repr ((a * realOrderedBasisPrefixProduct e hnil j.val t) *
        (⟨t j • e j⟩ : NilpotentLieBCHGroup L s hnil)).coord j :=
      he.mul_tail_coordinate hnil _ _ j (he.realOrderedBasisTailProduct_mem_tail hnil _ t)
    _ = _ := he.mul_basis_coordinate hnil _ j (t j)

end IsRealCentralLieBasis
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisProjectionRealification
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι V : Type*} [AddCommGroup V] [Module ℚ V]

theorem basisCoordinateProjection_baseChange (b : Basis ι ℚ V) (S : Set ι) :
    (basisCoordinateProjection b S).baseChange ℝ = basisCoordinateProjection (b.baseChange ℝ) S := by
  classical
  apply (b.baseChange ℝ).ext
  intro i
  rw [basisCoordinateProjection_basis, Basis.baseChange_apply, LinearMap.baseChange_tmul,
    basisCoordinateProjection_basis]
  split_ifs <;> simp only [TensorProduct.tmul_zero]

theorem BasisGradedSubmodule.baseChange (b : Basis ι ℚ V) (w : ι → ℕ) (U : Submodule ℚ V)
    (hU : BasisGradedSubmodule b w U) : BasisGradedSubmodule (b.baseChange ℝ) w (U.baseChange ℝ) := by
  intro j x hx
  have hstable : U.baseChange ℝ ≤ (U.baseChange ℝ).comap (basisGradeProjection (b.baseChange ℝ) w j) := by
    conv_lhs => rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change basisCoordinateProjection (b.baseChange ℝ) {i | w i = j} ((1 : ℝ) ⊗ₜ[ℚ] u) ∈ U.baseChange ℝ
    rw [← basisCoordinateProjection_baseChange, LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem 1 (hU j u hu)
  exact hstable hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HorizontalAmbientQuotient
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

def higherHorizontalAmbient (d : ℕ) : F.HigherHorizontal d →ₗ[ℚ] L ⧸ F.layer d 2 :=
  (F.higherHorizontalKernel d).liftQ
    ((F.layer d 2).mkQ.comp (F.layer d 1).subtype) (by
      intro x hx
      exact (Submodule.Quotient.mk_eq_zero (F.layer d 2)).mpr hx)

@[simp] theorem higherHorizontalAmbient_mk (d : ℕ) (x : F.layer d 1) :
    F.higherHorizontalAmbient d (F.higherHorizontalMk d x) = (F.layer d 2).mkQ x.val := rfl

theorem higherHorizontalAmbient_injective (d : ℕ) :
    Function.Injective (F.higherHorizontalAmbient d) := by
  intro x y h
  obtain ⟨x, rfl⟩ := F.higherHorizontalMk_surjective d x
  obtain ⟨y, rfl⟩ := F.higherHorizontalMk_surjective d y
  apply (F.higherHorizontalMk_eq d x y).mpr
  exact (Submodule.Quotient.eq (F.layer d 2)).mp h

theorem real_higherHorizontalAmbient_injective (d : ℕ) :
    Function.Injective ((F.higherHorizontalAmbient d).baseChange ℝ) := by
  let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ)
    (F.higherHorizontalAmbient d) (F.higherHorizontalAmbient_injective d)

def fourHorizontalAmbient (d : ℕ) :
    (Fin 4 → F.HigherHorizontal d) →ₗ[ℚ] (Fin 4 → L ⧸ F.layer d 2) :=
  LinearMap.pi (fun k => (F.higherHorizontalAmbient d).comp (LinearMap.proj k))

@[simp] theorem fourHorizontalAmbient_apply (d : ℕ) (x : Fin 4 → F.HigherHorizontal d) (k : Fin 4) :
    F.fourHorizontalAmbient d x k = F.higherHorizontalAmbient d (x k) := rfl

theorem fourHorizontalAmbient_injective (d : ℕ) :
    Function.Injective (F.fourHorizontalAmbient d) := by
  intro x y h
  funext k
  exact F.higherHorizontalAmbient_injective d (congrFun h k)

theorem fourHorizontalAmbient_map (d : ℕ) (x : F.fourHorizontalLayer d) (k : Fin 4) :
    F.fourHorizontalAmbient d (F.fourHorizontalMap d x) k = (F.layer d 2).mkQ (x.val k) := rfl

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SplitFreeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def splitFreeCoordinates (I J N : Type*) [Fintype I] [Fintype J] [Fintype N] :
    ((J ⊕ N → ℝ) × (I → ℝ)) ≃ᵐ (((J → ℝ) × (I → ℝ)) × (N → ℝ)) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).prodCongr
    (MeasurableEquiv.refl (I → ℝ))).trans
    (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (J → ℝ)).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm))

theorem splitFreeCoordinates_apply {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (p : (J ⊕ N → ℝ) × (I → ℝ)) :
    splitFreeCoordinates I J N p = (((fun j => p.1 (.inl j)), p.2), fun n => p.1 (.inr n)) := rfl

theorem splitFreeCoordinates_symm_apply {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (p : ((J → ℝ) × (I → ℝ)) × (N → ℝ)) :
    (splitFreeCoordinates I J N).symm p = (Sum.elim p.1.1 p.2, p.1.2) := rfl

theorem splitFreeCoordinates_preserving (I J N : Type*) [Fintype I] [Fintype J] [Fintype N] :
    MeasurePreserving (splitFreeCoordinates I J N) volume volume := by
  have h₁ := (volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).prod
    (MeasurePreserving.id (volume : Measure (I → ℝ)))
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((J → ℝ) × (N → ℝ)) × (I → ℝ) ≃ᵐ _)
      volume volume := volume_preserving_prodAssoc
  have h₃ := (MeasurePreserving.id (volume : Measure (J → ℝ))).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure (N → ℝ))) (ν := (volume : Measure (I → ℝ))))
  have h₄ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : (J → ℝ) × ((I → ℝ) × (N → ℝ)) ≃ᵐ _)
      volume volume := volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  exact h₄.comp (h₃.comp (h₂.comp h₁))

theorem splitFreeProfile_measure {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (f : (J → ℝ) × (I → ℝ) → ℝ) (g : (N → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ p, 0 ≤ f p) :
    (realDensityMeasure volume (splitFreeProfile f g)).map (splitFreeCoordinates I J N) =
      (realDensityMeasure volume f).prod (realDensityMeasure volume g) := by
  rw [realDensityMeasure_map_equiv, (splitFreeCoordinates_preserving I J N).map_eq,
    binaryDensity_measure volume volume f g hf hg hf0]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedJetL1Parameter
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem splitPivotDensity_parameter_l1 {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C E : (N → ℝ) →L[ℝ] (I → ℝ))
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {R S D : ℝ} (hD : 0 ≤ D)
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ n, 0 ≤ g n)
    (hf1 : (∫ p, f p) = 1) (hg1 : (∫ n, g n) = 1)
    (htrans : ∀ a b, (∫ v, |pivotOutputDensity A B f (v + a) -
      pivotOutputDensity A B f (v + b)|) ≤ D * dist a b) :
    (∫ v, |pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g) v -
      pivotOutputDensity A (splitFreeColumns B E) (splitFreeProfile f g) v|) ≤ D * (‖C - E‖ * S) := by
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) (fun p hp => hfs p (by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hp)))
  have hgi := compactBox_integrable g hg S hgs
  let μ := realDensityMeasure volume g
  let : IsProbabilityMeasure μ := realDensityMeasure_probability volume g hgi hg0 hg1
  have hs : ∀ᵐ n ∂μ, ‖n‖ ≤ S :=
    ae_realDensityMeasure_of_forall_nonzero volume g hg.measurable _
      (fun n hn => le_of_not_gt (fun h => hn (hgs n h)))
  have he := translatedMixture_l1 μ (pivotOutputDensity A B f)
    (pivotOutputDensity_measurable A B hf.measurable) (pivotOutputDensity_nonneg A B hf0)
    (pivotOutputDensity_integrable A B hfi) ((pivotOutputDensity_integral A B hfi).trans hf1)
    hD htrans (fun n => -(C n)) (fun n => -(E n)) C.continuous.measurable.neg
    E.continuous.measurable.neg (δ := ‖C - E‖ * S) (by
      filter_upwards [hs] with n hn
      rw [dist_neg_neg, dist_eq_norm]
      exact ((C - E).le_opNorm n).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))
  simpa only [μ, realDensityMeasure_integral volume g hg.measurable hg0, ← sub_eq_add_neg,
    ← splitPivotDensity_formula A B C hf hg hfs hgs,
    ← splitPivotDensity_formula A B E hf hg hfs hgs] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem normalizedJetDensity_l1_regular {Z P K α I J N : Type*}
    [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (R S D : ℝ≥0)
    (hfs : ∀ u, (R : ℝ) < ‖u‖ → f u = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ n, 0 ≤ g n)
    (hf1 : (∫ u, f u) = 1) (hg1 : (∫ n, g n) = 1)
    (htrans : ∀ a b, (∫ v, |pivotOutputDensity A F f (v + a) -
      pivotOutputDensity A F f (v + b)|) ≤ D * dist a b)
    (a : P → ℝ) (ha : a ∈ Metric.closedBall 0 1) (b : P → ℝ) (hb : b ∈ Metric.closedBall 0 1) :
    (∫ v, |normalizedJetDensity A F e input z rows f g a v -
      normalizedJetDensity A F e input z rows f g b v|) ≤
      ((D * (Fintype.card N * polynomialBoxLip (Fintype.card P) degree
        (normalizedJetMass α degree)) * S : ℝ≥0) : ℝ) * dist a b := by
  have he := splitPivotDensity_parameter_l1 A F
    (polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) a)
    (polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) b)
    hf hg D.coe_nonneg hfs hgs hf0 hg0 hf1 hg1 htrans
  apply he.trans
  have hc := (normalizedJetColumns_lipschitzOn_box e input z hz rows hd).dist_le_mul a ha b hb
  rw [dist_eq_norm] at hc
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc S.coe_nonneg) D.coe_nonneg).trans_eq
  simp only [NNReal.coe_mul]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedJetMeasurability
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem normalizedCubeTuple_measurable_comp {Ω Z P K α : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] (input : K → Option α → Z ⊕ P)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → P → ℝ) (hx : ∀ j, Measurable (fun ω => x ω j)) (t : Finset α) (k : K) :
    Measurable (fun ω => normalizedCubeTuple input (z ω) (x ω) t k) := by
  have hs (i : Z ⊕ P) : Measurable (fun ω => Sum.elim (z ω) (x ω) i) := by
    cases i with
    | inl j => exact hz j
    | inr j => exact hx j
  unfold normalizedCubeTuple
  fun_prop

theorem normalizedJetColumns_measurable_comp {Ω Z P K α I N : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype N]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (rows : I → Finset α)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → P → ℝ) (hx : ∀ j, Measurable (fun ω => x ω j))
    (c : Ω → N → ℝ) (hc : ∀ j, Measurable (fun ω => c ω j)) :
    Measurable (fun ω => polynomialColumns (fun o n => normalizedJetColumn (e n) input (z ω) (rows o)) (x ω) (c ω)) := by
  apply Measurable.of_eval
  intro o
  simp_rw [normalizedJetColumns_apply_coefficients, booleanCoefficient]
  have ht (t : Finset α) (k : K) := normalizedCubeTuple_measurable_comp input z hz x hx t k
  fun_prop

theorem normalizedJetDensity_measurable_comp {Ω Z P K α I J N : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (rows : I → Finset α)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R S : ℝ} (hfs : ∀ u, R < ‖u‖ → f u = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → P → ℝ) (hx : ∀ j, Measurable (fun ω => x ω j))
    (v : Ω → I → ℝ) (hv : ∀ i, Measurable (fun ω => v ω i)) :
    Measurable (fun ω => normalizedJetDensity A F e input (z ω) rows f g (x ω) (v ω)) := by
  have he : (fun ω => normalizedJetDensity A F e input (z ω) rows f g (x ω) (v ω)) =
      (fun ω => ∫ n, g n * pivotOutputDensity A F f (v ω -
        polynomialColumns (fun o n => normalizedJetColumn (e n) input (z ω) (rows o)) (x ω) n)) :=
    funext (fun ω => splitPivotDensity_formula A F _ hf hg hfs hgs (v ω))
  rw [he]
  have hcols := normalizedJetColumns_measurable_comp (Ω := Ω × (N → ℝ)) e input rows
    (fun q => z q.1) (fun j => (hz j).comp measurable_fst)
    (fun q => x q.1) (fun j => (hx j).comp measurable_fst)
    (fun q => q.2) (fun j => (measurable_pi_apply j).comp measurable_snd)
  have hv' : Measurable v := Measurable.of_eval hv
  have htest := (hg.measurable.comp measurable_snd).mul
    ((pivotOutputDensity_measurable A F hf.measurable).comp ((hv'.comp measurable_fst).sub hcols))
  exact htest.stronglyMeasurable.integral_prod_right'.measurable

theorem normalizedJetDensity_measurable {Z P K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (rows : I → Finset α)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R S : ℝ} (hfs : ∀ u, R < ‖u‖ → f u = 0) (hgs : ∀ n, S < ‖n‖ → g n = 0) :
    Measurable (Function.uncurry (normalizedJetDensity A F e input z rows f g)) := by
  change Measurable (fun q : (P → ℝ) × (I → ℝ) => normalizedJetDensity A F e input z rows f g q.1 q.2)
  exact normalizedJetDensity_measurable_comp (Ω := (P → ℝ) × (I → ℝ))
    A F e input rows hf hg hfs hgs
    (fun _ => z) (fun _ => measurable_const) (fun q => q.1)
    (fun i => (measurable_pi_apply i).comp measurable_fst) (fun q => q.2)
    (fun i => (measurable_pi_apply i).comp measurable_snd)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealificationModuleTopology
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realification_moduleTopology_t2 {κ L : Type*} [Fintype κ]
    [AddCommGroup L] [Module ℚ L] (b : Basis κ ℚ L) :
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] L)
    T2Space (ℝ ⊗[ℚ] L) := by
  let := moduleTopology ℝ (ℝ ⊗[ℚ] L)
  have hc : Continuous (b.baseChange ℝ).equivFun :=
    IsModuleTopology.continuous_of_linearMap (b.baseChange ℝ).equivFun.toLinearMap
  exact T2Space.of_injective_continuous (b.baseChange ℝ).equivFun.injective hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BlockMonomialWeight
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι σ R : Type*} [Fintype ι] [Fintype σ] [CommMonoid R]

theorem blockExponent_weight (π : ι → σ) (a : ι →₀ ℕ) (x : σ → R) :
    (a.prod fun j n => x (π j) ^ n) = (blockExponent π a).prod (fun i n => x i ^ n) := by
  classical
  rw [a.prod_fintype _ (fun _ => pow_zero _),
    (blockExponent π a).prod_fintype _ (fun _ => pow_zero _)]
  simp only [blockExponent_apply]
  calc
    (∏ j, x (π j) ^ a j) =
        ∏ i, ∏ j ∈ Finset.univ.filter (fun j => π j = i), x (π j) ^ a j :=
      (Finset.prod_fiberwise Finset.univ π (fun j => x (π j) ^ a j)).symm
    _ = ∏ i, x i ^ blockDegree π a i := by
      apply Finset.prod_congr rfl
      intro i _
      rw [blockDegree_apply, ← Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealSupportedQuotientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V]
  (b : Basis ι ℚ V) (P : Submodule ℚ V) (S : Set ι)
  (hP : P = Submodule.span ℚ (b '' S))

theorem realSupportedQuotientBasis_repr_mk (x : ℝ ⊗[ℚ] V) (i : {i // i ∉ S}) :
    ((supportedQuotientBasis b P S hP).baseChange ℝ).repr (P.mkQ.baseChange ℝ x) i =
      (b.baseChange ℝ).repr x i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul, supportedQuotientBasis_repr_mk]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.VectorPolynomialSupportBracket
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem coefficientSupport_lie {σ R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {S T U : Set (σ →₀ ℕ)} (hST : ∀ a ∈ S, ∀ b ∈ T, a + b ∈ U)
    {p q : VectorPolynomial σ R L}
    (hp : p ∈ coefficientSupport S) (hq : q ∈ coefficientSupport T) :
    ⁅p, q⁆ ∈ coefficientSupport U := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum]
  rw [sum_lie_sum]
  apply (coefficientSupport U).sum_mem
  intro a ha
  apply (coefficientSupport U).sum_mem
  intro b hb
  rw [lie_monomial]
  apply monomial_mem_coefficientSupport
  apply hST
  · by_contra h
    exact (Finsupp.mem_support_iff.mp ha) (hp a h)
  · by_contra h
    exact (Finsupp.mem_support_iff.mp hb) (hq b h)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDownsetQuotients
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (P : LieSubalgebra ℚ (VectorPolynomial σ ℚ L))

noncomputable def restrictedOutsideDownsetIdeal
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) : LieIdeal ℚ P :=
  LieIdeal.comap P.incl (outsideDownsetIdeal J hJ)

@[simp] theorem mem_restrictedOutsideDownsetIdeal
    (J : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (p : P) :
    p ∈ restrictedOutsideDownsetIdeal P J hJ ↔ ∀ a ∈ J, coefficients p.val a = 0 :=
  mem_outsideDownsetIdeal J hJ p.val

theorem restrictedOutsideDownsetIdeal_inf_eq_bot
    (J K : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (hK : IsLowerSet K)
    (hcover : ∀ p : P, p.val ∈ coefficientSupport (J ∪ K)) :
    restrictedOutsideDownsetIdeal P J hJ ⊓ restrictedOutsideDownsetIdeal P K hK = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply Subtype.ext
  apply coefficients.injective
  ext a
  change coefficients p.val a = 0
  by_cases haJ : a ∈ J
  · exact (mem_restrictedOutsideDownsetIdeal P J hJ p).mp hp.1 a haJ
  · by_cases haK : a ∈ K
    · exact (mem_restrictedOutsideDownsetIdeal P K hK p).mp hp.2 a haK
    · exact hcover p a (fun h => h.elim haJ haK)

noncomputable def downsetPairQuotientMap
    (J K : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (hK : IsLowerSet K) :
    P →ₗ⁅ℚ⁆ (P ⧸ restrictedOutsideDownsetIdeal P J hJ) ×
      (P ⧸ restrictedOutsideDownsetIdeal P K hK) :=
  (lieQuotientMap (restrictedOutsideDownsetIdeal P J hJ)).prod
    (lieQuotientMap (restrictedOutsideDownsetIdeal P K hK))

theorem downsetPairQuotientMap_injective
    (J K : Set (σ →₀ ℕ)) (hJ : IsLowerSet J) (hK : IsLowerSet K)
    (hcover : ∀ p : P, p.val ∈ coefficientSupport (J ∪ K)) :
    Function.Injective (downsetPairQuotientMap P J K hJ hK) := by
  intro p q hpq
  apply sub_eq_zero.mp
  have hzero : downsetPairQuotientMap P J K hJ hK (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hmem : p - q ∈ restrictedOutsideDownsetIdeal P J hJ ⊓
      restrictedOutsideDownsetIdeal P K hK := by
    constructor
    · exact (lieQuotientMap_eq_zero _ _).mp (congrArg Prod.fst hzero)
    · exact (lieQuotientMap_eq_zero _ _).mp (congrArg Prod.snd hzero)
  rw [restrictedOutsideDownsetIdeal_inf_eq_bot P J K hJ hK hcover] at hmem
  exact (LieSubmodule.mem_bot _).mp hmem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeightedLieDegreeLengthSpan
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

def weightedLieDegreeLengthSpan (v : I → L) (w : I → ℕ) (d k : ℕ) : Submodule ℚ L :=
  Submodule.span ℚ {x | ∃ a : FreeMagma I, d ≤ lieTreeWeight w a ∧ k ≤ a.length ∧ lieTreeEval v a = x}

theorem weightedLieDegreeLengthSpan_antitone (v : I → L) (w : I → ℕ)
    {d e k l : ℕ} (hde : d ≤ e) (hkl : k ≤ l) :
    weightedLieDegreeLengthSpan v w e l ≤ weightedLieDegreeLengthSpan v w d k := by
  apply Submodule.span_mono
  rintro x ⟨a, ha, hk, rfl⟩
  exact ⟨a, hde.trans ha, hkl.trans hk, rfl⟩

theorem weightedLieDegreeLengthSpan_lie_mem (v : I → L) (w : I → ℕ)
    {d e k l : ℕ} {x y : L}
    (hx : x ∈ weightedLieDegreeLengthSpan v w d k)
    (hy : y ∈ weightedLieDegreeLengthSpan v w e l) :
    ⁅x, y⁆ ∈ weightedLieDegreeLengthSpan v w (d + e) (k + l) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, ha, hk, rfl⟩ := hx
    obtain ⟨b, hb, hl, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * b, Nat.add_le_add ha hb, Nat.add_le_add hk hl, rfl⟩
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem weightedLieUpperSpan_map_le_degreeLengthSpan (φ : L →ₗ⁅ℚ⁆ M)
    (v : I → L) (w : I → ℕ) (d : ℕ) :
    (weightedLieUpperSpan v w d).map φ.toLinearMap ≤
      weightedLieDegreeLengthSpan (fun i => φ (v i)) w d 1 := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro x ⟨a, ha, rfl⟩
  change φ (lieTreeEval v a) ∈ weightedLieDegreeLengthSpan (fun i => φ (v i)) w d 1
  rw [map_lieTreeEval]
  exact Submodule.subset_span ⟨a, ha, a.length_pos, rfl⟩

theorem FilteredLieTree.map_eval_mem_degreeLengthSpan {s : ℕ}
    {F : NilpotentLieFiltration L s} (φ : L →ₗ⁅ℚ⁆ M) (v : I → M) (w : I → ℕ)
    (hspan : ∀ d, 0 < d → ∀ x ∈ F.layer d, φ x ∈ weightedLieDegreeLengthSpan v w d 1)
    {d k : ℕ} (a : FilteredLieTree F d k) :
    φ a.eval ∈ weightedLieDegreeLengthSpan v w d k := by
  induction a with
  | leaf hd x hx => exact hspan _ hd x hx
  | bracket a b ha hb =>
    rw [FilteredLieTree.eval_bracket, φ.map_lie]
    exact weightedLieDegreeLengthSpan_lie_mem v w ha hb

theorem weightedLieDegreeLengthSpan_top_le_ker {A : Type*} [AddCommGroup A] [Module ℚ A]
    {s r : ℕ} (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (η : L →ₗ[ℚ] A)
    (hzero : ∀ a : FreeMagma I, lieTreeWeight w a = s → a.length = r → η (lieTreeEval v a) = 0) :
    weightedLieDegreeLengthSpan v w s r ≤ η.ker := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, ha, hk, rfl⟩
  change η (lieTreeEval v a) = 0
  by_cases hd : lieTreeWeight w a = s
  · by_cases hr : a.length = r
    · exact hzero a hd hr
    · have hm := F.lieTreeEval_mem_length v w hv a
      rw [F.layer_eq_bot_of_past_top (Or.inr ⟨hd.symm, by omega⟩), Submodule.mem_bot] at hm
      rw [hm, map_zero]
  · have hm := F.lieTreeEval_mem_length v w hv a
    rw [F.layer_eq_bot_of_past_top (Or.inl (by omega)), Submodule.mem_bot] at hm
    rw [hm, map_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.HomogeneousLieSpan
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

def homogeneousLieSpan (v : I → L) (g : I → σ →₀ ℕ) (S : Set (σ →₀ ℕ)) : Submodule ℚ L :=
  Submodule.span ℚ {x | ∃ a : FreeMagma I, lieTreeMultidegree g a ∈ S ∧ lieTreeEval v a = x}

theorem homogeneousLieSpan_mono (v : I → L) (g : I → σ →₀ ℕ)
    {S T : Set (σ →₀ ℕ)} (hST : S ⊆ T) : homogeneousLieSpan v g S ≤ homogeneousLieSpan v g T := by
  apply Submodule.span_mono
  rintro x ⟨a, ha, rfl⟩
  exact ⟨a, hST ha, rfl⟩

@[simp] theorem homogeneousLieSpan_empty (v : I → L) (g : I → σ →₀ ℕ) :
    homogeneousLieSpan v g ∅ = ⊥ := by
  simp [homogeneousLieSpan]

structure LieGradingExpansion (v : I → L) (g : I → σ →₀ ℕ) where
  expand : L →ₗ[ℚ] VectorPolynomial σ ℚ L
  expand_tree : ∀ a, expand (lieTreeEval v a) = monomial (lieTreeMultidegree g a) (lieTreeEval v a)
  eval_one : ∀ x, eval (fun _ : σ => (1 : ℚ)) (expand x) = x

namespace LieGradingExpansion

variable {v : I → L} {g : I → σ →₀ ℕ} (E : LieGradingExpansion v g)

noncomputable def component (α : σ →₀ ℕ) : L →ₗ[ℚ] L :=
  (Finsupp.lapply α).comp (coefficients.toLinearMap.comp E.expand)

@[simp] theorem component_apply (α : σ →₀ ℕ) (x : L) :
    E.component α x = coefficients (E.expand x) α := rfl

theorem component_tree [DecidableEq σ] (α : σ →₀ ℕ) (a : FreeMagma I) :
    E.component α (lieTreeEval v a) =
      if lieTreeMultidegree g a = α then lieTreeEval v a else 0 := by
  classical
  rw [component_apply, E.expand_tree, coefficients_monomial]
  simp only [Finsupp.single_apply]

theorem component_mem_span {S : Set (σ →₀ ℕ)} {x : L} (hx : x ∈ homogeneousLieSpan v g S)
    (α : σ →₀ ℕ) : E.component α x ∈ homogeneousLieSpan v g (S ∩ {α}) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [E.component_tree]
    split_ifs with h
    · exact Submodule.subset_span ⟨a, ⟨ha, h⟩, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem component_eq_zero {S : Set (σ →₀ ℕ)} {x : L} (hx : x ∈ homogeneousLieSpan v g S)
    {α : σ →₀ ℕ} (hα : α ∉ S) : E.component α x = 0 := by
  have hc := E.component_mem_span hx α
  have he : S ∩ {α} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro β ⟨hβ, rfl⟩
    exact hα hβ
  rw [he, homogeneousLieSpan_empty, Submodule.mem_bot] at hc
  exact hc

include E in
theorem span_inter (S T : Set (σ →₀ ℕ)) :
    homogeneousLieSpan v g (S ∩ T) = homogeneousLieSpan v g S ⊓ homogeneousLieSpan v g T := by
  apply le_antisymm
  · exact le_inf (homogeneousLieSpan_mono v g Set.inter_subset_left)
      (homogeneousLieSpan_mono v g Set.inter_subset_right)
  · intro x hx
    have hc : ∀ α, coefficients (E.expand x) α ∈ homogeneousLieSpan v g (S ∩ T) := by
      intro α
      change E.component α x ∈ homogeneousLieSpan v g (S ∩ T)
      by_cases hα : α ∈ T
      · apply homogeneousLieSpan_mono v g _ (E.component_mem_span hx.1 α)
        rintro β ⟨hβ, rfl⟩
        exact ⟨hβ, hα⟩
      · rw [E.component_eq_zero hx.2 hα]
        exact Submodule.zero_mem _
    have h := (eval_mem_iff_coefficients (homogeneousLieSpan v g (S ∩ T)) (E.expand x)).mpr
      hc (fun _ : σ => (1 : ℚ))
    rwa [E.eval_one] at h

end LieGradingExpansion
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MarkedLieSpan
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L]

def markedLieSpan (v : I → L) (w : I → ℕ) (marked : I → Bool) (d k l : ℕ) : Submodule ℚ L :=
  Submodule.span ℚ {x | ∃ a : FreeMagma I, d ≤ lieTreeWeight w a ∧
    k ≤ lieTreeMarkedCount marked a ∧ l ≤ a.length ∧ lieTreeEval v a = x}

theorem markedLieSpan_antitone (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d e k m l n : ℕ} (hde : d ≤ e) (hkm : k ≤ m) (hln : l ≤ n) :
    markedLieSpan v w marked e m n ≤ markedLieSpan v w marked d k l := by
  apply Submodule.span_mono
  rintro x ⟨a, hd, hk, hl, rfl⟩
  exact ⟨a, hde.trans hd, hkm.trans hk, hln.trans hl, rfl⟩

theorem markedLieSpan_lie_mem (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d e k m l n : ℕ} {x y : L}
    (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : y ∈ markedLieSpan v w marked e m n) :
    ⁅x, y⁆ ∈ markedLieSpan v w marked (d + e) (k + m) (l + n) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a, hd, hk, hl, rfl⟩ := hx
    obtain ⟨b, he, hm, hn, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * b, Nat.add_le_add hd he,
      Nat.add_le_add hk hm, Nat.add_le_add hl hn, rfl⟩
  | zero_left y _ => rw [zero_lie]; exact Submodule.zero_mem _
  | zero_right x _ => rw [lie_zero]; exact Submodule.zero_mem _
  | add_left x y z _ _ _ hx hy => rw [add_lie]; exact Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => rw [lie_add]; exact Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h

theorem markedLieSpan_leaf (v : I → L) (w : I → ℕ) (marked : I → Bool) (i : I) :
    v i ∈ markedLieSpan v w marked (w i) (if marked i then 1 else 0) 1 :=
  Submodule.subset_span ⟨.of i, le_rfl, le_rfl, le_rfl, rfl⟩

theorem markedLieSpan_zero_marked (v : I → L) (w : I → ℕ) (marked : I → Bool) (d l : ℕ) :
    markedLieSpan v w marked d 0 l = weightedLieDegreeLengthSpan v w d l := by
  unfold markedLieSpan weightedLieDegreeLengthSpan
  congr 1
  ext x
  simp only [Nat.zero_le, true_and]

theorem markedLieSpan_le_layer {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d k l : ℕ) :
    markedLieSpan v w marked d k l ≤ F.layer d l := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, hd, _, hl, rfl⟩
  exact F.degree_antitone l hd
    (F.rank_antitone (lieTreeWeight w a) hl (F.lieTreeEval_mem_length v w hv a))

theorem markedLieSpan_top_le_ker {A : Type*} [AddCommGroup A] [Module ℚ A]
    {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (k : ℕ) (η : L →ₗ[ℚ] A)
    (hzero : ∀ a : FreeMagma I, lieTreeWeight w a = s → a.length = r →
      k ≤ lieTreeMarkedCount marked a → η (lieTreeEval v a) = 0) :
    markedLieSpan v w marked s k r ≤ η.ker := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, hd, hk, hl, rfl⟩
  change η (lieTreeEval v a) = 0
  by_cases he : lieTreeWeight w a = s
  · by_cases hn : a.length = r
    · exact hzero a he hn hk
    · have hm := F.lieTreeEval_mem_length v w hv a
      rw [F.layer_eq_bot_of_past_top (Or.inr ⟨he.symm, by omega⟩), Submodule.mem_bot] at hm
      rw [hm, map_zero]
  · have hm := F.lieTreeEval_mem_length v w hv a
    rw [F.layer_eq_bot_of_past_top (Or.inl (by omega)), Submodule.mem_bot] at hm
    rw [hm, map_zero]

theorem markedLieSpan_marked_terminal {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d l : ℕ) :
    markedLieSpan v w marked d (s + 1) l = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro x ⟨a, _, hk, _, rfl⟩
  have hcount := (lieTreeMarkedCount_le_length marked a).trans (lieTree_length_le_weight w hw a)
  have hs : s < lieTreeWeight w a := by omega
  have hm := F.lieTreeEval_mem_length v w hv a
  rw [F.layer_eq_bot_of_past_top (Or.inl hs)] at hm
  exact hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmoothSpatialProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def scalarSpatialIndexAllowance (I : Type*) [Fintype I] (B : ℕ) : ℝ :=
  (B : ℝ)^(Fintype.card I + 1)

noncomputable def scalarSpatialInverseAllowance (I : Type*) [Fintype I] (B : ℕ) : ℝ :=
  (Fintype.card I + 1 : ℝ) * ((Fintype.card I + 1).factorial : ℝ) * B

theorem scalarSpatial_probability_comparison {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    {L B : ℕ} {H R Rn ρ ξ F : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H)
    (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x) (hroot : ∀ j, |root j| ≤ (L : ℤ))
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ) (hQ : ∀ j, 0 < Q j)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * H)
    (f : (UnselectedColumn s → ℝ) × ((Unit ⊕ I) → ℝ) → ℝ) (g : (N → ℝ) → ℝ)
    (hf0 : ∀ p, 0 ≤ f p) (hg0 : ∀ n, 0 ≤ g n)
    {K Kfull : ℝ≥0} (hf : LipschitzWith K f) (hg : Continuous g)
    (hfull : LipschitzWith Kfull (splitFreeProfile f g))
    (hR : 0 ≤ R) (hRn : 0 ≤ Rn) (hρ : 0 < ρ) (hF : 0 ≤ F)
    (hscale : ρ ≤ H / L) (hscaleQ : ∀ j, ρ ≤ Q j)
    (hsmall : ((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I ≤ ρ)
    (hfs : ∀ p, R < ‖p‖ → f p = 0) (hgs : ∀ n, Rn < ‖n‖ → g n = 0)
    (hfmass : (∫ p, f p) = 1) (hgmass : (∫ n, g n) = 1)
    (hsmallMass : (2 * max R Rn + 2) ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) * Kfull *
      ((((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I) / ρ) ≤ 1 / 2)
    (hbound : ∀ p, ‖splitFreeProfile f g p‖ ≤ F) :
    ∃ hM : 0 < scaledInputMass (splitFreeProfile f g) (spatialPivotScale I H L)
        (Sum.elim (fun _ : UnselectedColumn s => H / L) Q),
      let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
      let A' := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
      let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
        (one_div_pos.mpr (by exact_mod_cast hB)) hx
      let hS := spatialPivotScale_pos I hH (by exact_mod_cast hL)
      let hFree : ∀ j, 0 < Sum.elim (fun _ : UnselectedColumn s => H / L) Q j :=
        fun j => Sum.rec (fun _ => div_pos hH (by exact_mod_cast hL)) (fun j => hQ j) j
      let p := integerImagePMF A (Matrix.fromCols A' C) (splitFreeProfile f g)
        (splitFreeProfile_nonneg hf0 hg0) (spatialPivotScale I H L)
        (Sum.elim (fun _ : UnselectedColumn s => H / L) Q) hS hFree
        (splitFreeProfile_zero_outside hfs hgs) hM
      let w := maskedIntegerImageDensity A (Matrix.fromCols A' C) (fun _ => H)
        (normalizedFiberDensity A hA A' (spatialPivotScale I H L) (fun _ => H)
          (fun _ => H / L) hS (fun _ => hH) f)
      let E := (normalizedFiberErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
          (scalarSpatialIndexAllowance I B) (scalarSpatialInverseAllowance I B)
          (Fintype.card (UnselectedColumn s ⊕ N)) (max R Rn) F Kfull * (Fintype.card (Unit ⊕ I)).factorial) *
            (L : ℝ)^(Fintype.card (Unit ⊕ I)) / ρ +
        scalarSpatialIndexAllowance I B *
          (spatialKernelErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s))
            (scalarSpatialInverseAllowance I B) R K * (Fintype.card N * ξ * Rn))
      (∀ v, |(∏ _i : Unit ⊕ I, H) * (p v).toReal - w v| ≤ E) ∧
      (∀ (t : Finset ((Unit ⊕ I) → ℤ)) (weight : ((Unit ⊕ I) → ℤ) → ℝ)
          (φ : ((Unit ⊕ I) → ℤ) → ℂ),
        (∀ v ∈ t, 0 ≤ weight v) → (∀ v ∈ t, ‖φ v‖ ≤ 1) →
        ‖(𝔼 v ∈ t, ((weight v * ((∏ _i : Unit ⊕ I, H) * (p v).toReal) : ℝ) : ℂ) * φ v) -
          (𝔼 v ∈ t, ((weight v * w v : ℝ) : ℂ) * φ v)‖ ≤ E * (𝔼 v ∈ t, weight v)) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
  let A' := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
  have hA : A.det ≠ 0 := goodScalarKernelTuple_spatial_det_ne_zero s x root (one_div_pos.mpr hB') hx
  have hFree : ∀ j, 0 < Sum.elim (fun _ : UnselectedColumn s => H / L) Q j := by
    intro j
    cases j with
    | inl j => exact div_pos hH hL'
    | inr j => exact hQ j
  have hscaleFree : ∀ j, ρ ≤ Sum.elim (fun _ : UnselectedColumn s => H / L) Q j := by
    intro j
    cases j with
    | inl j => exact hscale
    | inr j => exact hscaleQ j
  have hdet : (A.det.natAbs : ℝ) ≤ ((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I := by
    exact_mod_cast scalarSpatialPivot_det_bound s x root
  have hcoeff : ∀ i j, |(A i j : ℝ)| ≤ 1 * (L : ℝ)^1 := by
    intro i j
    simpa only [one_mul, pow_one, Int.cast_abs] using
      (show ((|(A i j : ℤ)| : ℤ) : ℝ) ≤ (L : ℝ) by exact_mod_cast scalarSpatialPivot_coeff_bound s x root hL hroot i j)
  have hmass : (2 * max R Rn + 2) ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) * Kfull *
      ((A.det.natAbs : ℝ) / ρ) ≤ 1 / 2 := by
    apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet hρ.le) (by positivity)) hsmallMass
  have hindex : ((pivotFullImage A (Matrix.fromCols A' C)).toAddSubgroup.index : ℝ) ≤ scalarSpatialIndexAllowance I B := by
    dsimp only [A, A', scalarSpatialIndexAllowance]
    exact_mod_cast selectedSpatial_extended_index root (scalarCubeDifferenceMatrix x) s C hx.2
  have hinv : ‖(normalizedPivotEquiv A hA (spatialPivotScale I H L) (fun _ => H)
      (spatialPivotScale_pos I hH hL') (fun _ => hH)).symm.toContinuousLinearMap‖ ≤ scalarSpatialInverseAllowance I B := by
    simpa only [scalarSpatialInverseAllowance, one_div, div_inv_eq_mul] using
      scalarSpatialPivot_inverse_bound s x root (one_div_pos.mpr hB') hx hH hL hroot
  have hcol := scalarSpatial_free_norm_bound s x root C Q hL hH hξ1 (fun j => (hQ j).le) hroot hC
  have hmove := normalizedIntegerColumns_displacement C Q hH hξ0 hRn (fun j => (hQ j).le) hC g hgs
  have h := normalizedSpatial_probability_comparison A hA A' C (spatialPivotScale I H L) (fun _ => H)
    (fun _ : UnselectedColumn s => H / L) Q (spatialPivotScale_pos I hH hL') (fun _ => hH) hFree
    f g hf0 hg0 hf hg hfull 1 hR (by positivity) hρ hF (spatialPivotScale_lower I hH.le hL hscale)
    hscaleFree (hdet.trans hsmall) hcoeff hfs hgs hfmass hgmass hmass hbound hindex hinv hcol hmove
  simpa only [Nat.one_mul, one_pow, mul_one] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def smoothSpatialError {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (B L : ℕ) (ρ ξ : ℝ) : ℝ :=
  (normalizedFiberErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
    (scalarSpatialIndexAllowance I B) (scalarSpatialInverseAllowance I B)
    (Fintype.card (UnselectedColumn s ⊕ N)) 1 1
    ((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz) *
      (Fintype.card (Unit ⊕ I)).factorial) * (L : ℝ)^(Fintype.card (Unit ⊕ I)) / ρ +
    scalarSpatialIndexAllowance I B *
      (spatialKernelErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s))
        (scalarSpatialInverseAllowance I B) 1
        ((Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz) *
          (Fintype.card N * ξ))

theorem smoothSpatial_probability_comparison {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    {L B : ℕ} {H ρ ξ : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H)
    (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x) (hroot : ∀ j, |root j| ≤ (L : ℤ))
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ) (hQ : ∀ j, 0 < Q j)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * H)
    (hρ : 0 < ρ) (hscale : ρ ≤ H / L) (hscaleQ : ∀ j, ρ ≤ Q j)
    (hsmall : ((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I ≤ ρ)
    (hsmallMass : 4 ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) *
      (((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) : ℝ) *
        probabilityProfileLipschitz) *
      ((((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I) / ρ) ≤ 1 / 2) :
    let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
    let A' := selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hB)) hx
    let hS := spatialPivotScale_pos I hH (by exact_mod_cast hL)
    let hFree : ∀ j, 0 < Sum.elim (fun _ : UnselectedColumn s => H / L) Q j :=
      fun j => Sum.rec (fun _ => div_pos hH (by exact_mod_cast hL)) (fun j => hQ j) j
    let p := smoothIntegerImagePMF A (Matrix.fromCols A' C) (spatialPivotScale I H L)
      (Sum.elim (fun _ : UnselectedColumn s => H / L) Q) hS hFree
    let w := maskedIntegerImageDensity A (Matrix.fromCols A' C) (fun _ => H)
      (normalizedFiberDensity A hA A' (spatialPivotScale I H L) (fun _ => H)
        (fun _ => H / L) hS (fun _ => hH) (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)))
    (∀ v, |(∏ _i : Unit ⊕ I, H) * (p v).toReal - w v| ≤ smoothSpatialError N s B L ρ ξ) ∧
    (∀ (t : Finset ((Unit ⊕ I) → ℤ)) (weight : ((Unit ⊕ I) → ℤ) → ℝ)
        (φ : ((Unit ⊕ I) → ℤ) → ℂ),
      (∀ v ∈ t, 0 ≤ weight v) → (∀ v ∈ t, ‖φ v‖ ≤ 1) →
      ‖(𝔼 v ∈ t, ((weight v * ((∏ _i : Unit ⊕ I, H) * (p v).toReal) : ℝ) : ℂ) * φ v) -
        (𝔼 v ∈ t, ((weight v * w v : ℝ) : ℂ) * φ v)‖ ≤
          smoothSpatialError N s B L ρ ξ * (𝔼 v ∈ t, weight v)) := by
  have hfull : LipschitzWith
      ((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz)
      (splitFreeProfile (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N)) := by
    rw [splitFreeProfile_smooth]
    exact smoothSplitProfile_lipschitz _ _
  have hbound : ∀ p, ‖splitFreeProfile
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N) p‖ ≤ 1 := by
    rw [splitFreeProfile_smooth]
    exact smoothSplitProfile_norm_le _ _
  have hmass : (2 * max (1 : ℝ) 1 + 2) ^
      (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) *
      ((((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) *
        probabilityProfileLipschitz) : ℝ≥0) : ℝ) *
      ((((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I) / ρ) ≤ 1 / 2 := by
    simpa only [max_self, show (2 : ℝ) * 1 + 2 = 4 by norm_num,
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast] using hsmallMass
  obtain ⟨hM, h⟩ := scalarSpatial_probability_comparison s x root hB hL hH hx hroot C Q hQ
    hξ0 hξ1 hC (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N)
    (fun p => (smoothSplitProfile_range _ _ p).1) (fun n => (smoothProductProfile_range _ n).1)
    (smoothSplitProfile_lipschitz _ _) (smoothProductProfile_contDiff N).continuous hfull
    zero_le_one zero_le_one hρ zero_le_one hscale hscaleQ hsmall
    (smoothSplitProfile_zero_outside _ _) (smoothProductProfile_zero_outside _)
    (smoothSplitProfile_integral _ _) (smoothProductProfile_integral _) hmass hbound
  simpa only [splitFreeProfile_smooth, max_self, mul_one, smoothSpatialError,
    smoothIntegerImagePMF] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmoothSelectedSpatialLaw
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def selectedFullSpatialColumnEquiv {I J : Type*} [Fintype I]
    (s : I ↪ J) (N : Type*) :
    (Unit ⊕ I) ⊕ (UnselectedColumn s ⊕ N) ≃ (Unit ⊕ J) ⊕ N :=
  (Equiv.sumAssoc (Unit ⊕ I) (UnselectedColumn s) N).symm.trans
    (Equiv.sumCongr (selectedSpatialColumnEquiv s) (Equiv.refl N))

theorem selectedFullSpatial_fromCols {I J N : Type*} [Fintype I]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) (C : Matrix (Unit ⊕ I) N ℤ) :
    Matrix.fromCols (selectedSpatialPivot root D s)
        (Matrix.fromCols (selectedSpatialFreeColumns root D s) C) =
      (Matrix.fromCols (rootDifferenceMatrix root D) C).submatrix id
        (selectedFullSpatialColumnEquiv s N) := by
  ext i k
  cases k with
  | inl k => cases k <;> cases i <;> rfl
  | inr k => cases k <;> cases i <;> rfl

theorem selectedFullSpatial_scale {I J N : Type*} [Fintype I]
    (s : I ↪ J) (H L : ℝ) (Q : N → ℝ) :
    Sum.elim (spatialPivotScale I H L) (Sum.elim (fun _ : UnselectedColumn s => H / L) Q) =
      (Sum.elim (spatialPivotScale J H L) Q) ∘ selectedFullSpatialColumnEquiv s N := by
  funext k
  cases k with
  | inl k => cases k <;> rfl
  | inr k => cases k <;> rfl

theorem smoothSelectedSpatial_original_law {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) (C : Matrix (Unit ⊕ I) N ℤ)
    {H L : ℝ} (hH : 0 < H) (hL : 0 < L) (Q : N → ℝ) (hQ : ∀ j, 0 < Q j) :
    smoothIntegerImagePMF (selectedSpatialPivot root D s)
      (Matrix.fromCols (selectedSpatialFreeColumns root D s) C)
      (spatialPivotScale I H L) (Sum.elim (fun _ : UnselectedColumn s => H / L) Q)
      (spatialPivotScale_pos I hH hL) (fun k => Sum.rec (fun _ => div_pos hH hL) hQ k) =
    smoothMatrixImagePMF (Matrix.fromCols (rootDifferenceMatrix root D) C)
      (Sum.elim (spatialPivotScale J H L) Q)
      (fun k => Sum.rec (spatialPivotScale_pos J hH hL) hQ k) := by
  rw [smoothIntegerImagePMF_eq_matrix, selectedFullSpatial_fromCols]
  simpa only [← selectedFullSpatial_scale s H L Q] using
    smoothMatrixImagePMF_reindex (Matrix.fromCols (rootDifferenceMatrix root D) C)
      (selectedFullSpatialColumnEquiv s N) (Sum.elim (spatialPivotScale J H L) Q)
      (fun k => Sum.rec (spatialPivotScale_pos J hH hL) hQ k)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MaskedDensityTranslation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem maskedIntegerImageDensity_shift_error {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ)
    (f : (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (s : I → ℤ) (hs : s ∈ pivotFullImage A B) {G : ℝ}
    (hi : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G) (v : I → ℤ) :
    |maskedIntegerImageDensity A B P f (v + s) - maskedIntegerImageDensity A B P f v| ≤
      G * K * ‖fun i => (s i : ℝ) / P i‖ := by
  classical
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hi
  have hm : v + s ∈ pivotFullImage A B ↔ v ∈ pivotFullImage A B := by
    constructor
    · intro h
      simpa only [add_sub_cancel_right] using (pivotFullImage A B).sub_mem h hs
    · intro h
      exact (pivotFullImage A B).add_mem h hs
  have hd : (fun i => ((v + s) i : ℝ) / P i) - (fun i => (v i : ℝ) / P i) =
      (fun i => (s i : ℝ) / P i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Int.cast_add, add_div, add_sub_cancel_left]
  have hf' := hf.dist_le_mul (fun i => ((v + s) i : ℝ) / P i) (fun i => (v i : ℝ) / P i)
  rw [Real.dist_eq, dist_eq_norm, hd] at hf'
  by_cases hv : v ∈ pivotFullImage A B
  · simp only [maskedIntegerImageDensity, hm.mpr hv, hv, ite_true, ← mul_sub, abs_mul]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hi hf' (abs_nonneg _) hG).trans_eq (mul_assoc _ _ _).symm
  · have hvs : v + s ∉ pivotFullImage A B := fun h => hv (hm.mp h)
    simp only [maskedIntegerImageDensity, hvs, hv, ite_false, sub_self, abs_zero]
    positivity

theorem residueMaskedDensity_shift_error {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C D : Matrix I N ℤ)
    (m : ℕ) (hp : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hCD : integerResidueMatrix C m = integerResidueMatrix D m)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (s : I → ℤ) (hs : s ∈ integerScalarLattice I (m : ℤ)) {G : ℝ}
    (hi : ((pivotFullImage A (Matrix.fromCols B D)).toAddSubgroup.index : ℝ) ≤ G)
    (v : I → ℤ) :
    |maskedIntegerImageDensity A (Matrix.fromCols B C) P f (v + s) -
      maskedIntegerImageDensity A (Matrix.fromCols B D) P f v| ≤
      G * K * ‖fun i => (s i : ℝ) / P i‖ := by
  rw [maskedIntegerImageDensity_eq_of_kernel_residues A B C D m hp hCD]
  apply maskedIntegerImageDensity_shift_error A (Matrix.fromCols B D) P f hf s _ hi v
  rw [pivotFullImage_split]
  exact (show pivotFullImage A B ≤ _ from le_sup_left) (hp hs)

theorem shiftedMass_residueMask_error {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (C D : Matrix I N ℤ)
    (m : ℕ) (hp : integerScalarLattice I (m : ℤ) ≤ pivotFullImage A B)
    (hCD : integerResidueMatrix C m = integerResidueMatrix D m)
    (P : I → ℝ) (f : (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (s : I → ℤ) (hs : s ∈ integerScalarLattice I (m : ℤ)) {G E : ℝ}
    (hi : ((pivotFullImage A (Matrix.fromCols B D)).toAddSubgroup.index : ℝ) ≤ G)
    (mass : (I → ℤ) → ℝ)
    (he : ∀ v, |mass v - maskedIntegerImageDensity A (Matrix.fromCols B C) P f v| ≤ E)
    (v : I → ℤ) :
    |mass (v + s) - maskedIntegerImageDensity A (Matrix.fromCols B D) P f v| ≤
      E + G * K * ‖fun i => (s i : ℝ) / P i‖ :=
  (abs_sub_le _ _ _).trans (add_le_add (he (v + s))
    (residueMaskedDensity_shift_error A B C D m hp hCD P f hf s hs hi v))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelJetSupportIdentity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem realJetMatrix_monomial_congr_support {α K I J : Type*} [DecidableEq α]
    (e : J → K →₀ ℕ) (v u : Finset α → K → ℝ) (rows : I → Finset α)
    (he : ∀ j t k, k ∈ (e j).support → v t k = u t k) :
    realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) v rows =
      realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) u rows := by
  funext i j
  apply congrArg (fun f => booleanCoefficient f (rows i))
  funext t
  simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod]
  exact Finset.prod_congr rfl (fun k hk => congrArg (fun a => a^e j k) (he j t k hk))

theorem normalizedIntegerKernelJetMatrix_eq_support {α K I J : Type*} [DecidableEq α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J → K →₀ ℕ) (v : Finset α → K → ℤ) (u : Finset α → K → ℝ)
    (rows : I → Finset α) (T : K → ℝ) {H : ℝ} (hH : H ≠ 0)
    (he : ∀ j t k, k ∈ (e j).support → (v t k : ℝ)/T k = u t k) :
    normalizedIntegerColumns (integerJetMatrix (fun j => MvPolynomial.monomial (e j) 1) v rows)
      (fun j => H/monomialScale T (e j)) (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) u rows := by
  rw [normalizedIntegerMonomialJetMatrix_eq e v rows T hH]
  exact realJetMatrix_monomial_congr_support e _ u rows he

theorem normalizedCubeTuple_eq_of_frozen {Z X K α : Type*} [Fintype α] [DecidableEq α]
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (x y : X → ℝ) (k : K)
    (hk : ∀ r, ∃ j, input k r = Sum.inl j) (t : Finset α) :
    normalizedCubeTuple input z x t k = normalizedCubeTuple input z y t k := by
  unfold normalizedCubeTuple
  apply Finset.sum_congr rfl
  intro r _
  obtain ⟨j, hj⟩ := hk r
  simp only [hj, Sum.elim_inl]

theorem kernelJetMatrix_ignore_active {Z X K α I J : Type*} [Fintype α] [DecidableEq α]
    (e : J → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : I → Finset α) (x y : X → ℝ)
    (he : ∀ j k, k ∈ (e j).support → ∀ r, ∃ a, input k r = Sum.inl a) :
    realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) (normalizedCubeTuple input z x) rows =
      realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) (normalizedCubeTuple input z y) rows :=
  realJetMatrix_monomial_congr_support e _ _ rows
    (fun j t k hk => normalizedCubeTuple_eq_of_frozen input z x y k (he j k hk) t)

theorem normalized_frozenKernelJetMatrix {Z X K α I J : Type*} [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : J → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : I → Finset α) (v : Finset α → K → ℤ) (T : K → ℝ) {H : ℝ} (hH : H ≠ 0)
    (hcoords : ∀ j t k, k ∈ (e j).support → (v t k : ℝ)/T k = normalizedCubeTuple input z 0 t k)
    (hfrozen : ∀ j k, k ∈ (e j).support → ∀ r, ∃ a, input k r = Sum.inl a) (x : X → ℝ) :
    normalizedIntegerColumns (integerJetMatrix (fun j => MvPolynomial.monomial (e j) 1) v rows)
      (fun j => H/monomialScale T (e j)) (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) (normalizedCubeTuple input z x) rows :=
  (normalizedIntegerKernelJetMatrix_eq_support e v _ rows T hH hcoords).trans
    (kernelJetMatrix_ignore_active e input z rows 0 x hfrozen)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedFiberRescaling
noncomputable section
namespace OAI

section

namespace Erdos3

theorem normalizedFiberDensity_normalized_congr {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S₁ S₂ P₁ P₂ : I → ℝ) (T₁ T₂ : J → ℝ)
    (hS₁ : ∀ i, 0 < S₁ i) (hS₂ : ∀ i, 0 < S₂ i)
    (hP₁ : ∀ i, 0 < P₁ i) (hP₂ : ∀ i, 0 < P₂ i)
    (hp : normalizedIntegerPivot A S₁ P₁ = normalizedIntegerPivot A S₂ P₂)
    (hb : normalizedIntegerColumns B T₁ P₁ = normalizedIntegerColumns B T₂ P₂)
    (f : (J → ℝ) × (I → ℝ) → ℝ) :
    normalizedFiberDensity A hA B S₁ P₁ T₁ hS₁ hP₁ f =
      normalizedFiberDensity A hA B S₂ P₂ T₂ hS₂ hP₂ f := by
  have he : normalizedPivotEquiv A hA S₁ P₁ hS₁ hP₁ = normalizedPivotEquiv A hA S₂ P₂ hS₂ hP₂ := by
    ext v i
    change ((normalizedPivotEquiv _ _ _ _ _ _).toContinuousLinearMap v) i =
      ((normalizedPivotEquiv _ _ _ _ _ _).toContinuousLinearMap v) i
    rw [normalizedPivotEquiv_coe, normalizedPivotEquiv_coe, hp]
  unfold normalizedFiberDensity
  rw [he, hb]

theorem normalizedFiberDensity_common_scale {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S₁ S₂ P₁ P₂ : I → ℝ) (T₁ T₂ : J → ℝ)
    (hS₁ : ∀ i, 0 < S₁ i) (hS₂ : ∀ i, 0 < S₂ i)
    (hP₁ : ∀ i, 0 < P₁ i) (hP₂ : ∀ i, 0 < P₂ i)
    {c : ℝ} (hc : c ≠ 0) (hs : ∀ i, S₁ i = c * S₂ i)
    (hp : ∀ i, P₁ i = c * P₂ i) (ht : ∀ j, T₁ j = c * T₂ j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) :
    normalizedFiberDensity A hA B S₁ P₁ T₁ hS₁ hP₁ f =
      normalizedFiberDensity A hA B S₂ P₂ T₂ hS₂ hP₂ f := by
  apply normalizedFiberDensity_normalized_congr A hA B S₁ S₂ P₁ P₂ T₁ T₂ hS₁ hS₂ hP₁ hP₂
  · ext i j
    rw [normalizedIntegerPivot_entry, normalizedIntegerPivot_entry, hs, hp]
    field_simp [hc, (hP₂ i).ne']
  · ext i j
    rw [normalizedIntegerColumns_entry_div, normalizedIntegerColumns_entry_div, ht, hp]
    field_simp [hc, (hP₂ i).ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SelectedDependentMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {I J : Type*} [Fintype I] (s : I ↪ J)
variable (X : J → Type*) [∀ j, MeasurableSpace (X j)]

noncomputable def selectedDependentEquiv :
    ((∀ j : UnselectedColumn s, X j.val) × (∀ i, X (s i))) ≃ᵐ (∀ j, X j) :=
  (MeasurableEquiv.sumPiEquivProdPi
    (fun j : UnselectedColumn s ⊕ I => X (selectedFreeFirstEquiv s j))).symm.trans
      (MeasurableEquiv.piCongrLeft X (selectedFreeFirstEquiv s))

theorem selectedDependentEquiv_symm_unselected (f : ∀ j, X j)
    (j : UnselectedColumn s) :
    ((selectedDependentEquiv s X).symm f).1 j = f j.val := rfl

theorem selectedDependentEquiv_symm_selected (f : ∀ j, X j) (i : I) :
    ((selectedDependentEquiv s X).symm f).2 i = f (s i) := rfl

theorem selectedDependentEquiv_eq_of_coordinates (f : ∀ j, X j)
    (p : (∀ j : UnselectedColumn s, X j.val) × (∀ i, X (s i)))
    (hfree : ∀ j : UnselectedColumn s, f j.val = p.1 j)
    (hselected : ∀ i, f (s i) = p.2 i) :
    f = selectedDependentEquiv s X p := by
  apply (selectedDependentEquiv s X).symm.injective
  rw [MeasurableEquiv.symm_apply_apply]
  exact Prod.ext (funext hfree) (funext hselected)

theorem selectedDependentEquiv_measurePreserving [Fintype J]
    (μ : ∀ j, Measure (X j)) [∀ j, SigmaFinite (μ j)] :
    MeasurePreserving (selectedDependentEquiv s X)
      ((Measure.pi (fun j : UnselectedColumn s => μ j.val)).prod
        (Measure.pi (fun i => μ (s i)))) (Measure.pi μ) :=
  (measurePreserving_piCongrLeft μ (selectedFreeFirstEquiv s)).comp
    (measurePreserving_sumPiEquivProdPi_symm
      (fun j : UnselectedColumn s ⊕ I => μ (selectedFreeFirstEquiv s j)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ModularMultilinearSublevelPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Classical

variable {R : Type*} [CommRing R]

theorem multiaffine_eval_fin_cons {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R)
    (hP : degreeOf 0 P ≤ 1) (x : R) (y : Fin n → R) :
    eval (Fin.cons x y) P =
      x * eval y ((finSuccEquiv R n P).coeff 1) +
        eval y ((finSuccEquiv R n P).coeff 0) := by
  rw [eval_eq_eval_mv_eval']
  have hd : (finSuccEquiv R n P).natDegree ≤ 1 := by
    rwa [natDegree_finSuccEquiv]
  calc
    _ = Polynomial.eval x (Polynomial.map (eval y)
        (Polynomial.C ((finSuccEquiv R n P).coeff 1) * Polynomial.X +
          Polynomial.C ((finSuccEquiv R n P).coeff 0))) :=
      congrArg (fun Q => Polynomial.eval x (Polynomial.map (eval y) Q))
        (Polynomial.eq_X_add_C_of_natDegree_le_one hd)
    _ = _ := by simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]; rw [mul_comm]

theorem multiaffine_finSuccEquiv_coeff {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R)
    (hP : ∀ j, degreeOf j P ≤ 1) (i : ℕ) :
    ∀ j, degreeOf j ((finSuccEquiv R n P).coeff i) ≤ 1 := by
  intro j
  exact (degreeOf_coeff_finSuccEquiv P j i).trans (hP j.succ)

theorem fullSquarefree_finSuccEquiv_coeff {n : ℕ} (P : MvPolynomial (Fin (n + 1)) R) :
    ((finSuccEquiv R n P).coeff 1).coeff
        (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin n))).val =
      P.coeff (SquarefreeIndex.ofFinset (Finset.univ : Finset (Fin (n + 1)))).val := by
  rw [finSuccEquiv_coeff_coeff]
  congr 1
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [SquarefreeIndex.ofFinset_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.Conclusions
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace HypergraphBundle

variable {G : Type*} [Fintype G] [DecidableEq G]
  {k r : ℕ}

noncomputable def frozenProjectedEdgeOrderIso
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty) :
    Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) ≃
      {j : Fin k // j ∈ g.image B.projection} := by
  let t := g.image B.projection
  let e := B.orderedConfigurationBundleFace hg hne
  have hcard : t.card = e.lowerRank.1 + 1 := by
    have hedge :
        positiveOrderedFaceEdge e = t := by
      dsimp [e, orderedConfigurationBundleFace, t]
      exact positiveOrderedFaceEdge_ofEdge
        (g.image B.projection)
        (B.projectedEdge_nonempty hg hne)
        (B.projectedEdge_card_le hg)
    calc
      t.card = (positiveOrderedFaceEdge e).card :=
        congrArg Finset.card hedge.symm
      _ = e.rank := positiveOrderedFaceEdge_card e
      _ = e.lowerRank.1 + 1 := rfl
  exact (t.orderIsoOfFin hcard).toEquiv

noncomputable def frozenOccurrenceOrderEquiv
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty) :
    Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) ≃
      {v : K // v ∈ g} :=
  (B.frozenProjectedEdgeOrderIso hg hne).trans
    (B.projectionEquiv hg).symm

noncomputable def frozenBundleFaceTupleEquiv
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty) :
    ({v : K // v ∈ g} → G) ≃
      (Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) →
        G) :=
  (Equiv.arrowCongr
      (B.projectionEquiv hg)
      (Equiv.refl G)).trans
    (Equiv.arrowCongr
      (B.frozenProjectedEdgeOrderIso hg hne).symm
      (Equiv.refl G))

omit [Fintype G] [DecidableEq G] in
@[simp]
theorem frozenBundleFaceTupleEquiv_apply
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty)
    (y : {v : K // v ∈ g} → G) :
    B.frozenBundleFaceTupleEquiv hg hne y =
      B.orderedConfigurationBundleFaceTuple hg hne y := by
  funext i
  unfold frozenBundleFaceTupleEquiv frozenProjectedEdgeOrderIso
    orderedConfigurationBundleFaceTuple
    orderedConfigurationEdgeTuple
  rfl

omit [Fintype G] [DecidableEq G] in
@[simp]
theorem frozenBundleFaceTupleEquiv_symm_apply
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g : Finset K} (hg : g ∈ B.edges)
    (hne : g.Nonempty)
    (x :
      Fin ((B.orderedConfigurationBundleFace hg hne).lowerRank.1 + 1) →
        G)
    (v : {v : K // v ∈ g}) :
    (B.frozenBundleFaceTupleEquiv hg hne).symm x v =
      x ((B.frozenOccurrenceOrderEquiv hg hne).symm v) := by
  rfl

noncomputable def frozenBundleMissingVertex
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K}
    (hmax : ∀ g ∈ B.edges, g.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (g : Finset K) : {v : K // v ∈ g₀} :=
  if hg : g ∈ B.edges.erase g₀ then
    ⟨Classical.choose
        (B.exists_selectedVertex_not_mem_of_mem_erase hg hmax),
      (Classical.choose_spec
        (B.exists_selectedVertex_not_mem_of_mem_erase hg hmax)).1⟩
  else
    ⟨Classical.choose hne, Classical.choose_spec hne⟩

theorem frozenBundleMissingVertex_not_mem
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ g : Finset K}
    (hmax : ∀ f ∈ B.edges, f.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (hg : g ∈ B.edges.erase g₀) :
    (B.frozenBundleMissingVertex hmax hne g).1 ∉ g := by
  classical
  simp only [frozenBundleMissingVertex, dite_eq_left hg]
  exact
    (Classical.choose_spec
      (B.exists_selectedVertex_not_mem_of_mem_erase hg hmax)).2

noncomputable def frozenBundleMissingCoordinate
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ g ∈ B.edges, g.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (g : Finset K) :
    Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1) :=
  (B.frozenOccurrenceOrderEquiv hg₀ hne).symm
    (B.frozenBundleMissingVertex hmax hne g)

theorem frozenOccurrenceOrder_missingCoordinate_not_mem
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ g : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ f ∈ B.edges, f.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (hg : g ∈ B.edges.erase g₀) :
    (B.frozenOccurrenceOrderEquiv hg₀ hne
      (B.frozenBundleMissingCoordinate hg₀ hmax hne g)).1 ∉ g := by
  unfold frozenBundleMissingCoordinate
  rw [(B.frozenOccurrenceOrderEquiv hg₀ hne).apply_symm_apply]
  exact B.frozenBundleMissingVertex_not_mem hmax hne hg

noncomputable def frozenBundleInsertedSelectedTuple
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hne : g₀.Nonempty)
    (i :
      Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1))
    (a : G)
    (y :
      Fin (B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 → G) :
    {v : K // v ∈ g₀} → G :=
  (B.frozenBundleFaceTupleEquiv hg₀ hne).symm
    (Fin.insertNth i a y)

noncomputable def frozenBundleInsertedAssignment
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hne : g₀.Nonempty)
    (i :
      Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1))
    (a : G)
    (y :
      Fin (B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 → G)
    (z : EdgeComplement g₀ → G) : K → G :=
  (splitEdgeEquiv g₀).symm
    (B.frozenBundleInsertedSelectedTuple hg₀ hne i a y, z)

omit [Fintype G] [DecidableEq G] in
theorem splitEdgeEquiv_symm_apply_of_mem
    {K : Type*} [DecidableEq K]
    (g₀ : Finset K)
    (y : {v : K // v ∈ g₀} → G)
    (z : EdgeComplement g₀ → G)
    {v : K} (hv : v ∈ g₀) :
    (splitEdgeEquiv g₀).symm (y, z) v = y ⟨v, hv⟩ := by
  have h :=
    congrFun (edgeTuple_splitEdgeEquiv_symm g₀ y z) ⟨v, hv⟩
  exact h

omit [Fintype G] [DecidableEq G] in
theorem splitEdgeEquiv_symm_apply_of_not_mem
    {K : Type*} [DecidableEq K]
    (g₀ : Finset K)
    (y : {v : K // v ∈ g₀} → G)
    (z : EdgeComplement g₀ → G)
    {v : K} (hv : v ∉ g₀) :
    (splitEdgeEquiv g₀).symm (y, z) v = z ⟨v, hv⟩ := by
  unfold splitEdgeEquiv
  convert
    Equiv.piCongrLeft_sumInr
      (fun _ : K => G) (edgeSumEquiv g₀)
      y z ⟨v, hv⟩ using 1 ;
    simp [edgeSumEquiv]

omit [Fintype G] [DecidableEq G] in

theorem edgeTuple_frozenBundleInsertedAssignment
    {K : Type*} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ g : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ f ∈ B.edges, f.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (hg : g ∈ B.edges.erase g₀)
    (a : G)
    (x :
      Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1) →
        G)
    (z : EdgeComplement g₀ → G) :
    edgeTuple g
        (B.frozenBundleInsertedAssignment hg₀ hne
          (B.frozenBundleMissingCoordinate hg₀ hmax hne g)
          a
          (Fin.removeNth
            (B.frozenBundleMissingCoordinate hg₀ hmax hne g) x)
          z) =
      edgeTuple g
        ((splitEdgeEquiv g₀).symm
          ((B.frozenBundleFaceTupleEquiv hg₀ hne).symm x, z)) := by
  classical
  funext w
  unfold edgeTuple
  let i :=
    B.frozenBundleMissingCoordinate hg₀ hmax hne g
  by_cases hw₀ : w.1 ∈ g₀
  · unfold frozenBundleInsertedAssignment
    rw [splitEdgeEquiv_symm_apply_of_mem g₀ _ _ hw₀]
    rw [splitEdgeEquiv_symm_apply_of_mem g₀ _ _ hw₀]
    unfold frozenBundleInsertedSelectedTuple
    rw [B.frozenBundleFaceTupleEquiv_symm_apply]
    rw [B.frozenBundleFaceTupleEquiv_symm_apply]
    let q :=
      (B.frozenOccurrenceOrderEquiv hg₀ hne).symm
        (⟨w.1, hw₀⟩ : {v : K // v ∈ g₀})
    have hqi : q ≠ i := by
      intro h
      have hsub :
          (⟨w.1, hw₀⟩ : {v : K // v ∈ g₀}) =
            B.frozenBundleMissingVertex hmax hne g := by
        apply (B.frozenOccurrenceOrderEquiv hg₀ hne).symm.injective
        simpa only [q, i, frozenBundleMissingCoordinate] using h
      apply B.frozenBundleMissingVertex_not_mem hmax hne hg
      have hwval :
          w.1 =
            (B.frozenBundleMissingVertex hmax hne g).1 :=
        congrArg Subtype.val hsub
      rw [← hwval]
      exact w.2
    change
      Fin.insertNth i a (Fin.removeNth i x) q = x q
    rw [Fin.insertNth_removeNth]
    simp [hqi]
  · unfold frozenBundleInsertedAssignment
    rw [splitEdgeEquiv_symm_apply_of_not_mem g₀ _ _ hw₀]
    rw [splitEdgeEquiv_symm_apply_of_not_mem g₀ _ _ hw₀]

noncomputable def frozenBundleRemainderCutTest
    {K : Type*} [Fintype K] [DecidableEq K]
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ g ∈ B.edges, g.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (a : G)
    (z : EdgeComplement g₀ → G) :
    CutTestFamily G
      ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1) :=
  fun i y =>
    ∏ g ∈ B.edges.erase g₀,
      if _hcoord :
          B.frozenBundleMissingCoordinate hg₀ hmax hne g = i
      then
        B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A) g
          (edgeTuple g
            (B.frozenBundleInsertedAssignment hg₀ hne i a y z))
      else 1

theorem frozenBundleRemainderCutTest_bounded
    {K : Type*} [Fintype K] [DecidableEq K]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ g ∈ B.edges, g.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (a : G)
    (z : EdgeComplement g₀ → G) :
    IsBoundedCutTest
      (B.frozenBundleRemainderCutTest A hg₀ hmax hne a z) := by
  constructor
  · intro i y
    unfold frozenBundleRemainderCutTest
    apply Finset.prod_nonneg
    intro g hg
    split_ifs
    · exact
        (B.pullbackBaseEdgeWeight_unitInterval
          (orderedConfigurationBaseWeight A)
          (orderedConfigurationBaseWeight_unitInterval A)
          (Finset.mem_of_mem_erase hg) _).1
    · positivity
  · intro i y
    unfold frozenBundleRemainderCutTest
    apply Finset.prod_le_one₀
    · intro g hg
      split_ifs
      · exact
          (B.pullbackBaseEdgeWeight_unitInterval
            (orderedConfigurationBaseWeight A)
            (orderedConfigurationBaseWeight_unitInterval A)
            (Finset.mem_of_mem_erase hg) _).1
      · positivity
    · intro g hg
      split_ifs
      · exact
          (B.pullbackBaseEdgeWeight_unitInterval
            (orderedConfigurationBaseWeight A)
            (orderedConfigurationBaseWeight_unitInterval A)
            (Finset.mem_of_mem_erase hg) _).2
      · exact le_rfl

theorem cutTestProduct_frozenBundleRemainderCutTest
    {K : Type*} [Fintype K] [DecidableEq K]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    {g₀ : Finset K} (hg₀ : g₀ ∈ B.edges)
    (hmax : ∀ g ∈ B.edges, g.card ≤ g₀.card)
    (hne : g₀.Nonempty)
    (a : G)
    (z : EdgeComplement g₀ → G)
    (x :
      Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1) →
        G) :
    cutTestProduct
        (B.frozenBundleRemainderCutTest A hg₀ hmax hne a z) x =
      B.edgeRemainderFiber g₀
        (B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A))
        ((B.frozenBundleFaceTupleEquiv hg₀ hne).symm x) z := by
  classical
  unfold cutTestProduct frozenBundleRemainderCutTest
  rw [Finset.prod_comm]
  unfold edgeRemainderFiber edgeRemainder bundleProduct
  apply Finset.prod_congr rfl
  intro g hg
  let i :=
    B.frozenBundleMissingCoordinate hg₀ hmax hne g
  calc
    (∏ q :
        Fin ((B.orderedConfigurationBundleFace hg₀ hne).lowerRank.1 + 1),
        if hcoord :
            B.frozenBundleMissingCoordinate hg₀ hmax hne g = q
        then
          B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A) g
            (edgeTuple g
              (B.frozenBundleInsertedAssignment hg₀ hne q a
                (Fin.removeNth q x) z))
        else 1) =
        (if hcoord :
            B.frozenBundleMissingCoordinate hg₀ hmax hne g = i
        then
          B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A) g
            (edgeTuple g
            (B.frozenBundleInsertedAssignment hg₀ hne i a
                (Fin.removeNth i x) z))
        else 1) := by
      apply Fintype.prod_eq_single i
      intro q hqi
      have hnecoord :
          B.frozenBundleMissingCoordinate hg₀ hmax hne g ≠ q := by
        intro h
        exact hqi h.symm
      simp [hnecoord]
    _ =
        B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A) g
          (edgeTuple g
            (B.frozenBundleInsertedAssignment hg₀ hne i a
              (Fin.removeNth i x) z)) := by
      simp [i]
    _ =
        B.pullbackBaseEdgeWeight
          (orderedConfigurationBaseWeight A) g
          (edgeTuple g
            ((splitEdgeEquiv g₀).symm
              ((B.frozenBundleFaceTupleEquiv hg₀ hne).symm x, z))) := by
      rw [B.edgeTuple_frozenBundleInsertedAssignment
        hg₀ hmax hne hg a x z]

theorem hasOrderedConfigurationBundleFrozenCutRepresentation
    [Nonempty G]
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse) :
    HasOrderedConfigurationBundleFrozenCutRepresentation P A := by
  intro K _instK _decK B _hclosed g₀ hg₀ hmax hne z
  let a : G := Classical.choice inferInstance
  let u :=
    B.frozenBundleRemainderCutTest A hg₀ hmax hne a z
  refine ⟨u, ?_, ?_⟩
  · exact
      B.frozenBundleRemainderCutTest_bounded
        P A hg₀ hmax hne a z
  · unfold frozenEdgeCorrelation
    unfold FaceRegularityState.faceCutCorrelation
    apply mean_equiv
      (B.frozenBundleFaceTupleEquiv hg₀ hne)
    intro y
    rw [B.cutTestProduct_frozenBundleRemainderCutTest
      P A hg₀ hmax hne a z]
    simp only [Equiv.symm_apply_apply]
    rw [B.frozenBundleFaceTupleEquiv_apply]
    rfl

end HypergraphBundle

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem orderedConfigurationBaseDensity_ge_of_sourceFullMixedGood
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    {a t : ℝ} (ha_one : a ≤ 1)
    (hgood :
      A.IsSourceFullMixedGood P (fun _ => a) (fun _ => t ^ 2)) :
    ∀ e ∈ orderedConfigurationBaseEdges k r,
      a ≤ orderedConfigurationBaseDensity P A e := by
  intro e he
  by_cases he0 : e = ∅
  · subst e
    simpa using ha_one
  · have hene : e.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr he0
    have her : e.card ≤ r :=
      (mem_orderedConfigurationBaseEdges_iff e).1 he
    have hdensity :=
      (hgood (positiveOrderedFaceOfEdge e hene her)).1
    simpa [sourceFullMixedCoarseDensity,
      orderedConfigurationBaseDensity, hene, her] using hdensity

theorem hasTaoBundleCountingStep_orderedConfiguration_of_sourceFull
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    {a t : ℝ}
    (hgood :
      A.IsSourceFullMixedGood P (fun _ => a) (fun _ => t ^ 2))
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => t ^ 2)) :
    HasTaoBundleCountingStep
      (H := orderedConfigurationBaseEdges k r)
      (orderedConfigurationBaseWeight A)
      (orderedConfigurationBaseDensity P A)
      (fun _ => t ^ 2) (t ^ 2) := by
  apply HypergraphBundle.hasTaoBundleCountingStep_orderedConfiguration
      P A (fun _ => t ^ 2) (t ^ 2)
  · intro d
    exact sq_nonneg t
  · exact sq_nonneg t
  · exact
      HypergraphBundle.hasOrderedConfigurationBundleLocalizedDefect_of_sourceFullMixedGood
        P A (fun _ => a) (fun _ => t ^ 2) hgood
  · exact
      HypergraphBundle.hasOrderedConfigurationBundleFrozenUniformity_of_fullyMixed
        P A (t ^ 2) hregular
        (HypergraphBundle.hasOrderedConfigurationBundleFrozenCutRepresentation
          P A)

theorem abs_bundleCount_orderedConfiguration_sub_main_le_sourceFullEnvelope
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    {a t : ℝ} (ha : 0 < a) (ha_one : a ≤ 1)
    (hgood :
      A.IsSourceFullMixedGood P (fun _ => a) (fun _ => t ^ 2))
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => t ^ 2))
    {K : Type} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (hclosed : B.IsClosedUnderInclusion) :
    |B.bundleCount
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) -
        B.bundleMainProduct
          (orderedConfigurationBaseDensity P A)| ≤
      bundleCommonEnvelopeError a t B.order B.edges.card *
        B.bundleMainProduct
          (orderedConfigurationBaseDensity P A) := by
  have hstep :
      HasTaoBundleCountingStep
        (H := orderedConfigurationBaseEdges k r)
        (orderedConfigurationBaseWeight A)
        (orderedConfigurationBaseDensity P A)
        (fun _ => t ^ 2) (t ^ 2) :=
    hasTaoBundleCountingStep_orderedConfiguration_of_sourceFull
      P A hgood hregular
  have henvelope :
      IsBundleCountingEnvelope
        (fun _ => a) (fun _ => t ^ 2) (fun _ => a) (t ^ 2)
        (bundleCommonEnvelopeError a t) :=
    bundleCommonEnvelopeError_isEnvelope ha ha_one
  exact
    @abs_bundleCount_pullback_sub_bundleMainProduct_le_envelope
      (Fin k) G inferInstance inferInstance
      (orderedConfigurationBaseEdges k r) inferInstance
      (orderedConfigurationBaseWeight A)
      (orderedConfigurationBaseDensity P A)
      (fun _ => a) (fun _ => t ^ 2) (fun _ => a) (t ^ 2)
      (bundleCommonEnvelopeError a t)
      (orderedConfigurationBaseWeight_unitInterval A)
      (orderedConfigurationBaseWeight_idempotent A)
      (orderedConfigurationBaseWeight_empty A)
      (orderedConfigurationBaseDensity_empty P A)
      (orderedConfigurationBaseDensity_ge_of_sourceFullMixedGood
        P A ha_one hgood)
      hstep henvelope K inferInstance inferInstance B hclosed

theorem one_sub_sourceFullEnvelope_mul_densityProduct_le_fullConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    {a t : ℝ} (ha : 0 < a) (ha_one : a ≤ 1)
    (hgood :
      A.IsSourceFullMixedGood P (fun _ => a) (fun _ => t ^ 2))
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => t ^ 2)) :
    (1 - bundleCommonEnvelopeError a t
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card) *
        (∏ e : PositiveOrderedFace k r,
          mixedConfigurationCoarseDensity P A e) ≤
      fullConfigurationCount A := by
  have hcount :=
    abs_bundleCount_orderedConfiguration_sub_main_le_sourceFullEnvelope
      P A ha ha_one hgood hregular
      (orderedConfigurationInitialBundle k r)
      (orderedConfigurationInitialBundle_closed k r)
  rw [orderedConfigurationInitialBundle_bundleCount A,
    orderedConfigurationInitialBundle_bundleMainProduct P A] at hcount
  have hlower :
      - (bundleCommonEnvelopeError a t
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card *
            (∏ e : PositiveOrderedFace k r,
              mixedConfigurationCoarseDensity P A e)) ≤
        fullConfigurationCount A -
          (∏ e : PositiveOrderedFace k r,
            mixedConfigurationCoarseDensity P A e) :=
    neg_le_of_abs_le hcount
  linarith

theorem fullConfigurationCount_pos_of_sourceFullEnvelope_lt_half
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    {a t : ℝ} (ha : 0 < a) (ha_one : a ≤ 1)
    (hgood :
      A.IsSourceFullMixedGood P (fun _ => a) (fun _ => t ^ 2))
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => t ^ 2))
    (herror :
      bundleCommonEnvelopeError a t
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card < 1 / 2) :
    0 < fullConfigurationCount A := by
  have hlower :=
    one_sub_sourceFullEnvelope_mul_densityProduct_le_fullConfigurationCount
      P A ha ha_one hgood hregular
  have hdensity :
      0 < ∏ e : PositiveOrderedFace k r,
        mixedConfigurationCoarseDensity P A e := by
    apply Finset.prod_pos
    intro e _he
    exact ha.trans_le (by
      simpa [sourceFullMixedCoarseDensity] using (hgood e).1)
  have hone :
      0 < 1 - bundleCommonEnvelopeError a t
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card := by
    linarith
  exact (mul_pos hone hdensity).trans_le hlower

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem orderedConfigurationInitialBundle_order_le
    (k r : ℕ) :
    (orderedConfigurationInitialBundle k r).order ≤ r := by
  unfold HypergraphBundle.order
  rw [orderedConfigurationInitialBundle_edges]
  apply Finset.sup_le
  intro e he
  exact (mem_orderedConfigurationBaseEdges_iff e).1 he

theorem SourceFullCoarseTargetSchedule.Certificate.isFullyMixedPreliminaryOrderedRegular_common
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (R : SourceFullCoarseTargetSchedule.Certificate
      k r initial initialBound F scaleFloor) :
    IsFullyMixedPreliminaryOrderedRegular
      R.regularity.toCoarseFine
      (fun _ => sourceFullCommonTolerance F R.scale) := by
  intro j e a b
  exact
    (R.regularity.mixedRegular j e a b).trans
      (R.selected_tolerance_le_common j)

theorem orderedConfigurationBaseDensity_ge_of_sourceFullMixedGood_rankwise
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hαzero : α 0 ≤ 1)
    (hgood : A.IsSourceFullMixedGood P α β) :
    ∀ e ∈ orderedConfigurationBaseEdges k r,
      α e.card ≤ orderedConfigurationBaseDensity P A e := by
  intro e he
  by_cases he0 : e = ∅
  · subst e
    simpa using hαzero
  · have hene : e.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr he0
    have her : e.card ≤ r :=
      (mem_orderedConfigurationBaseEdges_iff e).1 he
    have hdensity :=
      (hgood (positiveOrderedFaceOfEdge e hene her)).1
    have hrank :
        (positiveOrderedFaceOfEdge e hene her).rank = e.card := by
      rw [← positiveOrderedFaceEdge_card,
        positiveOrderedFaceEdge_ofEdge]
    rw [hrank] at hdensity
    simpa [sourceFullMixedCoarseDensity,
      orderedConfigurationBaseDensity, hene, her] using hdensity

theorem hasTaoBundleCountingStep_orderedConfiguration_of_sourceFull_rankwise
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ) (τ : ℝ)
    (hβ : ∀ d, 0 ≤ β d)
    (hτ : 0 ≤ τ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ)) :
    HasTaoBundleCountingStep
      (H := orderedConfigurationBaseEdges k r)
      (orderedConfigurationBaseWeight A)
      (orderedConfigurationBaseDensity P A)
      β τ := by
  apply HypergraphBundle.hasTaoBundleCountingStep_orderedConfiguration
      P A β τ hβ hτ
  · exact
      HypergraphBundle.hasOrderedConfigurationBundleLocalizedDefect_of_sourceFullMixedGood
        P A α β hgood
  · exact
      HypergraphBundle.hasOrderedConfigurationBundleFrozenUniformity_of_fullyMixed
        P A τ hregular
        (HypergraphBundle.hasOrderedConfigurationBundleFrozenCutRepresentation
          P A)

theorem abs_bundleCount_orderedConfiguration_sub_main_le_rankwiseEnvelope
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β μ : ℕ → ℝ) (τ : ℝ)
    (E : ℕ → ℕ → ℝ)
    (hαzero : α 0 ≤ 1)
    (hβ : ∀ d, 0 ≤ β d)
    (hτ : 0 ≤ τ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ))
    (henvelope : IsBundleCountingEnvelope α β μ τ E)
    {K : Type} [Fintype K] [DecidableEq K]
    (B : HypergraphBundle (Fin k) K
      (orderedConfigurationBaseEdges k r))
    (hclosed : B.IsClosedUnderInclusion) :
    |B.bundleCount
          (B.pullbackBaseEdgeWeight
            (orderedConfigurationBaseWeight A)) -
        B.bundleMainProduct
          (orderedConfigurationBaseDensity P A)| ≤
      E B.order B.edges.card *
        B.bundleMainProduct
          (orderedConfigurationBaseDensity P A) := by
  exact
    @abs_bundleCount_pullback_sub_bundleMainProduct_le_envelope
      (Fin k) G inferInstance inferInstance
      (orderedConfigurationBaseEdges k r) inferInstance
      (orderedConfigurationBaseWeight A)
      (orderedConfigurationBaseDensity P A)
      α β μ τ E
      (orderedConfigurationBaseWeight_unitInterval A)
      (orderedConfigurationBaseWeight_idempotent A)
      (orderedConfigurationBaseWeight_empty A)
      (orderedConfigurationBaseDensity_empty P A)
      (orderedConfigurationBaseDensity_ge_of_sourceFullMixedGood_rankwise
        P A α β hαzero hgood)
      (hasTaoBundleCountingStep_orderedConfiguration_of_sourceFull_rankwise
        P A α β τ hβ hτ hgood hregular)
      henvelope K inferInstance inferInstance B hclosed

theorem one_sub_rankwiseEnvelope_mul_densityProduct_le_fullConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β μ : ℕ → ℝ) (τ : ℝ)
    (E : ℕ → ℕ → ℝ)
    (hαzero : α 0 ≤ 1)
    (hβ : ∀ d, 0 ≤ β d)
    (hτ : 0 ≤ τ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ))
    (henvelope : IsBundleCountingEnvelope α β μ τ E) :
    (1 - E
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card) *
        (∏ e : PositiveOrderedFace k r,
          mixedConfigurationCoarseDensity P A e) ≤
      fullConfigurationCount A := by
  have hcount :=
    abs_bundleCount_orderedConfiguration_sub_main_le_rankwiseEnvelope
      P A α β μ τ E hαzero hβ hτ hgood hregular henvelope
      (orderedConfigurationInitialBundle k r)
      (orderedConfigurationInitialBundle_closed k r)
  rw [orderedConfigurationInitialBundle_bundleCount A,
    orderedConfigurationInitialBundle_bundleMainProduct P A] at hcount
  have hlower :
      - (E
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card *
            (∏ e : PositiveOrderedFace k r,
              mixedConfigurationCoarseDensity P A e)) ≤
        fullConfigurationCount A -
          (∏ e : PositiveOrderedFace k r,
            mixedConfigurationCoarseDensity P A e) :=
    neg_le_of_abs_le hcount
  linarith

theorem half_rankwiseDensityProduct_le_fullConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β μ : ℕ → ℝ) (τ : ℝ)
    (E : ℕ → ℕ → ℝ)
    (hα : ∀ d, 0 < α d)
    (hαone : ∀ d, α d ≤ 1)
    (hβ : ∀ d, 0 ≤ β d)
    (hτ : 0 ≤ τ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ))
    (henvelope : IsBundleCountingEnvelope α β μ τ E)
    (herror :
      E
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card <
        1 / 2) :
    (1 / 2 : ℝ) *
        (∏ e : PositiveOrderedFace k r, α e.rank) ≤
      fullConfigurationCount A := by
  have hlower :=
    one_sub_rankwiseEnvelope_mul_densityProduct_le_fullConfigurationCount
      P A α β μ τ E (hαone 0) hβ hτ hgood hregular henvelope
  have hfloorProduct_nonneg :
      0 ≤ ∏ e : PositiveOrderedFace k r, α e.rank := by
    exact Finset.prod_nonneg fun e _ => (hα e.rank).le
  have hdensityProduct :
      (∏ e : PositiveOrderedFace k r, α e.rank) ≤
        ∏ e : PositiveOrderedFace k r,
          mixedConfigurationCoarseDensity P A e := by
    apply Finset.prod_le_prod₀
    · intro e _he
      exact (hα e.rank).le
    · intro e _he
      simpa [sourceFullMixedCoarseDensity] using (hgood e).1
  have hone :
      (1 / 2 : ℝ) ≤
        1 - E
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card := by
    linarith
  have hone_nonneg :
      0 ≤
        1 - E
          (orderedConfigurationInitialBundle k r).order
          (orderedConfigurationInitialBundle k r).edges.card := by
    linarith
  calc
    (1 / 2 : ℝ) *
          (∏ e : PositiveOrderedFace k r, α e.rank) ≤
        (1 - E
            (orderedConfigurationInitialBundle k r).order
            (orderedConfigurationInitialBundle k r).edges.card) *
          (∏ e : PositiveOrderedFace k r, α e.rank) :=
      mul_le_mul_of_nonneg_right hone hfloorProduct_nonneg
    _ ≤
        (1 - E
            (orderedConfigurationInitialBundle k r).order
            (orderedConfigurationInitialBundle k r).edges.card) *
          (∏ e : PositiveOrderedFace k r,
            mixedConfigurationCoarseDensity P A e) := by
      exact mul_le_mul_of_nonneg_left hdensityProduct hone_nonneg
    _ ≤ fullConfigurationCount A :=
      hlower

theorem half_rankwiseDensityProduct_le_fullConfigurationCount_of_rankBound
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β μ : ℕ → ℝ) (τ : ℝ)
    (E : ℕ → ℕ → ℝ)
    (hα : ∀ d, 0 < α d)
    (hαone : ∀ d, α d ≤ 1)
    (hβ : ∀ d, 0 ≤ β d)
    (hτ : 0 ≤ τ)
    (hgood : A.IsSourceFullMixedGood P α β)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ))
    (henvelope : IsBundleCountingEnvelope α β μ τ E)
    (herror :
      E r (orderedConfigurationInitialBundle k r).edges.card <
        1 / 2) :
    (1 / 2 : ℝ) *
        (∏ e : PositiveOrderedFace k r, α e.rank) ≤
      fullConfigurationCount A := by
  apply
    half_rankwiseDensityProduct_le_fullConfigurationCount
      P A α β μ τ E hα hαone hβ hτ hgood hregular henvelope
  exact
    (henvelope.error_mono_order
      (orderedConfigurationInitialBundle_order_le k r)).trans_lt
      herror

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def sourceBundleRemovalHorizon (k r : ℕ) : ℕ :=
  bundleReverseDoublingHorizon r
    (orderedConfigurationInitialBundle k r).edges.card 0

noncomputable def sourceBundleRemovalDensityBudget
    (ε : ℝ) (r : ℕ) : ℝ :=
  min ε 1 /
    (4 * (Fintype.card (OrderedPositiveSubface r) + 1 : ℕ) : ℕ)

noncomputable def sourceBundleRemovalStep (k r : ℕ) : ℝ :=
  1 /
    (4 * (r * sourceBundleRemovalHorizon k r + 1 : ℕ) : ℕ)

noncomputable def sourceBundleRemovalKappa (k r : ℕ) : ℝ :=
  sourceBundleRemovalStep k r / 8

theorem sourceBundleRemovalDensityBudget_pos
    {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    0 < sourceBundleRemovalDensityBudget ε r := by
  unfold sourceBundleRemovalDensityBudget
  positivity

theorem sourceBundleRemovalDensityBudget_le_one
    {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    sourceBundleRemovalDensityBudget ε r ≤ 1 := by
  unfold sourceBundleRemovalDensityBudget
  have hmin : min ε 1 ≤ 1 := min_le_right _ _
  have hden : (1 : ℝ) ≤
      (4 * (Fintype.card (OrderedPositiveSubface r) + 1 : ℕ) : ℕ) := by
    push_cast
    have hcard :
        (0 : ℝ) ≤ Fintype.card (OrderedPositiveSubface r) := by
      positivity
    nlinarith
  exact (div_le_self (le_of_lt (lt_min hε zero_lt_one)) hden).trans hmin

theorem card_mul_two_sourceBundleRemovalDensityBudget_le
    {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    (Fintype.card (OrderedPositiveSubface r) : ℝ) *
        (sourceBundleRemovalDensityBudget ε r +
          sourceBundleRemovalDensityBudget ε r) ≤ ε := by
  let s := Fintype.card (OrderedPositiveSubface r)
  let x : ℝ := min ε 1
  have hx : 0 < x := lt_min hε zero_lt_one
  have hden : (0 : ℝ) < (4 * (s + 1 : ℕ) : ℕ) := by
    positivity
  have hs : (0 : ℝ) ≤ s := by positivity
  calc
    (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          (sourceBundleRemovalDensityBudget ε r +
            sourceBundleRemovalDensityBudget ε r) =
        ((2 * (s : ℝ)) * x) / (4 * (s + 1 : ℕ) : ℕ) := by
      simp only [sourceBundleRemovalDensityBudget, s, x]
      ring
    _ ≤ x := by
      apply (div_le_iff₀ hden).2
      push_cast
      nlinarith
    _ ≤ ε := min_le_left _ _

theorem sourceBundleRemovalStep_pos (k r : ℕ) :
    0 < sourceBundleRemovalStep k r := by
  unfold sourceBundleRemovalStep
  positivity

theorem sourceBundleRemovalStep_le_one (k r : ℕ) :
    sourceBundleRemovalStep k r ≤ 1 := by
  unfold sourceBundleRemovalStep
  apply (div_le_one (by positivity)).2
  push_cast
  have hr : (0 : ℝ) ≤ r := by positivity
  have hH : (0 : ℝ) ≤ sourceBundleRemovalHorizon k r := by
    positivity
  nlinarith [mul_nonneg hr hH]

theorem sourceBundleRemovalKappa_pos (k r : ℕ) :
    0 < sourceBundleRemovalKappa k r := by
  unfold sourceBundleRemovalKappa
  exact div_pos (sourceBundleRemovalStep_pos k r) (by norm_num)

theorem sourceBundleRemovalKappa_le_one (k r : ℕ) :
    sourceBundleRemovalKappa k r ≤ 1 := by
  unfold sourceBundleRemovalKappa
  have hstep := sourceBundleRemovalStep_le_one k r
  nlinarith [sourceBundleRemovalStep_pos k r]

theorem four_mul_sourceBundleRemovalKappa_le_step (k r : ℕ) :
    4 * sourceBundleRemovalKappa k r ≤
      sourceBundleRemovalStep k r := by
  unfold sourceBundleRemovalKappa
  nlinarith [sourceBundleRemovalStep_pos k r]

theorem sourceBundleRemovalKappa_sq_le_half_step (k r : ℕ) :
    sourceBundleRemovalKappa k r ^ 2 ≤
      sourceBundleRemovalStep k r / 2 := by
  unfold sourceBundleRemovalKappa
  have hpos := sourceBundleRemovalStep_pos k r
  have hone := sourceBundleRemovalStep_le_one k r
  nlinarith [sq_nonneg (sourceBundleRemovalStep k r)]

theorem sourceBundleRemovalStep_total_le_quarter (k r : ℕ) :
    (r : ℝ) * (sourceBundleRemovalHorizon k r : ℝ) *
        sourceBundleRemovalStep k r ≤ 1 / 4 := by
  let p := r * sourceBundleRemovalHorizon k r
  have hden : (0 : ℝ) < (4 * (p + 1 : ℕ) : ℕ) := by
    positivity
  rw [show
    (r : ℝ) * (sourceBundleRemovalHorizon k r : ℝ) *
          sourceBundleRemovalStep k r =
        (p : ℝ) / (4 * (p + 1 : ℕ) : ℕ) by
      simp only [sourceBundleRemovalStep, p]
      push_cast
      ring]
  apply (div_le_iff₀ hden).2
  push_cast
  have hp : (0 : ℝ) ≤ p := by positivity
  nlinarith

theorem sourceBundleRemovalStep_total_le_one (k r : ℕ) :
    (r : ℝ) * (sourceBundleRemovalHorizon k r : ℝ) *
        sourceBundleRemovalStep k r ≤ 1 :=
  (sourceBundleRemovalStep_total_le_quarter k r).trans (by norm_num)

theorem sourceBundleRemovalStep_total_lt_half (k r : ℕ) :
    (r : ℝ) * (sourceBundleRemovalHorizon k r : ℝ) *
        sourceBundleRemovalStep k r < 1 / 2 :=
  (sourceBundleRemovalStep_total_le_quarter k r).trans_lt (by norm_num)

noncomputable def sourceBundleRemovalCountThreshold
    (k r ceiling : ℕ) (δ : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    sourceBundleDensity δ ceiling ^
      Fintype.card (PositiveOrderedFace k r)

theorem sourceBundleRemovalCountThreshold_pos
    {δ : ℝ} (hδ : 0 < δ) (k r ceiling : ℕ) :
    0 < sourceBundleRemovalCountThreshold k r ceiling δ := by
  unfold sourceBundleRemovalCountThreshold
  exact mul_pos (by norm_num)
    (pow_pos (sourceBundleDensity_pos hδ ceiling) _)

theorem hasUniformOrderedPatternRemoval_sourceFull
    (k n : ℕ) (hrank : n + 1 ≤ k) :
    HasUniformOrderedPatternRemoval k (n + 1) := by
  intro ε hε
  let r : ℕ := n + 1
  let edgeBound : ℕ :=
    (orderedConfigurationInitialBundle k r).edges.card
  let N : ℕ := sourceBundleRemovalHorizon k r
  let δ : ℝ := sourceBundleRemovalDensityBudget ε r
  let step : ℝ := sourceBundleRemovalStep k r
  let κ : ℝ := sourceBundleRemovalKappa k r
  have hδ : 0 < δ := by
    exact sourceBundleRemovalDensityBudget_pos hε r
  have hδ_one : δ ≤ 1 := by
    exact sourceBundleRemovalDensityBudget_le_one hε r
  have hstep : 0 < step := by
    exact sourceBundleRemovalStep_pos k r
  have hκ : 0 < κ := by
    exact sourceBundleRemovalKappa_pos k r
  have hκ_one : κ ≤ 1 := by
    exact sourceBundleRemovalKappa_le_one k r
  have hκ_step : 4 * κ ≤ step := by
    exact four_mul_sourceBundleRemovalKappa_le_step k r
  have hκ_sq : κ ^ 2 ≤ step / 2 := by
    exact sourceBundleRemovalKappa_sq_le_half_step k r
  obtain ⟨Q, hQ⟩ :=
    exists_sourceBundleRemovalGrowthCoefficient
      hδ hδ_one hκ hκ_one N
  let F : NatGrowthFunction := sourceBundleRemovalGrowth Q N
  let initialBound : Fin (r + 1) → ℕ := fun _ => 2
  let S : SourceFullCoarseTargetSchedule.Bounded
      k r initialBound F 0 :=
    Classical.choice
      (SourceFullCoarseTargetSchedule.bounded_nonempty
        k r initialBound F 0)
  let c : ℝ :=
    sourceBundleRemovalCountThreshold k r S.ceiling δ
  have hc : 0 < c := by
    exact sourceBundleRemovalCountThreshold_pos hδ k r S.ceiling
  refine ⟨c, hc, ?_⟩
  intro G _instFintype _instDecidableEq _instNonempty H hcount
  let initial : OrderedPartitionComplex G k r :=
    orderedPatternInitialComplex H
  obtain ⟨Cbounded⟩ :=
    S.certificate_nonempty initial (by
      intro q e
      exact complexity_orderedPatternInitialComplex_le_two H q e)
  let C := Cbounded.toSourceFull
  let P : OrderedCoarseFineComplex G k r :=
    C.regularity.toCoarseFine
  let α : ℕ → ℝ := sourceBundleRankwiseDensity δ C.scale
  let β : ℕ → ℝ := sourceBundleRankwiseDefect δ κ N C.scale
  let μ : ℕ → ℝ := bundleRankwiseDensityFloor α
  let τ : ℝ := sourceFullCommonTolerance F C.scale
  let E : ℕ → ℕ → ℝ :=
    bundleRankwiseEnvelopeError α β μ τ
  let D : OrderedPattern.DeletionFamily (G := G) k r :=
    P.sourceFullBadBaseDeletionFamily α β
  have hα : ∀ d, 0 < α d := by
    intro d
    exact sourceBundleRankwiseDensity_pos hδ C.scale d
  have hα_one : ∀ d, α d ≤ 1 := by
    intro d
    exact sourceBundleRankwiseDensity_le_one hδ.le hδ_one C.scale d
  have hβ : ∀ d, 0 ≤ β d := by
    intro d
    exact sourceBundleRankwiseDefect_nonneg δ κ N C.scale d
  have hβ_pos : ∀ d, 0 < β d := by
    intro d
    unfold β sourceBundleRankwiseDefect
    exact sq_pos_of_pos
      (sourceBundleDefectScale_pos hδ hκ N _)
  have hτ : 0 ≤ τ := by
    exact (sourceFullCommonTolerance_pos F C.scale).le
  have hscale : Antitone C.scale := C.scale_antitone
  have henvelopeRaw :=
    sourceBundleRankwiseEnvelope_and_error_lt_half
      (r := r) (edgeBound := edgeBound) (Q := Q)
      hδ hδ_one hκ hstep.le hκ_step hκ_sq
      (by
        simpa [step, N, edgeBound, sourceBundleRemovalHorizon] using
          sourceBundleRemovalStep_total_le_one k r)
      (by
        simpa [step, N, edgeBound, sourceBundleRemovalHorizon] using
          sourceBundleRemovalStep_total_lt_half k r)
      (by simpa [N, edgeBound, sourceBundleRemovalHorizon] using hQ)
      C.scale hscale
  have henvelope : IsBundleCountingEnvelope α β μ τ E := by
    simpa [α, β, μ, τ, E, F, N, edgeBound,
      sourceBundleRemovalHorizon] using henvelopeRaw.1
  have herror : E r edgeBound < 1 / 2 := by
    simpa [α, β, μ, τ, E, F, N, edgeBound,
      sourceBundleRemovalHorizon] using henvelopeRaw.2
  have hregular :
      IsFullyMixedPreliminaryOrderedRegular P (fun _ => τ) := by
    simpa [P, τ] using
      C.isFullyMixedPreliminaryOrderedRegular_common
  have hthreshold :
      c ≤ (1 / 2 : ℝ) *
        (∏ e : PositiveOrderedFace k r, α e.rank) := by
    have hfloor : 0 ≤ sourceBundleDensity δ S.ceiling :=
      (sourceBundleDensity_pos hδ S.ceiling).le
    have hpoint : ∀ e : PositiveOrderedFace k r,
        sourceBundleDensity δ S.ceiling ≤ α e.rank := by
      intro e
      unfold α sourceBundleRankwiseDensity
      apply sourceBundleDensity_antitone hδ.le
      exact
        (hscale (Fin.zero_le _)).trans
          Cbounded.scale_zero_le_ceiling
    have hprod :
        sourceBundleDensity δ S.ceiling ^
            Fintype.card (PositiveOrderedFace k r) ≤
          ∏ e : PositiveOrderedFace k r, α e.rank := by
      calc
        sourceBundleDensity δ S.ceiling ^
              Fintype.card (PositiveOrderedFace k r) =
            ∏ _e : PositiveOrderedFace k r,
              sourceBundleDensity δ S.ceiling := by simp
        _ ≤ ∏ e : PositiveOrderedFace k r, α e.rank := by
          apply Finset.prod_le_prod₀
          · intro e _he
            exact hfloor
          · intro e _he
            exact hpoint e
    simpa [c, sourceBundleRemovalCountThreshold] using
      (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hgoodCount :
      ∀ A : ClosedOrderedAtomConfiguration G k r P.coarse,
        A.IsSourceFullMixedGood P α β →
          c ≤ fullConfigurationCount A := by
    intro A hgood
    exact hthreshold.trans
      (half_rankwiseDensityProduct_le_fullConfigurationCount_of_rankBound
        P A α β μ τ E hα hα_one hβ hτ hgood hregular
        henvelope (by simpa [edgeBound] using herror))
  have hinitial :
      P.coarse.Refines (orderedPatternInitialComplex H) := by
    simpa [P, initial,
      CoarseTargetOrderedComplexRegularityCertificate.toCoarseFine] using
        C.regularity.coarse_refines_initial
  have hcover : H.IsCover D := by
    exact
      sourceFullBadBaseDeletionFamily_isCover_of_sourceFullMixedGood_count
        (by simpa [r] using hrank) H P hinitial α β c hcount hgoodCount
  refine ⟨D, hcover, ?_⟩
  intro e
  have hbase :=
    P.faceDeletionDensity_sourceFullBadBaseDeletionFamily_le
      α β (fun j => (hα (j + 1)).le) (fun j => hβ_pos (j + 1)) e
  calc
    OrderedPattern.faceDeletionDensity D e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ (q.2.trans e)) : ℝ) *
                α (q.1.1 + 1) +
            P.coarseUpperFaceAtomEnergyGap q.1 (q.2.trans e) /
                β (q.1.1 + 1)) := by
      simpa [D] using hbase
    _ ≤ ∑ _q : OrderedPositiveSubface r, (δ + δ) := by
      apply Finset.sum_le_sum
      intro q _hq
      have hd : q.1.1 + 1 ≤ r := by omega
      have hselected :
          sourceBundleSelectedScale C.scale (q.1.1 + 1) =
            C.scale q.1.succ := by
        calc
          sourceBundleSelectedScale C.scale (q.1.1 + 1) =
              C.scale
                ⟨q.1.1 + 1, Nat.lt_succ_iff.mpr hd⟩ :=
            sourceBundleSelectedScale_of_le C.scale hd
          _ = C.scale q.1.succ := by
            apply congrArg C.scale
            exact Fin.ext rfl
      have hcomplexity :
          FacePartition.complexity
              (P.coarse.partition q.1.succ (q.2.trans e)) ≤
            C.scale q.1.succ := by
        simpa [P,
          CoarseTargetOrderedComplexRegularityCertificate.toCoarseFine] using
          C.coarse_complexity q.1.succ (q.2.trans e)
      have hlow :
          (FacePartition.complexity
              (P.coarse.partition q.1.succ (q.2.trans e)) : ℝ) *
                α (q.1.1 + 1) ≤ δ := by
        calc
          (FacePartition.complexity
                (P.coarse.partition q.1.succ (q.2.trans e)) : ℝ) *
                  α (q.1.1 + 1) ≤
              (C.scale q.1.succ : ℝ) * α (q.1.1 + 1) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr hcomplexity) (hα _).le
          _ = (C.scale q.1.succ : ℝ) *
                sourceBundleDensity δ (C.scale q.1.succ) := by
            simp [α, sourceBundleRankwiseDensity, hselected]
          _ ≤ δ := mul_sourceBundleDensity_le hδ.le _
      have hfaceLayer :
          P.coarseUpperFaceAtomEnergyGap q.1 (q.2.trans e) ≤
            P.coarseUpperLayerAtomEnergyGap q.1 := by
        rw [P.coarseUpperLayerAtomEnergyGap_eq_sum_face q.1]
        exact Finset.single_le_sum
          (fun f _ => P.coarseUpperFaceAtomEnergyGap_nonneg q.1 f)
          (Finset.mem_univ (q.2.trans e))
      have hlayer :
          P.coarseUpperLayerAtomEnergyGap q.1 ≤
            sourceFullRankGap F C.scale q.1 := by
        simpa [P] using C.rank_gap_le q.1
      have hdefect :
          P.coarseUpperFaceAtomEnergyGap q.1 (q.2.trans e) /
                β (q.1.1 + 1) ≤ δ := by
        calc
          P.coarseUpperFaceAtomEnergyGap q.1 (q.2.trans e) /
                β (q.1.1 + 1) ≤
              sourceFullRankGap F C.scale q.1 /
                β (q.1.1 + 1) :=
            div_le_div_of_nonneg_right
              (hfaceLayer.trans hlayer) (hβ _)
          _ =
              (1 /
                  (sourceBundleRemovalGrowth Q N
                    (C.scale q.1.succ) : ℝ) ^ 2) /
                sourceBundleDefectScale δ κ N
                    (C.scale q.1.succ) ^ 2 := by
            simp [F, sourceFullRankGap, β,
              sourceBundleRankwiseDefect, hselected]
          _ ≤ δ :=
            sourceFullRankGap_div_sourceBundleDefectScale_sq_le
              hδ hκ hQ (C.scale q.1.succ)
      exact add_le_add hlow hdefect
    _ = (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          (δ + δ) := by
      simp [mul_add]
    _ ≤ ε := by
      simpa [δ, r] using
        card_mul_two_sourceBundleRemovalDensityBudget_le hε (n + 1)

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

theorem szemeredi (k : ℕ) (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ HasUniformDenseAPCount k δ c := by
  refine
    exists_uniformDenseAPCount_of_orderedRemoval_of_two_le
      k hk ?_ hδ
  have hrank : k - 1 = (k - 2) + 1 := by omega
  rw [hrank]
  exact hasUniformOrderedPatternRemoval_sourceFull
    k (k - 2) (by omega)

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RelativeSourceDensityParameter
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def densityParameter (α : ℝ) : ℝ := max 2 (Real.log (2 / α))

theorem densityParameter_ge_two (α : ℝ) : 2 ≤ densityParameter α := le_max_left _ _

theorem densityParameter_drop {α α' G p δ : ℝ}
    (hα : 0 < α) (hG : 0 < G) (hgain : G * α ≤ α')
    (hp : Real.log (2 / α) ≤ p) (hδ : δ ≤ Real.log G) (hroom : 2 ≤ p - δ) :
    densityParameter α' ≤ p - δ := by
  have hα' : 0 < α' := (mul_pos hG hα).trans_le hgain
  apply max_le hroom
  have hratio : 2 / α' ≤ 2 / (G * α) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hG hα) hgain
  have hlog := Real.log_le_log (by positivity : 0 < 2 / α') hratio
  have heq : Real.log (2 / (G * α)) = Real.log (2 / α) - Real.log G := by
    rw [Real.log_div (by norm_num) (mul_ne_zero hG.ne' hα.ne'),
      Real.log_mul hG.ne' hα.ne', Real.log_div (by norm_num) hα.ne']
    ring
  rw [heq] at hlog
  linarith

theorem selected_amplification_log_gain {κ H₀ K p : ℝ}
    (hκ : 0 < κ) (hH : 1 < κ * H₀) (hK : 1 < K) (hp : 1 ≤ p) :
    p ^ gainExponent K * (Real.log (κ * H₀) / 2) - Real.log 2 ≤
      Real.log (κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊ / 2) := by
  have hbase : 0 < κ * H₀ := by linarith
  have hid : κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊ =
      (κ * H₀) ^ (2 ^ ⌊levelCoefficient K * Real.log p⌋₊) := by
    rw [amplificationGain_closed hκ.ne']
    field_simp
  rw [Real.log_div (by rw [hid]; positivity) (by norm_num), hid, Real.log_pow]
  have hlow := mul_le_mul_of_nonneg_right (gain_base_at_selected_level hK hp).1
    (Real.log_nonneg hH.le)
  norm_cast at hlow ⊢
  linarith

end Erdos3

end

section

namespace Erdos3

theorem density_le_exp_sub_parameter {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    α ≤ Real.exp (2 - densityParameter α) := by
  have hlogα : Real.log α ≤ 0 := Real.log_nonpos hα.le hα1
  have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hp : densityParameter α ≤ 2 - Real.log α := by
    apply max_le (by linarith)
    rw [Real.log_div (by norm_num) hα.ne']
    linarith
  exact (Real.log_le_iff_le_exp hα).mp (by linarith)

theorem density_parameter_ge_of_invariant_failure {α A β C L : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hL : 0 ≤ L) (hC : 2 * C ≤ L)
    (hfail : L < A * densityParameter α ^ β + C) :
    (1 / (2 * A)) ^ (1 / β) * L ^ (1 / β) ≤ densityParameter α := by
  have hp : 0 < densityParameter α := by linarith [densityParameter_ge_two α]
  have hpower : L / (2 * A) ≤ densityParameter α ^ β := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hroot := Real.rpow_le_rpow (div_nonneg hL (by positivity)) hpower (by positivity : 0 ≤ 1 / β)
  have heq : (densityParameter α ^ β) ^ (1 / β) = densityParameter α := by
    rw [← Real.rpow_mul hp.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  rw [heq] at hroot
  have hleft : (L / (2 * A)) ^ (1 / β) = (1 / (2 * A)) ^ (1 / β) * L ^ (1 / β) := by
    rw [show L / (2 * A) = (1 / (2 * A)) * L by ring,
      Real.mul_rpow (by positivity) hL]
  rwa [hleft] at hroot

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def intervalIndicator (S : Finset ℕ) (n : ℕ) : ℝ := if n ∈ S then 1 else 0

noncomputable def intervalDensity (N : ℕ) (S : Finset ℕ) : ℝ := S.card / (N : ℝ)

theorem intervalIndicator_mem_Icc (S : Finset ℕ) (n : ℕ) :
    intervalIndicator S n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold intervalIndicator
  split <;> norm_num

theorem mean_intervalIndicator {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    (𝔼 n : Fin N, intervalIndicator S n.val) = intervalDensity N S := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hfilter : (Finset.range N).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hsum : (∑ n : Fin N, intervalIndicator S n.val) = (S.card : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [intervalIndicator, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, hfilter]
  rw [hsum]
  rfl

theorem intervalDensity_pos {N : ℕ} {S : Finset ℕ} (hN : 0 < N) (hS : S.Nonempty) :
    0 < intervalDensity N S :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr hS) (by exact_mod_cast hN)

theorem intervalDensity_le_one {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    intervalDensity N S ≤ 1 := by
  have hcard : S.card ≤ N := (Finset.card_le_card hS).trans_eq (Finset.card_range N)
  exact div_le_one_of_le₀ (by exact_mod_cast hcard) (Nat.cast_nonneg N)

def progressionPreimage (S : Finset ℕ) (a q M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun n => a + q * n ∈ S

theorem progressionPreimage_subset (S : Finset ℕ) (a q M : ℕ) :
    progressionPreimage S a q M ⊆ Finset.range M := Finset.filter_subset _ _

theorem APFree.progressionPreimage {S : Finset ℕ} {k : ℕ} (hS : APFree (S : Set ℕ) k)
    (a q M : ℕ) (hq : 0 < q) : APFree (progressionPreimage S a q M : Set ℕ) k := by
  apply (hS.affine_preimage a q hq).mono
  intro n hn
  exact (Finset.mem_filter.mp hn).2

theorem mean_progression_indicator (S : Finset ℕ) (a q M : ℕ) :
    (𝔼 n : Fin M, intervalIndicator S (a + q * n.val)) =
      intervalDensity M (progressionPreimage S a q M) := by
  rw [← mean_intervalIndicator (progressionPreimage_subset S a q M)]
  apply Finset.expect_congr rfl
  intro n _
  simp only [intervalIndicator, progressionPreimage, Finset.mem_filter, Finset.mem_range,
    n.isLt, true_and]

theorem intervalDensity_pos_iff {N : ℕ} {S : Finset ℕ} (hN : 0 < N) :
    0 < intervalDensity N S ↔ S.Nonempty := by
  constructor
  · intro h
    by_contra hn
    have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he, intervalDensity] at h
  · exact intervalDensity_pos hN

end Erdos3

end

section

namespace Erdos3

open Filter

theorem eventually_sublinear_drop_room {ν c : ℝ} (hν : ν < 1) :
    ∀ᶠ p : ℝ in atTop, 2 ≤ p - c * p ^ ν := by
  have hgrowth := (tendsto_rpow_atTop (sub_pos.mpr hν)).eventually_ge_atTop (2 * c)
  filter_upwards [hgrowth, eventually_ge_atTop (4 : ℝ)] with p hp hp4
  have hp0 : 0 < p := by linarith
  have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hp0.le ν)
  have heq : p ^ (1 - ν) * p ^ ν = p := by
    rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
  rw [heq] at hmul
  linarith

theorem exists_selected_density_drop {κ H₀ K : ℝ}
    (hκ : 0 < κ) (hH : 1 < κ * H₀) (hK : 2 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in atTop,
      c * p ^ gainExponent K ≤
        Real.log (κ * amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊ / 2) ∧
      2 ≤ p - c * p ^ gainExponent K := by
  let c := Real.log (κ * H₀) / 4
  have hc : 0 < c := div_pos (Real.log_pos hH) (by norm_num)
  obtain ⟨hν, hν4⟩ := gainExponent_pos_le_quarter hK
  have hroom := eventually_sublinear_drop_room (c := c) (by linarith : gainExponent K < 1)
  have hlarge := (tendsto_rpow_atTop hν).eventually_ge_atTop (Real.log 2 / c)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hroom, hlarge, eventually_ge_atTop (1 : ℝ)] with p hroom hlarge hp
  refine ⟨?_, hroom⟩
  have hgain := selected_amplification_log_gain hκ hH (by linarith : 1 < K) hp
  have hlog2 : Real.log 2 ≤ c * p ^ gainExponent K := by
    have h := (div_le_iff₀ hc).mp hlarge
    simpa only [mul_comm] using h
  dsimp only [c] at hlog2 ⊢
  nlinarith

end Erdos3

end

section

namespace Erdos3.FixedDensity

theorem exists_naturalAP_of_cyclicAPVal_shortInterval
    {A : Set ℕ} {k N : ℕ} [NeZero N]
    (a d : ZMod N) (hd : d ≠ 0) (hk : 2 ≤ k)
    (L U : ℤ)
    (hinterval :
      ∀ j : ℕ, j < k →
        L ≤ cyclicAPVal a d j ∧ cyclicAPVal a d j ≤ U)
    (hwidth : 2 * (U - L) < (N : ℤ))
    (hA : ∀ j : ℕ, j < k → cyclicAPVal a d j ∈ A) :
    ∃ x step : ℕ, 1 ≤ step ∧
      ∀ j : ℕ, j < k → x + step * j ∈ A := by
  obtain ⟨s, hs, haffine⟩ :=
    cyclicAPVal_isIntegerAP a d hd L U hinterval hwidth
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · let step : ℕ := (-s).toNat
    have hstep_cast : (step : ℤ) = -s := by
      exact Int.natCast_toNat_eq_self.mpr (neg_nonneg.mpr hsneg.le)
    have hstep_pos : 0 < step := by omega
    refine ⟨cyclicAPVal a d (k - 1), step, hstep_pos, ?_⟩
    intro j hj
    have hlast : k - 1 < k := by omega
    have hrev : k - 1 - j < k := by omega
    have hindex :
        ((k - 1 - j : ℕ) : ℤ) = (k - 1 : ℕ) - (j : ℤ) := by
      omega
    have hterm :
        cyclicAPVal a d (k - 1) + step * j =
          cyclicAPVal a d (k - 1 - j) := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [hstep_cast, haffine (k - 1) hlast,
        haffine (k - 1 - j) hrev, hindex]
      ring
    rw [hterm]
    exact hA (k - 1 - j) hrev
  · let step : ℕ := s.toNat
    have hstep_cast : (step : ℤ) = s := by
      exact Int.natCast_toNat_eq_self.mpr hspos.le
    have hstep_pos : 0 < step := by omega
    refine ⟨cyclicAPVal a d 0, step, hstep_pos, ?_⟩
    intro j hj
    have hterm :
        cyclicAPVal a d 0 + step * j = cyclicAPVal a d j := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [hstep_cast, haffine j hj]
      ring
    rw [hterm]
    exact hA j hj

end Erdos3.FixedDensity

namespace Erdos3

open FixedDensity

noncomputable def cyclicIntervalSet (S : Finset ℕ) (m : ℕ) [NeZero m] : Finset (ZMod m) := by
  classical
  exact Finset.univ.filter fun x => x.val ∈ S

theorem cyclicIntervalSet_card {S : Finset ℕ} {N m : ℕ} [NeZero m]
    (hS : S ⊆ Finset.range N) (hNm : N ≤ m) : (cyclicIntervalSet S m).card = S.card := by
  classical
  symm
  apply Finset.card_bij (fun (x : ℕ) _ => (x : ZMod m))
  · intro x hx
    have hxm : x < m := (Finset.mem_range.mp (hS hx)).trans_le hNm
    simpa only [cyclicIntervalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.val_natCast_of_lt hxm] using hx
  · intro x hx y hy hxy
    have hxm : x < m := (Finset.mem_range.mp (hS hx)).trans_le hNm
    have hym : y < m := (Finset.mem_range.mp (hS hy)).trans_le hNm
    simpa only [ZMod.val_natCast_of_lt hxm, ZMod.val_natCast_of_lt hym] using
      congrArg (ZMod.val : ZMod m → ℕ) hxy
  · intro z hz
    have hzS : z.val ∈ S := (Finset.mem_filter.mp hz).2
    exact ⟨z.val, hzS, ZMod.natCast_zmod_val z⟩

theorem fixed_density_hasAP (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ S : Finset ℕ,
      S ⊆ Finset.range N → δ * N ≤ (S.card : ℝ) → HasAP (S : Set ℕ) k := by
  classical
  let K := max 2 k
  obtain ⟨c, hc, hcount⟩ := FixedDensity.szemeredi K (le_max_left _ _)
    (div_pos hδ (by norm_num : (0 : ℝ) < 4))
  let N₀ := ⌈1 / c⌉₊ + 1
  refine ⟨N₀, by dsimp [N₀]; omega, ?_⟩
  intro N hN S hS hdensity
  have hN0 : 0 < N := by dsimp [N₀] at hN; omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNc : 1 / c < (N : ℝ) := by
    have hlo := Nat.le_ceil (1 / c)
    have hhi : (⌈1 / c⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hN
    linarith
  let m := 4 * N
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  let T := cyclicIntervalSet S m
  have hNm : N ≤ m := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by dsimp [m]; positivity
  have hmean : δ / 4 ≤ mean (finsetIndicator T) := by
    rw [mean_finsetIndicator, cyclicIntervalSet_card hS hNm, ZMod.card]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hmR).mpr
    dsimp [m]
    push_cast
    nlinarith
  have hcyclic := hcount m T hmean
  have hf0 : ∀ x : ZMod m, 0 ≤ finsetIndicator T x := by
    intro x
    unfold finsetIndicator
    split <;> norm_num
  have hf1 : ∀ x : ZMod m, finsetIndicator T x ≤ 1 := by
    intro x
    unfold finsetIndicator
    split <;> norm_num
  have hmean1 : mean (finsetIndicator T) ≤ 1 := mean_le_of_le_const hf1
  have hmc : 1 < (m : ℝ) * c := by
    have hNc' := (div_lt_iff₀ hc).mp hNc
    have hNmR : (N : ℝ) ≤ m := by exact_mod_cast hNm
    exact hNc'.trans_le (mul_le_mul_of_nonneg_right hNmR hc.le)
  have hoff : 0 < cyclicAPOffDiagMass K m (finsetIndicator T) := by
    apply cyclicAPOffDiagMass_pos_of_count (by dsimp [K]; omega) hf0 hf1
    calc
      _ = mean (finsetIndicator T) := by simp
      _ ≤ 1 := hmean1
      _ < (m : ℝ) * c := hmc
      _ ≤ _ := mul_le_mul_of_nonneg_left hcyclic hmR.le
  obtain ⟨a, d, hd, hpos⟩ := exists_cyclicAP_of_offDiagMass_pos hf0 hoff
  have hterms (j : ℕ) (hj : j < K) : cyclicAPVal a d j ∈ S := by
    have hpositive := hpos (⟨j, hj⟩ : Fin K)
    have hmem : cyclicAPTerm a d (⟨j, hj⟩ : Fin K) ∈ T := by
      by_contra hn
      rw [finsetIndicator_of_not_mem hn] at hpositive
      linarith
    simpa only [T, cyclicIntervalSet, Finset.mem_filter, Finset.mem_univ, true_and,
      cyclicAPVal, cyclicAPTerm] using hmem
  have hinterval : ∀ j < K, (0 : ℤ) ≤ cyclicAPVal a d j ∧ (cyclicAPVal a d j : ℤ) ≤ N := by
    intro j hj
    have hlt := Finset.mem_range.mp (hS (hterms j hj))
    exact ⟨by positivity, by exact_mod_cast hlt.le⟩
  have hwidth : 2 * ((N : ℤ) - 0) < (m : ℤ) := by dsimp [m]; omega
  obtain ⟨a', d', hd', hAP⟩ := exists_naturalAP_of_cyclicAPVal_shortInterval
    a d hd (le_max_left _ _) 0 N hinterval hwidth hterms
  refine ⟨a', d', by omega, ?_⟩
  intro j hj
  simpa only [mul_comm] using hAP j (hj.trans_le (le_max_right 2 k))

end Erdos3

end

section

namespace Erdos3

theorem exp_neg_le_density_of_parameter_le {α T : ℝ}
    (hα : 0 < α) (hT : densityParameter α ≤ T) : Real.exp (-T) ≤ α := by
  have hlog : Real.log (2 / α) ≤ T := (le_max_right _ _).trans hT
  rw [Real.log_div (by norm_num) hα.ne'] at hlog
  apply (Real.le_log_iff_exp_le hα).mp
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  linarith

theorem fixed_density_terminal (k : ℕ) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (S : Finset ℕ), 1 < N →
      S ⊆ Finset.range N → APFree (S : Set ℕ) k → S.Nonempty →
      densityParameter (intervalDensity N S) ≤ T → C ≤ Real.log (Real.log N) → False := by
  obtain ⟨N₀, _, hN₀⟩ := fixed_density_hasAP k (Real.exp_pos (-T))
  let M := max 2 N₀
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by dsimp [M]; omega)
  let C := max 0 (Real.log (Real.log M))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro N S hN hS hfree hnonempty hp hsize
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hMNlog : Real.log M ≤ Real.log N :=
    (Real.log_le_log_iff (Real.log_pos hM1) (Real.log_pos hN1)).mp
      ((le_max_right _ _).trans hsize)
  have hMNreal : (M : ℝ) ≤ N :=
    (Real.log_le_log_iff (by linarith) (by linarith)).mp hMNlog
  have hMN : M ≤ N := by exact_mod_cast hMNreal
  have hN₀N : N₀ ≤ N := (le_max_right 2 N₀).trans hMN
  have hα : 0 < intervalDensity N S := intervalDensity_pos (by omega) hnonempty
  have hdensity := exp_neg_le_density_of_parameter_le hα hp
  have hcard : Real.exp (-T) * N ≤ (S.card : ℝ) :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < N)).mp hdensity
  exact hfree (hN₀ N hN₀N S hS hcard)

end Erdos3

end

section

namespace Erdos3

structure APFreeInterval (k : ℕ) where
  length : ℕ
  length_gt_one : 1 < length
  points : Finset ℕ
  subset : points ⊆ Finset.range length
  nonempty : points.Nonempty
  free : APFree (points : Set ℕ) k

namespace APFreeInterval

variable {k : ℕ}

noncomputable def density (S : APFreeInterval k) : ℝ := intervalDensity S.length S.points

noncomputable def parameter (S : APFreeInterval k) : ℝ := densityParameter S.density

theorem density_pos (S : APFreeInterval k) : 0 < S.density :=
  intervalDensity_pos (by have := S.length_gt_one; omega) S.nonempty

theorem parameter_ge_two (S : APFreeInterval k) : 2 ≤ S.parameter := densityParameter_ge_two _

def reindex (S : APFreeInterval k) (a q len : ℕ) (hq : 0 < q) (hlen : 1 < len)
    (hpos : 0 < intervalDensity len (progressionPreimage S.points a q len)) : APFreeInterval k where
  length := len
  length_gt_one := hlen
  points := progressionPreimage S.points a q len
  subset := progressionPreimage_subset _ _ _ _
  nonempty := (intervalDensity_pos_iff (by omega)).mp hpos
  free := S.free.progressionPreimage a q len hq

end APFreeInterval

theorem no_interval_invariant_of_descent (k : ℕ) (T Cmin : ℝ) :
    ∃ C₀ : ℝ, Cmin ≤ C₀ ∧ 0 ≤ C₀ ∧ ∀ A β : ℝ, 0 ≤ A →
      (∀ S : APFreeInterval k, A * S.parameter ^ β + C₀ ≤ Real.log (Real.log S.length) →
        T < S.parameter → ∃ S' : APFreeInterval k,
          A * S'.parameter ^ β + C₀ ≤ Real.log (Real.log S'.length) ∧
          S'.parameter + 1 ≤ S.parameter) →
      ∀ S : APFreeInterval k, ¬ A * S.parameter ^ β + C₀ ≤ Real.log (Real.log S.length) := by
  obtain ⟨C, hC, hterminal⟩ := fixed_density_terminal k T
  refine ⟨max Cmin C, le_max_left _ _, hC.trans (le_max_right _ _), ?_⟩
  intro A β hA hstep
  apply no_invariant_of_descent
    (P := fun S : APFreeInterval k => A * S.parameter ^ β + max Cmin C ≤ Real.log (Real.log S.length))
    APFreeInterval.parameter T
  · intro S _
    linarith [S.parameter_ge_two]
  · intro S hinvariant hsmall
    apply hterminal S.length S.points S.length_gt_one S.subset S.free S.nonempty hsmall
    have hnonneg : 0 ≤ A * S.parameter ^ β := mul_nonneg hA (Real.rpow_nonneg (by linarith [S.parameter_ge_two]) _)
    have hreserve : C ≤ max Cmin C := le_max_right _ _
    linarith
  · exact hstep

end Erdos3

end

section

namespace Erdos3

theorem densityParameter_eq_log_of_two_lt {α : ℝ}
    (hp : 2 < densityParameter α) :
    densityParameter α = Real.log (2 / α) := by
  have hlog : 2 < Real.log (2 / α) :=
    (lt_max_iff.mp hp).resolve_left (lt_irrefl 2)
  exact max_eq_right hlog.le

theorem exp_neg_densityParameter_eq_half {α : ℝ}
    (hα : 0 < α) (hp : 2 < densityParameter α) :
    Real.exp (-densityParameter α) = α / 2 := by
  rw [densityParameter_eq_log_of_two_lt hp, Real.exp_neg,
    Real.exp_log (div_pos (by norm_num) hα)]
  simp only [inv_div]

namespace APFreeInterval

theorem exp_neg_parameter_eq_half {k : ℕ} (S : APFreeInterval k)
    (hp : 2 < S.parameter) : Real.exp (-S.parameter) = S.density / 2 :=
  exp_neg_densityParameter_eq_half S.density_pos hp

end APFreeInterval
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ZeroBasedExtremalSet
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_zero_based_extremalSet {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ APFree (S : Set ℕ) k ∧ S.card = extremalNumber k N := by
  classical
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremalSet hk N
  let T := S.image (fun n => n - 1)
  have hT : T ⊆ Finset.range N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hxs := Finset.mem_Icc.mp (hS hx)
    exact Finset.mem_range.mpr (by omega)
  have hTf : APFree (T : Set ℕ) k := by
    apply (hfree.affine_preimage 1 1 (by omega)).mono
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hxs := Finset.mem_Icc.mp (hS hx)
    have he : 1 + 1 * (x - 1) = x := by omega
    simpa only [Set.mem_preimage, he, Finset.mem_coe] using hx
  have hTc : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hx1 := (Finset.mem_Icc.mp (hS hx)).1
    have hy1 := (Finset.mem_Icc.mp (hS hy)).1
    change x - 1 = y - 1 at he
    omega
  exact ⟨T, hT, hTf, hTc.trans hcard⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityBoundFromInvariant
noncomputable section
namespace OAI

section

namespace Erdos3

open Filter
open scoped BigOperators

theorem quantitativeDensityBound_of_eventually {k : ℕ} {C c η : ℝ}
    (hC : 0 < C) (hc : 0 < c) (hη : 0 < η)
    (hbound : ∀ᶠ N : ℕ in atTop, (extremalNumber k N : ℝ) ≤
      C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))) : QuantitativeDensityBound k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hbound
  let C' := C + ∑ n ∈ Finset.range N₀, Real.exp (c * (Real.log (Real.log n)) ^ (1 + η))
  have hCC' : C ≤ C' := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  refine ⟨C', c, η, hC.trans_le hCC', hc, hη, ?_⟩
  intro N _
  by_cases hlarge : N₀ ≤ N
  · exact (hN₀ N hlarge).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' (Nat.cast_nonneg N)) (Real.exp_pos _).le)
  · have hNmem : N ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
    have hterm : Real.exp (c * (Real.log (Real.log N)) ^ (1 + η)) ≤ C' := by
      have hsum := Finset.single_le_sum (fun n (_ : n ∈ Finset.range N₀) => (Real.exp_pos
        (c * (Real.log (Real.log n)) ^ (1 + η))).le) hNmem
      exact hsum.trans (le_add_of_nonneg_left hC.le)
    have hscale : 1 ≤ C' * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) := by
      have h := mul_le_mul_of_nonneg_right hterm
        (Real.exp_pos (-c * (Real.log (Real.log N)) ^ (1 + η))).le
      have heq : Real.exp (c * (Real.log (Real.log N)) ^ (1 + η)) *
          Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) = 1 := by
        rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
      rwa [heq] at h
    have hcard : (extremalNumber k N : ℝ) ≤ N := by exact_mod_cast extremalNumber_le k N
    have hmul := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α := ℝ) N)
    nlinarith

end Erdos3

end

section

namespace Erdos3

open Filter

theorem quantitative_density_of_no_invariant {k : ℕ} (hk : 0 < k)
    {A β C₀ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hβ1 : β < 1)
    (hno : ∀ S : APFreeInterval k,
      ¬ A * S.parameter ^ β + C₀ ≤ Real.log (Real.log S.length)) : QuantitativeDensityBound k := by
  let c := (1 / (2 * A)) ^ (1 / β)
  let η := 1 / β - 1
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hη : 0 < η := by
    have hid : (1 / β) * β = 1 := one_div_mul_cancel hβ.ne'
    have hip : 0 < 1 / β := one_div_pos.mpr hβ
    dsimp [η]
    nlinarith
  have hηeq : 1 + η = 1 / β := by dsimp [η]; ring
  apply quantitativeDensityBound_of_eventually (Real.exp_pos 2) hc hη
  have hloglog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hloglog.eventually_ge_atTop (max 0 (2 * C₀)), eventually_ge_atTop (3 : ℕ)] with
    N hlarge hN
  obtain ⟨S, hS, hfree, hcard⟩ := exists_zero_based_extremalSet hk N
  by_cases hnonempty : S.Nonempty
  · let X : APFreeInterval k := ⟨N, by omega, S, hS, hnonempty, hfree⟩
    have hα : 0 < intervalDensity N S := intervalDensity_pos (by omega) hnonempty
    have hα1 : intervalDensity N S ≤ 1 := intervalDensity_le_one hS
    have hL : 0 ≤ Real.log (Real.log N) := (le_max_left _ _).trans hlarge
    have hC : 2 * C₀ ≤ Real.log (Real.log N) := (le_max_right _ _).trans hlarge
    have hfail : Real.log (Real.log N) < A * densityParameter (intervalDensity N S) ^ β + C₀ :=
      lt_of_not_ge (hno X)
    have hp := density_parameter_ge_of_invariant_failure hA hβ hL hC hfail
    have hdensity : intervalDensity N S ≤
        Real.exp 2 * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η)) := by
      calc
        _ ≤ Real.exp (2 - densityParameter (intervalDensity N S)) := density_le_exp_sub_parameter hα hα1
        _ ≤ Real.exp (2 - c * (Real.log (Real.log N)) ^ (1 + η)) := by
          apply Real.exp_le_exp.mpr
          rw [hηeq]
          linarith
        _ = _ := by simp only [sub_eq_add_neg, Real.exp_add, neg_mul]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    calc
      (extremalNumber k N : ℝ) = intervalDensity N S * N := by
        rw [← hcard]
        exact (div_mul_cancel₀ _ hN0).symm
      _ ≤ (Real.exp 2 * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))) * N :=
        mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg N)
      _ = _ := by ring
  · have hS0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    rw [← hcard, hS0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

end Erdos3

end

end OAI
end

