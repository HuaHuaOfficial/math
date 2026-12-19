import Conjectures.Erdos.ProgressionsPort.G0031

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.LowerStepSquare
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squareLayer (j : ℕ) : Submodule ℚ (L × L) where
  carrier := {x | x.1 ∈ F.layer j ∧ x.2 ∈ F.layer j ∧ x.1 - x.2 ∈ F.layer (j + 1)}
  zero_mem' := by simp
  add_mem' hx hy := by
    refine ⟨(F.layer j).add_mem hx.1 hy.1, (F.layer j).add_mem hx.2.1 hy.2.1, ?_⟩
    change _ + _ - (_ + _) ∈ F.layer (j + 1)
    rw [show ∀ a b c d : L, a + b - (c + d) = (a - c) + (b - d) by intros; abel]
    exact (F.layer (j + 1)).add_mem hx.2.2 hy.2.2
  smul_mem' r x hx := by
    refine ⟨(F.layer j).smul_mem r hx.1, (F.layer j).smul_mem r hx.2.1, ?_⟩
    change r • x.1 - r • x.2 ∈ F.layer (j + 1)
    rw [← smul_sub]
    exact (F.layer (j + 1)).smul_mem r hx.2.2

@[simp] theorem mem_squareLayer (j : ℕ) (x : L × L) :
    x ∈ F.squareLayer j ↔
      x.1 ∈ F.layer j ∧ x.2 ∈ F.layer j ∧ x.1 - x.2 ∈ F.layer (j + 1) := Iff.rfl

theorem squareLayer_antitone : Antitone F.squareLayer := by
  intro i j hij x hx
  exact ⟨F.antitone hij hx.1, F.antitone hij hx.2.1,
    F.antitone (Nat.add_le_add_right hij 1) hx.2.2⟩

theorem squareLayer_lie_mem {i j : ℕ} {x y : L × L}
    (hx : x ∈ F.squareLayer i) (hy : y ∈ F.squareLayer j) :
    ⁅x, y⁆ ∈ F.squareLayer (i + j) := by
  refine ⟨F.lie_mem hx.1 hy.1, F.lie_mem hx.2.1 hy.2.1, ?_⟩
  change ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ ∈ F.layer (i + j + 1)
  have he : ⁅x.1, y.1⁆ - ⁅x.2, y.2⁆ =
      ⁅x.1 - x.2, y.1⁆ + ⁅x.2, y.1 - y.2⁆ := by
    simp only [sub_lie, lie_sub]
    abel
  rw [he]
  exact (F.layer (i + j + 1)).add_mem
    (by simpa only [Nat.add_right_comm i 1 j] using F.lie_mem hx.2.2 hy.1)
    (by simpa only [Nat.add_assoc] using F.lie_mem hx.2.1 hy.2.2)

def squareLieSubalgebra : LieSubalgebra ℚ (L × L) :=
  { F.squareLayer 1 with
    lie_mem' := fun hx hy => F.squareLayer_antitone (by omega) (F.squareLayer_lie_mem hx hy) }

@[simp] theorem mem_squareLieSubalgebra (x : L × L) :
    x ∈ F.squareLieSubalgebra ↔ x.1 - x.2 ∈ F.layer 2 := by
  change x ∈ F.squareLayer 1 ↔ _
  simp only [mem_squareLayer, F.one_eq_top, Submodule.mem_top, true_and]

def squareFiltration : NilpotentLieFiltration F.squareLieSubalgebra s where
  layer j := (F.squareLayer j).comap F.squareLieSubalgebra.incl.toLinearMap
  antitone := fun _ _ hij x hx => F.squareLayer_antitone hij hx
  one_eq_top := by
    apply top_unique
    intro x _
    exact x.property
  lie_mem := fun hx hy => F.squareLayer_lie_mem hx hy
  terminal := by
    apply bot_unique
    intro x hx
    change x = 0
    apply Subtype.ext
    apply Prod.ext
    · exact (Submodule.mem_bot ℚ).mp (F.terminal ▸ hx.1)
    · exact (Submodule.mem_bot ℚ).mp (F.terminal ▸ hx.2.1)

@[simp] theorem mem_squareFiltration_layer (j : ℕ) (x : F.squareLieSubalgebra) :
    x ∈ F.squareFiltration.layer j ↔ (x : L × L) ∈ F.squareLayer j := Iff.rfl

theorem mem_squareFiltration_top (x : F.squareLieSubalgebra) :
    x ∈ F.squareFiltration.layer s ↔ x.val.1 ∈ F.layer s ∧ x.val.1 = x.val.2 := by
  change x.val ∈ F.squareLayer s ↔ _
  rw [mem_squareLayer, F.terminal, Submodule.mem_bot, sub_eq_zero]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, h.2 ▸ h.1, h.2⟩

def squareFst : F.squareLieSubalgebra →ₗ⁅ℚ⁆ L :=
  (LieHom.fst ℚ L L).comp F.squareLieSubalgebra.incl

def squareSnd : F.squareLieSubalgebra →ₗ⁅ℚ⁆ L :=
  (LieHom.snd ℚ L L).comp F.squareLieSubalgebra.incl

@[simp] theorem squareFst_apply (x : F.squareLieSubalgebra) : F.squareFst x = x.val.1 := rfl
@[simp] theorem squareSnd_apply (x : F.squareLieSubalgebra) : F.squareSnd x = x.val.2 := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem NilpotentLieFiltration.top_layer_central (F : NilpotentLieFiltration L s)
    {v : L} (hv : v ∈ F.layer s) (w : L) : ⁅v, w⁆ = 0 := by
  have hw : w ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have h := F.lie_mem hv hw
  simpa only [F.terminal, Submodule.mem_bot] using h

theorem rationalLieInclusion_central (v : L) (hv : ∀ w : L, ⁅v, w⁆ = 0)
    (w : ℝ ⊗[ℚ] L) : ⁅rationalLieInclusion v, w⁆ = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul r w => simp only [rationalLieInclusion_apply, LieAlgebra.ExtendScalars.bracket_tmul,
      hv, TensorProduct.tmul_zero]
  | add x y hx hy => rw [lie_add, hx, hy, add_zero]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem scaled_basis_mem_bchSubgroup (b : Basis κ ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (N : ℕ)
    (hgrid : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ) (j : κ) :
    (⟨(N : ℚ) • b j⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ := by
  classical
  have hx : b.equivFun ((N : ℚ) • b j) ∈ scaledIntegerGrid N := by
    refine ⟨fun k => if k = j then 1 else 0, ?_⟩
    ext k
    by_cases h : k = j
    · subst k
      simp [Basis.equivFun_apply]
    · simp [Basis.equivFun_apply, h]
  have h := hgrid hx
  change (⟨b.equivFun.symm (b.equivFun ((N : ℚ) • b j))⟩ : NilpotentLieBCHGroup L s hnil) ∈ Γ at h
  simpa only [LinearEquiv.symm_apply_apply] using h

theorem scaled_real_basis_mem_realification (b : Basis κ ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (N : ℕ)
    (hgrid : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ) (j : κ) :
    (⟨(N : ℝ) • (b.baseChange ℝ) j⟩ : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hnil)) ∈ Γ.map realificationHom := by
  refine Subgroup.mem_map.mpr ⟨⟨(N : ℚ) • b j⟩, scaled_basis_mem_bchSubgroup b Γ N hgrid j, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion ((N : ℚ) • b j) = (N : ℝ) • (b.baseChange ℝ) j
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul, Basis.baseChange_apply, rationalLieInclusion_apply]

omit [Fintype κ] in
theorem scaled_real_basis_central (b : Basis κ ℚ L) (j : κ)
    (hv : ∀ w : L, ⁅b j, w⁆ = 0) (N : ℕ) (w : ℝ ⊗[ℚ] L) :
    ⁅(N : ℝ) • (b.baseChange ℝ) j, w⁆ = 0 := by
  rw [smul_lie, Basis.baseChange_apply]
  change (N : ℝ) • ⁅rationalLieInclusion (b j), w⁆ = 0
  rw [rationalLieInclusion_central _ hv, smul_zero]

omit [Fintype κ] in
theorem scaled_real_basis_coordinate_bound (e : Basis ι ℚ L) (b : Basis κ ℚ L)
    (N : ℕ) (j : κ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i, |(e.repr (b j) i : ℝ)| ≤ B) :
    coordinateL2Norm ((e.baseChange ℝ).equivFun ((N : ℝ) • (b.baseChange ℝ) j)) ≤
      (Fintype.card ι + 1) * ((N : ℝ) * B) := by
  apply coordinateL2Norm_le_card_bound _ (mul_nonneg (Nat.cast_nonneg N) hB)
  intro i
  change |(e.baseChange ℝ).repr ((N : ℝ) • (b.baseChange ℝ) j) i| ≤ _
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul]
  rw [abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  simpa [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Algebra.smul_def] using hb i

end Erdos3

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem omitted_weighted_top (i : σ) (hi : bound i = 1) (hs : ∑ j, bound j = s) :
    F.weightedLayer (omittedCoordinateWeight i) s = ⊥ := by
  have h := omittedCoordinateWeight_total i bound
  rw [hi, hs] at h
  simpa only [h] using F.weightedLayer_terminal (omittedCoordinateWeight i)

theorem additiveTriple_top_group_relation (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (htop : F.weightedLayer c s = ⊥)
    (g : (F.additiveTripleFiltration i hi c hc).Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi c hc).subgroup s) :
    (NilpotentLieBCHGroup.map (F.additiveTripleFirst i hi c hc) g : F.Group) =
      NilpotentLieBCHGroup.map (F.additiveTripleSecond i hi c hc) g *
      NilpotentLieBCHGroup.map (F.additiveTripleThird i hi c hc) g := by
  apply NilpotentLieBCHGroup.ext
  change F.additiveTripleFirst i hi c hc g.coord =
    lieBCH s (F.additiveTripleSecond i hi c hc g.coord) (F.additiveTripleThird i hi c hc g.coord)
  rw [lieBCH_eq_add_of_lie_eq_zero F.ordinary.lowerCentralSeries_eq_bot
    (F.ordinary.top_layer_central (F.additiveTripleProjections_mem i hi c hc hg).2.1 _)]
  exact F.additiveTripleTop_relation i hi c hc htop hg

theorem additiveTriple_omitted_top_group_relation (i : σ) (hi : bound i = 1)
    (hs : ∑ j, bound j = s)
    (g : (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).subgroup s) :
    (NilpotentLieBCHGroup.map (F.additiveTripleFirst i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)) g : F.Group) =
      NilpotentLieBCHGroup.map (F.additiveTripleSecond i hi.le (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)) g *
      NilpotentLieBCHGroup.map (F.additiveTripleThird i hi.le (omittedCoordinateWeight i)
        (omittedCoordinateWeight_le_one i)) g :=
  F.additiveTriple_top_group_relation i hi.le _ _ (F.omitted_weighted_top i hi hs) g hg

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def squareFstHom : F.squareFiltration.Group →* F.Group :=
  map F.squareFst

noncomputable def squareSndHom : F.squareFiltration.Group →* F.Group :=
  map F.squareSnd

@[simp] theorem squareFstHom_coord (g : F.squareFiltration.Group) :
    (F.squareFstHom g).coord = g.coord.val.1 := rfl

@[simp] theorem squareSndHom_coord (g : F.squareFiltration.Group) :
    (F.squareSndHom g).coord = g.coord.val.2 := rfl

noncomputable def squareLattice (Γ : Subgroup F.Group) : Subgroup F.squareFiltration.Group :=
  Γ.comap F.squareFstHom ⊓ Γ.comap F.squareSndHom

theorem mem_squareLattice (Γ : Subgroup F.Group) (g : F.squareFiltration.Group) :
    g ∈ F.squareLattice Γ ↔ F.squareFstHom g ∈ Γ ∧ F.squareSndHom g ∈ Γ := Iff.rfl

theorem squareLattice_le_fst (Γ : Subgroup F.Group) : F.squareLattice Γ ≤ Γ.comap F.squareFstHom :=
  fun _ h => h.1

theorem squareLattice_le_snd (Γ : Subgroup F.Group) : F.squareLattice Γ ≤ Γ.comap F.squareSndHom :=
  fun _ h => h.2

theorem square_projections_joint_injective {g h : F.squareFiltration.Group}
    (hfst : F.squareFstHom g = F.squareFstHom h) (hsnd : F.squareSndHom g = F.squareSndHom h) : g = h := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  exact Prod.ext (congrArg NilpotentLieBCHGroup.coord hfst) (congrArg NilpotentLieBCHGroup.coord hsnd)

theorem square_top_projections {g : F.squareFiltration.Group}
    (hg : g ∈ F.squareFiltration.subgroup s) :
    F.squareFstHom g ∈ F.subgroup s ∧ F.squareFstHom g = F.squareSndHom g := by
  have h := (F.mem_squareFiltration_top g.coord).mp hg
  exact ⟨h.1, NilpotentLieBCHGroup.ext h.2⟩

theorem top_commutes (g : F.Group) (hg : g ∈ F.subgroup s) (h : F.Group) : Commute g h :=
  commute_of_lie_eq_zero g h (F.top_layer_central hg h.coord)

end Erdos3.NilpotentLieFiltration

namespace Erdos3

variable {G H : Type*} [Group G] [Group H]

theorem cosetMap_smul (Γ : Subgroup G) (Λ : Subgroup H) (φ : G →* H)
    (hφ : Γ ≤ Λ.comap φ) (g : G) (x : G ⧸ Γ) :
    cosetMap Γ Λ φ hφ (g • x) = φ g • cosetMap Γ Λ φ hφ x := by
  induction x using Quotient.inductionOn with
  | h a =>
    change (QuotientGroup.mk (φ (g * a)) : H ⧸ Λ) = QuotientGroup.mk (φ g * φ a)
    rw [map_mul]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem realLayer_eq_span_basis (b : Basis ι ℚ L) (i : ℕ) (S : Set ι)
    (hS : F.layer i = Submodule.span ℚ (b '' S)) :
    (F.realLayer i).toSubmodule = Submodule.span ℝ (b.baseChange ℝ '' S) := by
  change (F.layer i).baseChange ℝ = _
  rw [hS, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem realLayer_le_span_scaled_basis (b : Basis ι ℚ L) (i : ℕ) (S : Set ι)
    (hS : F.layer i = Submodule.span ℚ (b '' S)) (N : ℕ) (hN : 0 < N) :
    (F.realLayer i).toSubmodule ≤
      Submodule.span ℝ (Set.range (fun j : S => (N : ℝ) • b.baseChange ℝ j)) := by
  rw [F.realLayer_eq_span_basis b i S hS]
  apply Submodule.span_le.mpr
  rintro v ⟨j, hj, rfl⟩
  change b.baseChange ℝ j ∈
    Submodule.span ℝ (Set.range (fun j : S => (N : ℝ) • b.baseChange ℝ j))
  have h : (N : ℝ)⁻¹ • ((N : ℝ) • b.baseChange ℝ j) ∈
      Submodule.span ℝ (Set.range (fun j : S => (N : ℝ) • b.baseChange ℝ j)) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  simpa only [smul_smul, inv_mul_cancel₀ (show (N : ℝ) ≠ 0 by exact_mod_cast hN.ne'),
    one_smul] using h

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open scoped BigOperators TensorProduct

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem realAdditiveTripleProjection_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (j : Fin 3) {n : ℕ}
    {g : (F.additiveTripleFiltration i hi c hc).realification.Group}
    (hg : g ∈ (F.additiveTripleFiltration i hi c hc).realification.subgroup n) :
    F.realAdditiveTripleProjection i hi c hc j g ∈ F.realification.ordinary.subgroup n := by
  have hm := (F.realifiedAdditiveTripleEquiv_mem_layer i hi c hc n g.coord).mp hg
  obtain ⟨h₀, h₁, h₂⟩ := F.realification.additiveTripleProjections_mem i hi c hc hm
  change (F.realAdditiveTripleProjection i hi c hc j g).coord ∈ F.realification.ordinary.layer n
  rw [F.realAdditiveTripleProjection_coord]
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂

theorem realAdditiveTriple_top_group_relation (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (htop : F.realification.weightedLayer c s = ⊥)
    (g : (F.additiveTripleFiltration i hi c hc).realification.Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi c hc).realification.subgroup s) :
    F.realAdditiveTripleProjection i hi c hc 0 g =
      F.realAdditiveTripleProjection i hi c hc 1 g *
        F.realAdditiveTripleProjection i hi c hc 2 g := by
  let q : (F.realification.additiveTripleFiltration i hi c hc).Group :=
    ⟨F.realifiedAdditiveTripleEquiv i hi c hc g.coord⟩
  have hq : q ∈ (F.realification.additiveTripleFiltration i hi c hc).subgroup s :=
    (F.realifiedAdditiveTripleEquiv_mem_layer i hi c hc s g.coord).mp hg
  have he (j : Fin 3) : F.realAdditiveTripleProjection i hi c hc j g =
      (NilpotentLieBCHGroup.map (F.realification.additiveTripleProjection i hi c hc j) q :
        F.realification.Group) := by
    apply NilpotentLieBCHGroup.ext
    exact F.realAdditiveTripleProjection_coord i hi c hc j g
  rw [he 0, he 1, he 2]
  exact F.realification.additiveTriple_top_group_relation i hi c hc htop q hq

theorem realAdditiveTriple_top_phase {A : Type*} [Add A]
    (i : σ) (hi : bound i ≤ 1) (c : σ → ℕ) (hc : ∀ j, c j ≤ 1)
    (htop : F.realification.weightedLayer c s = ⊥) (χ : F.realification.Group → A)
    (hχ : ∀ z w, z ∈ F.realification.ordinary.subgroup s →
      w ∈ F.realification.ordinary.subgroup s → χ (z * w) = χ z + χ w)
    (g : (F.additiveTripleFiltration i hi c hc).realification.Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi c hc).realification.subgroup s) :
    χ (F.realAdditiveTripleProjection i hi c hc 0 g) =
      χ (F.realAdditiveTripleProjection i hi c hc 1 g) +
        χ (F.realAdditiveTripleProjection i hi c hc 2 g) := by
  rw [F.realAdditiveTriple_top_group_relation i hi c hc htop g hg]
  exact hχ _ _ (F.realAdditiveTripleProjection_mem i hi c hc 1 hg)
    (F.realAdditiveTripleProjection_mem i hi c hc 2 hg)

theorem realAdditiveTriple_omitted_top_group_relation (i : σ) (hi : bound i = 1)
    (hs : ∑ j, bound j = s)
    (g : (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).realification.Group)
    (hg : g ∈ (F.additiveTripleFiltration i hi.le (omittedCoordinateWeight i)
      (omittedCoordinateWeight_le_one i)).realification.subgroup s) :
    F.realAdditiveTripleProjection i hi.le _ (omittedCoordinateWeight_le_one i) 0 g =
      F.realAdditiveTripleProjection i hi.le _ (omittedCoordinateWeight_le_one i) 1 g *
        F.realAdditiveTripleProjection i hi.le _ (omittedCoordinateWeight_le_one i) 2 g :=
  F.realAdditiveTriple_top_group_relation i hi.le _ _
    (F.realification.omitted_weighted_top i hi hs) g hg

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup CircleFourier

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (Γ : Subgroup F.Group)

noncomputable def squareObservable (ε : F.Group) (u : F.Group ⧸ Γ → ℂ)
    (x : F.squareFiltration.Group ⧸ F.squareLattice Γ) : ℂ :=
  u (ε • cosetMap (F.squareLattice Γ) Γ F.squareFstHom (F.squareLattice_le_fst Γ) x) *
    star (u (cosetMap (F.squareLattice Γ) Γ F.squareSndHom (F.squareLattice_le_snd Γ) x))

theorem squareObservable_mk (ε : F.Group) (u : F.Group ⧸ Γ → ℂ)
    (g : F.squareFiltration.Group) :
    F.squareObservable Γ ε u (QuotientGroup.mk g) =
      u (QuotientGroup.mk (ε * F.squareFstHom g)) * star (u (QuotientGroup.mk (F.squareSndHom g))) := rfl

theorem squareObservable_norm_le (ε : F.Group) (u : F.Group ⧸ Γ → ℂ)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ x, ‖u x‖ ≤ B)
    (x : F.squareFiltration.Group ⧸ F.squareLattice Γ) :
    ‖F.squareObservable Γ ε u x‖ ≤ B ^ 2 := by
  rw [squareObservable, norm_mul, norm_star, pow_two]
  exact mul_le_mul (hu _) (hu _) (norm_nonneg _) hB

theorem squareObservable_top_invariant (ε : F.Group) (u : F.Group ⧸ Γ → ℂ)
    (χ : F.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.subgroup s, ∀ x, u (z • x) = character (χ z) * u x)
    (k : F.squareFiltration.Group) (hk : k ∈ F.squareFiltration.subgroup s)
    (x : F.squareFiltration.Group ⧸ F.squareLattice Γ) :
    F.squareObservable Γ ε u (k • x) = F.squareObservable Γ ε u x := by
  obtain ⟨hz, heq⟩ := F.square_top_projections hk
  let z := F.squareFstHom k
  have hε : ∀ y : F.Group ⧸ Γ, ε • (z • y) = z • (ε • y) := by
    intro y
    rw [← mul_smul, ← mul_smul, (F.top_commutes z hz ε).eq]
  simp only [squareObservable, cosetMap_smul, ← heq]
  rw [hε, hu z hz, hu z hz, star_mul]
  have hc : character (χ z) * star (character (χ z)) = 1 := by
    rw [← character_neg, ← character_add, add_neg_cancel, character_zero]
  calc
    _ = (character (χ z) * star (character (χ z))) *
        (u (ε • cosetMap (F.squareLattice Γ) Γ F.squareFstHom (F.squareLattice_le_fst Γ) x) *
          star (u (cosetMap (F.squareLattice Γ) Γ F.squareSndHom (F.squareLattice_le_snd Γ) x))) := by ring
    _ = _ := by rw [hc, one_mul]

theorem exists_square_observable_descent (ε : F.Group) (u : F.Group ⧸ Γ → ℂ)
    (χ : F.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.subgroup s, ∀ x, u (z • x) = character (χ z) * u x) :
    let I := F.squareFiltration.layerIdeal s
    let π := quotientHom (hnil := F.squareFiltration.lowerCentralSeries_eq_bot) I
    ∃! v : _ ⧸ (F.squareLattice Γ).map π → ℂ, ∀ g : F.squareFiltration.Group,
      v (QuotientGroup.mk (π g)) = F.squareObservable Γ ε u (QuotientGroup.mk g) := by
  dsimp only
  apply exists_unique_observable_reconstruction _ (quotientHom_surjective _)
    (F.squareLattice Γ) _ le_rfl (F.squareObservable Γ ε u)
  intro k hk x
  rw [quotientHom_ker] at hk
  exact F.squareObservable_top_invariant Γ ε u χ hu k hk (QuotientGroup.mk x)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open CircleFourier

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1))

noncomputable def squareReductionHom : F.squareFiltration.Group →*
    F.squareFiltration.quotientTop.Group :=
  F.squareFiltration.quotientStepHom (F.squareFiltration.layerIdeal (s + 1)) le_rfl

theorem squareReductionHom_surjective : Function.Surjective F.squareReductionHom :=
  F.squareFiltration.quotientStepHom_surjective _ le_rfl

theorem squareReductionHom_ker : F.squareReductionHom.ker = F.squareFiltration.subgroup (s + 1) :=
  F.squareFiltration.quotientStepHom_ker _ le_rfl

noncomputable def reducedSquareOrbit {σ : Type*} {w : σ → ℕ}
    (q : F.squareFiltration.PolynomialOrbit w) : F.squareFiltration.quotientTop.PolynomialOrbit w :=
  F.squareFiltration.quotientPolynomialOrbit _ le_rfl q

theorem reducedSquareOrbit_eval {σ : Type*} {w : σ → ℕ}
    (q : F.squareFiltration.PolynomialOrbit w) (x : σ → ℤ) :
    F.squareFiltration.quotientTop.polynomialOrbitEval w x (F.reducedSquareOrbit q) =
      F.squareReductionHom (F.squareFiltration.polynomialOrbitEval w x q) :=
  F.squareFiltration.quotientPolynomialOrbit_eval _ le_rfl q x

theorem exists_reduced_square_observable (Γ : Subgroup F.Group) (ε : F.Group)
    (u : F.Group ⧸ Γ → ℂ) (χ : F.Group → CircleFourier.Circle)
    (hu : ∀ z ∈ F.subgroup (s + 1), ∀ x, u (z • x) = character (χ z) * u x) :
    ∃! v : F.squareFiltration.quotientTop.Group ⧸
      (F.squareLattice Γ).map F.squareReductionHom → ℂ,
      ∀ g : F.squareFiltration.Group, v (QuotientGroup.mk (F.squareReductionHom g)) =
        F.squareObservable Γ ε u (QuotientGroup.mk g) := by
  apply exists_unique_observable_reconstruction _ F.squareReductionHom_surjective
    (F.squareLattice Γ) _ le_rfl (F.squareObservable Γ ε u)
  intro k hk x
  rw [F.squareReductionHom_ker] at hk
  exact F.squareObservable_top_invariant Γ ε u χ hu k hk (QuotientGroup.mk x)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ShiftedPolynomialBasis
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

noncomputable def normalizedShiftLog (s : ℕ) (h : σ → ℚ) (a b : L)
    (p : VectorPolynomial σ ℚ L) : VectorPolynomial σ ℚ L :=
  lieBCH s (monomial 0 a) (lieBCH s (translate h p) (monomial 0 b))

theorem eval_normalizedShiftLog (s : ℕ) (h x : σ → ℚ) (a b : L)
    (p : VectorPolynomial σ ℚ L) :
    eval x (normalizedShiftLog s h a b p) = lieBCH s a (lieBCH s (eval (fun i => x i + h i) p) b) := by
  simp only [normalizedShiftLog, eval_lieBCH, eval_translate, eval_monomial,
    Finsupp.prod_zero_index, one_smul]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem normalizedShiftLog_adapted (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (a b : L) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) :
    F.Adapted w (normalizedShiftLog s h a b p) :=
  F.adapted_bch w (F.adapted_constant w a)
    (F.adapted_bch w (F.adapted_translate w hw h hp) (F.adapted_constant w b))

theorem normalizedShiftLog_sub_coefficient_mem (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (a b : L) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) (α : σ →₀ ℕ) :
    coefficients (normalizedShiftLog s h a b p - p) α ∈ F.layer (Finsupp.weight w α + 1) := by
  let p₀ : F.adaptedLieSubalgebra w := ⟨p, (F.mem_adaptedSubmodule w p).mpr hp⟩
  let p₁ : F.adaptedLieSubalgebra w :=
    ⟨translate h p, (F.mem_adaptedSubmodule w _).mpr (F.adapted_translate w hw h hp)⟩
  let c₁ := F.adaptedConstant w a
  let c₂ := F.adaptedConstant w b
  let I := F.shiftedAdaptedIdeal w
  let z := lieBCH s c₁ (lieBCH s p₁ c₂)
  have hz₁ : z - lieBCH s p₁ c₂ ∈ I :=
    lieBCH_sub_right_mem_of_mem_ideal (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot I
      (F.adaptedConstant_mem_shiftedIdeal w a) _
  have hz₂ : lieBCH s p₁ c₂ - p₁ ∈ I :=
    lieBCH_sub_left_mem_of_mem_ideal (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot I _
      (F.adaptedConstant_mem_shiftedIdeal w b)
  have hz₃ : p₁ - p₀ ∈ I := F.translate_sub_coefficient_mem w hw h hp
  have hz : z - p₀ ∈ I := by
    have hh := I.add_mem (I.add_mem hz₁ hz₂) hz₃
    have he : (z - lieBCH s p₁ c₂ + (lieBCH s p₁ c₂ - p₁)) + (p₁ - p₀) = z - p₀ := by abel
    rw [he] at hh
    exact hh
  have he : (F.adaptedLieSubalgebra w).incl z = normalizedShiftLog s h a b p := by
    dsimp only [z]
    rw [map_lieBCH, map_lieBCH]
    rfl
  have hh := hz α
  change coefficients ((F.adaptedLieSubalgebra w).incl (z - p₀)) α ∈ _ at hh
  rw [map_sub, he] at hh
  exact hh

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem positive_weight_of_ne_zero (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    {α : σ →₀ ℕ} (hα : α ≠ 0) : 0 < Finsupp.weight w α := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hα
  exact (hw i).trans_le (Finsupp.le_weight_of_ne_zero' w hi)

theorem exists_square_polynomial (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p q : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) (hq : F.Adapted w q)
    (hdiff : ∀ α, coefficients (p - q) α ∈ F.layer (Finsupp.weight w α + 1))
    (hzero : coefficients (p - q) 0 ∈ F.layer 2) :
    ∃ r : VectorPolynomial σ ℚ F.squareLieSubalgebra,
      F.squareFiltration.Adapted w r ∧
      VectorPolynomial.map F.squareFst.toLinearMap r = p ∧
      VectorPolynomial.map F.squareSnd.toLinearMap r = q := by
  simp only [map_sub, Finsupp.sub_apply] at hdiff hzero
  have hcoeff (α : σ →₀ ℕ) : coefficients (pair p q) α ∈ F.squareLieSubalgebra.toSubmodule := by
    rw [coefficients_pair]
    change (coefficients p α, coefficients q α) ∈ F.squareLieSubalgebra
    rw [F.mem_squareLieSubalgebra]
    change coefficients p α - coefficients q α ∈ F.layer 2
    by_cases hα : α = 0
    · simpa only [hα] using hzero
    · exact F.antitone (by have := positive_weight_of_ne_zero w hw hα; omega) (hdiff α)
  let r := restrictCoefficients F.squareLieSubalgebra.toSubmodule (pair p q) hcoeff
  have hr (α : σ →₀ ℕ) : (coefficients r α : L × L) = (coefficients p α, coefficients q α) := by
    rw [coefficients_restrictCoefficients, coefficients_pair]
  refine ⟨r, ?_, ?_, ?_⟩
  · apply (F.squareFiltration.adapted_iff_coefficients w r).mpr
    intro α
    rw [F.mem_squareFiltration_layer, hr, F.mem_squareLayer]
    exact ⟨(F.adapted_iff_coefficients w p).mp hp α,
      (F.adapted_iff_coefficients w q).mp hq α, hdiff α⟩
  · apply coefficients.injective
    ext α
    rw [coefficients_map]
    change (coefficients r α).val.1 = coefficients p α
    rw [hr]
  · apply coefficients.injective
    ext α
    rw [coefficients_map]
    change (coefficients r α).val.2 = coefficients q α
    rw [hr]

theorem exists_normalized_shift_square (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (a b : L) (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p)
    (hzero : coefficients (normalizedShiftLog s h a b p - p) 0 ∈ F.layer 2) :
    ∃ r : VectorPolynomial σ ℚ F.squareLieSubalgebra,
      F.squareFiltration.Adapted w r ∧
      VectorPolynomial.map F.squareFst.toLinearMap r = normalizedShiftLog s h a b p ∧
      VectorPolynomial.map F.squareSnd.toLinearMap r = p :=
  F.exists_square_polynomial w hw _ _ (F.normalizedShiftLog_adapted w hw h a b hp) hp
    (F.normalizedShiftLog_sub_coefficient_mem w hw h a b hp) hzero

theorem square_polynomial_quotient_adapted (F : NilpotentLieFiltration L (s + 1))
    (w : σ → ℕ) {r : VectorPolynomial σ ℚ F.squareLieSubalgebra}
    (hr : F.squareFiltration.Adapted w r) :
    F.squareFiltration.quotientTop.Adapted w
      (VectorPolynomial.map (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))).toLinearMap r) :=
  F.squareFiltration.adapted_quotientLie _ le_rfl w hr

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

abbrev PolynomialSymbol (w : σ → ℕ) :=
  F.adaptedLieSubalgebra w ⧸ F.shiftedAdaptedIdeal w

noncomputable def polynomialSymbolMap (w : σ → ℕ) :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.PolynomialSymbol w :=
  lieQuotientMap (F.shiftedAdaptedIdeal w)

theorem polynomialSymbolMap_surjective (w : σ → ℕ) :
    Function.Surjective (F.polynomialSymbolMap w) :=
  lieQuotientMap_surjective (F.shiftedAdaptedIdeal w)

theorem polynomialSymbolMap_eq_zero_iff (w : σ → ℕ) (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w p = 0 ↔
      ∀ α, coefficients (p : VectorPolynomial σ ℚ L) α ∈ F.layer (Finsupp.weight w α + 1) :=
  lieQuotientMap_eq_zero (F.shiftedAdaptedIdeal w) p

theorem polynomialSymbolMap_eq_iff (w : σ → ℕ) (p q : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w p = F.polynomialSymbolMap w q ↔
      ∀ α, coefficients ((p : VectorPolynomial σ ℚ L) - (q : VectorPolynomial σ ℚ L)) α ∈
        F.layer (Finsupp.weight w α + 1) := by
  rw [← sub_eq_zero, ← map_sub, F.polynomialSymbolMap_eq_zero_iff]
  rfl

theorem polynomialSymbolMap_lieBCH (w : σ → ℕ) (p q : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w (lieBCH s p q) =
      lieBCH s (F.polynomialSymbolMap w p) (F.polynomialSymbolMap w q) :=
  map_lieBCH (F.polynomialSymbolMap w) s p q

theorem polynomialSymbol_lowerCentralSeries_eq_bot (w : σ → ℕ) :
    LieModule.lowerCentralSeries ℚ (F.PolynomialSymbol w) (F.PolynomialSymbol w) s = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (F.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot
    (F.shiftedAdaptedIdeal w)

abbrev PolynomialSymbolGroup (w : σ → ℕ) :=
  NilpotentLieBCHGroup (F.PolynomialSymbol w) s (F.polynomialSymbol_lowerCentralSeries_eq_bot w)

noncomputable def polynomialSymbolHom (w : σ → ℕ) :
    (F.adaptedPolynomialFiltration w).Group →* F.PolynomialSymbolGroup w :=
  NilpotentLieBCHGroup.map (F.polynomialSymbolMap w)

@[simp] theorem polynomialSymbolHom_coord (w : σ → ℕ)
    (g : (F.adaptedPolynomialFiltration w).Group) :
    (F.polynomialSymbolHom w g).coord = F.polynomialSymbolMap w g.coord := rfl

theorem polynomialSymbolHom_surjective (w : σ → ℕ) :
    Function.Surjective (F.polynomialSymbolHom w) := by
  intro g
  obtain ⟨p, hp⟩ := F.polynomialSymbolMap_surjective w g.coord
  exact ⟨⟨p⟩, NilpotentLieBCHGroup.ext hp⟩

@[simp] theorem polynomialSymbolMap_constant (w : σ → ℕ) (a : L) :
    F.polynomialSymbolMap w (F.adaptedConstant w a) = 0 :=
  (lieQuotientMap_eq_zero (F.shiftedAdaptedIdeal w) _).mpr
    (F.adaptedConstant_mem_shiftedIdeal w a)

theorem polynomialSymbolMap_translate (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w
      ⟨translate h (p : VectorPolynomial σ ℚ L),
        (F.mem_adaptedSubmodule w _).mpr (F.adapted_translate w hw h
          ((F.mem_adaptedSubmodule w _).mp p.property))⟩ =
      F.polynomialSymbolMap w p := by
  apply (F.polynomialSymbolMap_eq_iff w _ p).mpr
  exact F.translate_sub_coefficient_mem w hw h ((F.mem_adaptedSubmodule w _).mp p.property)

theorem polynomialSymbolMap_normalizedShift (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (a b : L) (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w
      ⟨normalizedShiftLog s h a b (p : VectorPolynomial σ ℚ L),
        (F.mem_adaptedSubmodule w _).mpr (F.normalizedShiftLog_adapted w hw h a b
          ((F.mem_adaptedSubmodule w _).mp p.property))⟩ =
      F.polynomialSymbolMap w p := by
  apply (F.polynomialSymbolMap_eq_iff w _ p).mpr
  exact F.normalizedShiftLog_sub_coefficient_mem w hw h a b
    ((F.mem_adaptedSubmodule w _).mp p.property)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

theorem exponent_of_weight_le_one {σ : Type*} (α : σ →₀ ℕ)
    (hα : Finsupp.weight (fun _ : σ => 1) α ≤ 1) :
    α = 0 ∨ ∃ i, α = Finsupp.single i 1 := by
  by_cases hz : α = 0
  · exact Or.inl hz
  · right
    have hp := NilpotentLieFiltration.positive_weight_of_ne_zero (fun _ : σ => 1) (by simp) hz
    have he : Finsupp.weight (fun _ : σ => 1) α = 1 := by omega
    apply (Finsupp.sum_eq_one_iff α).mp
    simpa only [Finsupp.weight_apply, smul_eq_mul, mul_one] using he

theorem eq_affine_of_degreeLE_one {σ R V : Type*} [Fintype σ]
    [CommRing R] [AddCommGroup V] [Module R V]
    (p : VectorPolynomial σ R V) (hp : DegreeLE (fun _ : σ => 1) 1 p) :
    p = monomial 0 (coefficients p 0) +
      linearPolynomial (fun i => coefficients p (Finsupp.single i 1)) := by
  classical
  apply coefficients.injective
  ext α
  rw [map_add, Finsupp.add_apply, coefficients_monomial]
  by_cases hz : α = 0
  · subst α
    rw [Finsupp.single_eq_same, coefficients_linearPolynomial_zero, add_zero]
  · rw [Finsupp.single_eq_of_ne hz, zero_add]
    by_cases hα : Finsupp.weight (fun _ : σ => 1) α ≤ 1
    · obtain hzero | ⟨i, rfl⟩ := exponent_of_weight_le_one α hα
      · exact (hz hzero).elim
      · rw [coefficients_linearPolynomial_single]
    · rw [hp α (Nat.lt_of_not_ge hα)]
      symm
      apply coefficients_linearPolynomial_of_ne
      intro i hi
      apply hα
      rw [← hi]
      simp only [Finsupp.weight_single, one_smul, le_refl]

theorem eval₂_affine_of_degreeLE_one {σ R S V : Type*} [Fintype σ]
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    (p : VectorPolynomial σ R V) (hp : DegreeLE (fun _ : σ => 1) 1 p) (t : σ → S) :
    eval₂ t p = coefficients p 0 + ∑ i, t i • coefficients p (Finsupp.single i 1) := by
  conv_lhs => rw [eq_affine_of_degreeLE_one p hp]
  rw [map_add, eval₂_monomial, Finsupp.prod_zero_index, one_smul, eval₂_linearPolynomial]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedCoefficientMap (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.adaptedLieSubalgebra w →ₗ[ℚ] L :=
  (Finsupp.lapply α).comp
    (coefficients.toLinearMap.comp (F.adaptedLieSubalgebra w).incl.toLinearMap)

@[simp] theorem adaptedCoefficientMap_apply (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.adaptedLieSubalgebra w) :
    F.adaptedCoefficientMap w α p = coefficients (p : VectorPolynomial σ ℚ L) α := rfl

noncomputable def polynomialSymbolCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.PolynomialSymbol w →ₗ[ℚ] L ⧸ F.layer (Finsupp.weight w α + 1) :=
  (F.shiftedAdaptedIdeal w).toSubmodule.liftQ
    ((F.layer (Finsupp.weight w α + 1)).mkQ.comp (F.adaptedCoefficientMap w α)) (by
      intro p hp
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hp α))

@[simp] theorem polynomialSymbolCoefficient_map (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolCoefficient w α (F.polynomialSymbolMap w p) =
      (F.layer (Finsupp.weight w α + 1)).mkQ (coefficients (p : VectorPolynomial σ ℚ L) α) := rfl

theorem polynomialSymbolCoefficient_mem_layer_image (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : F.PolynomialSymbol w) :
    ∃ v ∈ F.layer (Finsupp.weight w α),
      (F.layer (Finsupp.weight w α + 1)).mkQ v = F.polynomialSymbolCoefficient w α x := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  exact ⟨coefficients (p : VectorPolynomial σ ℚ L) α, p.property α, rfl⟩

theorem polynomialSymbol_ext (w : σ → ℕ) (x y : F.PolynomialSymbol w)
    (h : ∀ α, F.polynomialSymbolCoefficient w α x = F.polynomialSymbolCoefficient w α y) :
    x = y := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  obtain ⟨q, rfl⟩ := F.polynomialSymbolMap_surjective w y
  apply (F.polynomialSymbolMap_eq_iff w p q).mpr
  intro α
  have he := h α
  rw [F.polynomialSymbolCoefficient_map, F.polynomialSymbolCoefficient_map] at he
  have hzero : (F.layer (Finsupp.weight w α + 1)).mkQ
      (coefficients (p : VectorPolynomial σ ℚ L) α - coefficients (q : VectorPolynomial σ ℚ L) α) = 0 := by
    rw [map_sub, he, sub_self]
  simpa only [map_sub, Finsupp.sub_apply] using (Submodule.Quotient.mk_eq_zero _).mp hzero

theorem polynomialSymbolCoefficient_eq_zero_of_weight_gt (w : σ → ℕ) (α : σ →₀ ℕ)
    (hα : s < Finsupp.weight w α) (x : F.PolynomialSymbol w) :
    F.polynomialSymbolCoefficient w α x = 0 := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.polynomialSymbolCoefficient_map]
  have hp := F.antitone (Nat.succ_le_of_lt hα) (p.property α)
  have hz : coefficients (p : VectorPolynomial σ ℚ L) α = 0 := by
    simpa only [F.terminal, Submodule.mem_bot] using hp
  rw [hz, map_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hlayers

theorem mem_layer_iff_basis_coordinates (j : ℕ) (v : L) :
    v ∈ F.layer j ↔ ∀ i, ¬ j ≤ ω i → b.repr v i = 0 := by
  rw [hlayers, basis_mem_span_image_iff]
  rfl

theorem adaptedSubmodule_eq_span_tensorBasis (w : σ → ℕ) :
    F.adaptedSubmodule w = Submodule.span ℚ
      (coefficientTensorBasis b '' {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 ≤ ω z.2}) := by
  ext p
  change (∀ α, coefficients p α ∈ F.layer (Finsupp.weight w α)) ↔ _
  rw [basis_mem_span_image_iff]
  simp_rw [F.mem_layer_iff_basis_coordinates b ω hlayers]
  constructor
  · intro h z hz
    rcases z with ⟨α, i⟩
    rw [coefficientTensorBasis_repr]
    exact h α i hz
  · intro h α i hi
    have hh := h (α, i) hi
    simpa only [coefficientTensorBasis_repr] using hh

noncomputable def adaptedMonomialBasis (w : σ → ℕ) :
    Basis {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2} ℚ (F.adaptedLieSubalgebra w) :=
  supportedSubmoduleBasis (coefficientTensorBasis b) (F.adaptedSubmodule w)
    {z | Finsupp.weight w z.1 ≤ ω z.2} (F.adaptedSubmodule_eq_span_tensorBasis b ω hlayers w)

@[simp] theorem adaptedMonomialBasis_coe (w : σ → ℕ)
    (z : {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2}) :
    (F.adaptedMonomialBasis b ω hlayers w z : VectorPolynomial σ ℚ L) =
      monomial z.val.1 (b z.val.2) := by
  exact (supportedSubmoduleBasis_coe (coefficientTensorBasis b) (F.adaptedSubmodule w)
    {z | Finsupp.weight w z.1 ≤ ω z.2}
    (F.adaptedSubmodule_eq_span_tensorBasis b ω hlayers w) z).trans
      (coefficientTensorBasis_apply b _ _)

theorem adaptedMonomialBasis_repr (w : σ → ℕ) (p : F.adaptedLieSubalgebra w)
    (z : {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2}) :
    (F.adaptedMonomialBasis b ω hlayers w).repr p z =
      b.repr (coefficients (p : VectorPolynomial σ ℚ L) z.val.1) z.val.2 := by
  exact (supportedSubmoduleBasis_repr (coefficientTensorBasis b) (F.adaptedSubmodule w)
    {z | Finsupp.weight w z.1 ≤ ω z.2}
    (F.adaptedSubmodule_eq_span_tensorBasis b ω hlayers w) p z).trans
      (coefficientTensorBasis_repr b _ _ _)

theorem shiftedAdaptedIdeal_eq_span_monomialBasis (w : σ → ℕ) :
    (F.shiftedAdaptedIdeal w).toSubmodule = Submodule.span ℚ
      (F.adaptedMonomialBasis b ω hlayers w ''
        {z | Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2}) := by
  ext p
  change (∀ α, coefficients (p : VectorPolynomial σ ℚ L) α ∈
    F.layer (Finsupp.weight w α + 1)) ↔ _
  rw [basis_mem_span_image_iff]
  simp_rw [F.mem_layer_iff_basis_coordinates b ω hlayers]
  constructor
  · intro h z hz
    rw [F.adaptedMonomialBasis_repr]
    exact h z.val.1 z.val.2 hz
  · intro h α i hi
    by_cases hdeg : Finsupp.weight w α ≤ ω i
    · have hz := h ⟨(α, i), hdeg⟩ hi
      simpa only [F.adaptedMonomialBasis_repr] using hz
    · exact (F.mem_layer_iff_basis_coordinates b ω hlayers _ _).mp (p.property α) i hdeg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedWeightedDilation (w : σ → ℕ) (r : ℚ) :
    F.adaptedLieSubalgebra w →ₗ⁅ℚ⁆ F.adaptedLieSubalgebra w :=
  { ((weightedDilation w r).comp (F.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
      (F.adaptedLieSubalgebra w).toSubmodule (by
        intro p α
        change coefficients (weightedDilation w r (p : VectorPolynomial σ ℚ L)) α ∈ _
        rw [coefficients_weightedDilation]
        exact (F.layer _).smul_mem _ (p.property α)) with
    map_lie' := by
      intro p q
      apply Subtype.ext
      exact weightedDilation_lie w r (p : VectorPolynomial σ ℚ L) (q : VectorPolynomial σ ℚ L) }

theorem adaptedWeightedDilation_mem_shiftedIdeal (w : σ → ℕ) (r : ℚ)
    {p : F.adaptedLieSubalgebra w} (hp : p ∈ F.shiftedAdaptedIdeal w) :
    F.adaptedWeightedDilation w r p ∈ F.shiftedAdaptedIdeal w := by
  intro α
  change coefficients (weightedDilation w r (p : VectorPolynomial σ ℚ L)) α ∈ _
  rw [coefficients_weightedDilation]
  exact (F.layer _).smul_mem _ (hp α)

noncomputable def polynomialSymbolDilation (w : σ → ℕ) (r : ℚ) :
    F.PolynomialSymbol w →ₗ⁅ℚ⁆ F.PolynomialSymbol w :=
  { toLinearMap := (F.shiftedAdaptedIdeal w).toSubmodule.liftQ
      ((F.polynomialSymbolMap w).toLinearMap.comp (F.adaptedWeightedDilation w r).toLinearMap) (by
        intro p hp
        exact (lieQuotientMap_eq_zero (F.shiftedAdaptedIdeal w) _).mpr
          (F.adaptedWeightedDilation_mem_shiftedIdeal w r hp))
    map_lie' := by
      intro x y
      obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
      obtain ⟨q, rfl⟩ := F.polynomialSymbolMap_surjective w y
      change F.polynomialSymbolMap w (F.adaptedWeightedDilation w r ⁅p, q⁆) =
        ⁅F.polynomialSymbolMap w (F.adaptedWeightedDilation w r p),
          F.polynomialSymbolMap w (F.adaptedWeightedDilation w r q)⁆
      rw [LieHom.map_lie, LieHom.map_lie] }

@[simp] theorem polynomialSymbolDilation_map (w : σ → ℕ) (r : ℚ)
    (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolDilation w r (F.polynomialSymbolMap w p) =
      F.polynomialSymbolMap w (F.adaptedWeightedDilation w r p) := rfl

theorem polynomialSymbolCoefficient_dilation (w : σ → ℕ) (r : ℚ)
    (α : σ →₀ ℕ) (x : F.PolynomialSymbol w) :
    F.polynomialSymbolCoefficient w α (F.polynomialSymbolDilation w r x) =
      r ^ Finsupp.weight w α • F.polynomialSymbolCoefficient w α x := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.polynomialSymbolDilation_map, F.polynomialSymbolCoefficient_map,
    F.polynomialSymbolCoefficient_map]
  change (F.layer (Finsupp.weight w α + 1)).mkQ
    (coefficients (weightedDilation w r (p : VectorPolynomial σ ℚ L)) α) = _
  rw [coefficients_weightedDilation, map_smul]

@[simp] theorem polynomialSymbolDilation_one (w : σ → ℕ) (x : F.PolynomialSymbol w) :
    F.polynomialSymbolDilation w 1 x = x := by
  apply F.polynomialSymbol_ext w
  intro α
  simp only [F.polynomialSymbolCoefficient_dilation, one_pow, one_smul]

theorem polynomialSymbolDilation_mul (w : σ → ℕ) (a b : ℚ) (x : F.PolynomialSymbol w) :
    F.polynomialSymbolDilation w (a * b) x =
      F.polynomialSymbolDilation w a (F.polynomialSymbolDilation w b x) := by
  apply F.polynomialSymbol_ext w
  intro α
  simp only [F.polynomialSymbolCoefficient_dilation, mul_pow, smul_smul]

theorem polynomialSymbolHom_dilation (w : σ → ℕ) (r : ℚ)
    (g : (F.adaptedPolynomialFiltration w).Group) :
    F.polynomialSymbolHom w (NilpotentLieBCHGroup.map (F.adaptedWeightedDilation w r) g) =
      NilpotentLieBCHGroup.map (F.polynomialSymbolDilation w r) (F.polynomialSymbolHom w g) := by
  apply NilpotentLieBCHGroup.ext
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem adaptedPolynomialFiltration_layer (w : σ → ℕ) (j : ℕ) :
    (F.adaptedPolynomialFiltration w).layer j = Submodule.span ℚ
      (F.adaptedMonomialBasis b ω hF w '' {z | j ≤ ω z.val.2}) := by
  ext p
  change (∀ α, coefficients (p : VectorPolynomial σ ℚ L) α ∈ F.layer j) ↔ _
  rw [basis_mem_span_image_iff]
  simp_rw [F.mem_layer_iff_basis_coordinates b ω hF]
  constructor
  · intro h z hz
    rw [F.adaptedMonomialBasis_repr]
    exact h z.val.1 z.val.2 hz
  · intro h α i hi
    by_cases hdeg : Finsupp.weight w α ≤ ω i
    · have hz := h ⟨(α, i), hdeg⟩ hi
      simpa only [F.adaptedMonomialBasis_repr] using hz
    · exact (F.mem_layer_iff_basis_coordinates b ω hF _ _).mp (p.property α) i hdeg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev SymbolBasisIndex (w : σ → ℕ) (ω : ι → ℕ) :=
  {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 = ω z.2}

def symbolSurvivorEquiv (w : σ → ℕ) (ω : ι → ℕ) :
    ↥({z : {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2} |
      Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2}ᶜ) ≃ SymbolBasisIndex w ω where
  toFun z := ⟨z.val.val, by
    have hle := z.val.property
    have hlt := z.property
    change ¬ Finsupp.weight w z.val.val.1 + 1 ≤ ω z.val.val.2 at hlt
    omega⟩
  invFun z := ⟨⟨z.val, z.property.le⟩, by
    change ¬ Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2
    have hz := z.property
    omega⟩
  left_inv z := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv z := by apply Subtype.ext; rfl

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def polynomialSymbolBasis (w : σ → ℕ) :
    Basis (SymbolBasisIndex w ω) ℚ (F.PolynomialSymbol w) :=
  (supportedQuotientBasis (F.adaptedMonomialBasis b ω hlayers w)
    (F.shiftedAdaptedIdeal w).toSubmodule
    {z | Finsupp.weight w z.val.1 + 1 ≤ ω z.val.2}
    (F.shiftedAdaptedIdeal_eq_span_monomialBasis b ω hlayers w)).reindex (symbolSurvivorEquiv w ω)

@[simp] theorem polynomialSymbolBasis_apply (w : σ → ℕ) (z : SymbolBasisIndex w ω) :
    F.polynomialSymbolBasis b ω hlayers w z =
      F.polynomialSymbolMap w (F.adaptedMonomialBasis b ω hlayers w ⟨z.val, z.property.le⟩) := by
  rw [polynomialSymbolBasis, Basis.reindex_apply, supportedQuotientBasis_apply]
  rfl

theorem polynomialSymbolBasis_repr_map (w : σ → ℕ) (p : F.adaptedLieSubalgebra w)
    (z : SymbolBasisIndex w ω) :
    (F.polynomialSymbolBasis b ω hlayers w).repr (F.polynomialSymbolMap w p) z =
      b.repr (coefficients (p : VectorPolynomial σ ℚ L) z.val.1) z.val.2 := by
  rw [polynomialSymbolBasis, Basis.repr_reindex_apply]
  change (supportedQuotientBasis _ _ _ _).repr
    ((F.shiftedAdaptedIdeal w).toSubmodule.mkQ p) _ = _
  rw [supportedQuotientBasis_repr_mk, F.adaptedMonomialBasis_repr]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem shiftedPolynomialIdeal_eq_span_monomialBasis (w : σ → ℕ) (k : ℕ) :
    (F.shiftedPolynomialIdeal w k).toSubmodule = Submodule.span ℚ
      (F.adaptedMonomialBasis b ω hF w ''
        {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}) := by
  ext p
  change (∀ α, coefficients (p : VectorPolynomial σ ℚ L) α ∈
    F.layer (Finsupp.weight w α + k)) ↔ _
  rw [basis_mem_span_image_iff]
  simp_rw [F.mem_layer_iff_basis_coordinates b ω hF]
  constructor
  · intro h z hz
    rw [F.adaptedMonomialBasis_repr]
    exact h z.val.1 z.val.2 hz
  · intro h α i hi
    by_cases hdeg : Finsupp.weight w α ≤ ω i
    · have hz := h ⟨(α, i), hdeg⟩ hi
      simpa only [F.adaptedMonomialBasis_repr] using hz
    · exact (F.mem_layer_iff_basis_coordinates b ω hF _ _).mp (p.property α) i hdeg

abbrev ShiftedMonomialIndex (w : σ → ℕ) (ω : ι → ℕ) (k : ℕ) :=
  {z : {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2} |
    Finsupp.weight w z.val.1 + k ≤ ω z.val.2}

noncomputable def shiftedMonomialBasis (w : σ → ℕ) (k : ℕ) :
    Basis (ShiftedMonomialIndex w ω k) ℚ (F.shiftedPolynomialIdeal w k) :=
  supportedSubmoduleBasis (F.adaptedMonomialBasis b ω hF w)
    (F.shiftedPolynomialIdeal w k).toSubmodule
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    (F.shiftedPolynomialIdeal_eq_span_monomialBasis b ω hF w k)

@[simp] theorem shiftedMonomialBasis_coe (w : σ → ℕ) (k : ℕ) (z : ShiftedMonomialIndex w ω k) :
    (F.shiftedMonomialBasis b ω hF w k z : F.adaptedLieSubalgebra w) =
      F.adaptedMonomialBasis b ω hF w z.val :=
  supportedSubmoduleBasis_coe (F.adaptedMonomialBasis b ω hF w)
    (F.shiftedPolynomialIdeal w k).toSubmodule
    {z | Finsupp.weight w z.val.1 + k ≤ ω z.val.2}
    (F.shiftedPolynomialIdeal_eq_span_monomialBasis b ω hF w k) z

theorem shiftedMonomialBasis_repr (w : σ → ℕ) (k : ℕ)
    (p : F.shiftedPolynomialIdeal w k) (z : ShiftedMonomialIndex w ω k) :
    (F.shiftedMonomialBasis b ω hF w k).repr p z =
      b.repr (coefficients (p.val : VectorPolynomial σ ℚ L) z.val.val.1) z.val.val.2 := by
  rw [shiftedMonomialBasis, supportedSubmoduleBasis_repr, F.adaptedMonomialBasis_repr]

theorem shiftedPolynomial_next_eq_span (w : σ → ℕ) (k : ℕ) :
    (F.shiftedPolynomialIdeal w (k + 1)).toSubmodule.comap
        (F.shiftedPolynomialIdeal w k).toSubmodule.subtype =
      Submodule.span ℚ (F.shiftedMonomialBasis b ω hF w k ''
        {z | Finsupp.weight w z.val.val.1 + (k + 1) ≤ ω z.val.val.2}) := by
  ext p
  change (∀ α, coefficients (p.val : VectorPolynomial σ ℚ L) α ∈
    F.layer (Finsupp.weight w α + (k + 1))) ↔ _
  rw [basis_mem_span_image_iff]
  simp_rw [F.mem_layer_iff_basis_coordinates b ω hF]
  constructor
  · intro h z hz
    rw [F.shiftedMonomialBasis_repr]
    exact h z.val.val.1 z.val.val.2 hz
  · intro h α i hi
    by_cases hdeg : Finsupp.weight w α + k ≤ ω i
    · have ha : Finsupp.weight w α ≤ ω i := (Nat.le_add_right _ _).trans hdeg
      have hz := h ⟨⟨(α, i), ha⟩, hdeg⟩ hi
      simpa only [F.shiftedMonomialBasis_repr] using hz
    · exact (F.mem_layer_iff_basis_coordinates b ω hF _ _).mp (p.property α) i hdeg

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledSurjectiveReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

theorem exists_sharp_normal_cover (e : Basis ι ℚ L) (Γ Λ₀ : Subgroup F.Group)
    (l m₀ : ℕ) (hl : 0 < l) (hm₀ : 0 < m₀)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (htarget : scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates e Λ₀) :
    ∃ Λ : Subgroup F.Group,
      Λ ≤ Λ₀ ∧ Λ ≤ Γ ∧ (Λ.subgroupOf Γ).Characteristic ∧ (Λ.subgroupOf Γ).Normal ∧
      (Λ.subgroupOf Γ).FiniteIndex ∧ Λ.relIndex Γ ≤ (l * m₀) ^ Fintype.card ι ∧
      scaledIntegerGrid ((l * m₀) * l) ⊆ bchSubgroupCoordinates e Λ ∧
      bchSubgroupCoordinates e Λ ⊆ denominatorGrid ((l * m₀) * l) := by
  let m := l * m₀
  obtain ⟨hfinite, hindex⟩ := F.subgroupPowerCover_index_le e Γ l hl houter m
    (Nat.mul_pos hl hm₀)
  exact ⟨subgroupPowerCover Γ m,
    subgroupPowerCover_le_of_grid e Γ Λ₀ l m₀ m houter htarget dvd_rfl,
    subgroupPowerCover_le Γ m, inferInstance, inferInstance, hfinite, hindex,
    subgroupPowerCover_grid e Γ l m hinner houter⟩

theorem exists_normal_cover_exp_quadratic (e : Basis ι ℚ L) (Γ Λ₀ : Subgroup F.Group)
    (l m₀ : ℕ) (hl : 0 < l) (hm₀ : 0 < m₀)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (htarget : scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates e Λ₀)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hlb : (l : ℝ) ≤ Real.exp p) (hm₀b : (m₀ : ℝ) ≤ Real.exp p) :
    ∃ Λ : Subgroup F.Group,
      Λ ≤ Λ₀ ∧ Λ ≤ Γ ∧ (Λ.subgroupOf Γ).Characteristic ∧ (Λ.subgroupOf Γ).Normal ∧
      (Λ.subgroupOf Γ).FiniteIndex ∧ (Λ.relIndex Γ : ℝ) ≤ Real.exp (2 * p ^ 2) ∧
      ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
        scaledIntegerGrid ℓ ⊆ bchSubgroupCoordinates e Λ ∧
        bchSubgroupCoordinates e Λ ⊆ denominatorGrid ℓ := by
  obtain ⟨Λ, hΛ₀, hΛ, hchar, hnormal, hfinite, hindex, hin, hout⟩ :=
    F.exists_sharp_normal_cover e Γ Λ₀ l m₀ hl hm₀ hinner houter htarget
  refine ⟨Λ, hΛ₀, hΛ, hchar, hnormal, hfinite, ?_, (l * m₀) * l,
    Nat.mul_pos (Nat.mul_pos hl hm₀) hl, powerCover_grid_allowance_le_exp l m₀ hp hlb hm₀b,
    hin, hout⟩
  exact (Nat.cast_le.mpr hindex).trans (powerCover_index_allowance_le_exp l m₀ _ hp hlb hm₀b hd)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_surjective_reconstruction_cover (F : NilpotentLieFiltration M s)
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (hφ : Function.Surjective φ)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (Δ : Subgroup F.Group)
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hΓin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (hΓout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hΔin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Δ)
    (hΔout : bchSubgroupCoordinates f Δ ⊆ denominatorGrid m)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (p : ℝ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p) (hn : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) (hmp : (m : ℝ) ≤ Real.exp p) :
    ∃ Λ : Subgroup F.Group, Λ ≤ Γ.map (NilpotentLieBCHGroup.map φ) ∧ Λ ≤ Δ ∧
      (Λ.subgroupOf Δ).Characteristic ∧ (Λ.subgroupOf Δ).Normal ∧ (Λ.subgroupOf Δ).FiniteIndex ∧
      (Λ.relIndex Δ : ℝ) ≤ Real.exp (2 * ((p + 2) ^ 9) ^ 2) ∧
      ∃ m' : ℕ, 0 < m' ∧ (m' : ℝ) ≤ Real.exp (((p + 2) ^ 9 + 2) ^ 2) ∧
        scaledIntegerGrid m' ⊆ bchSubgroupCoordinates f Λ ∧
        bchSubgroupCoordinates f Λ ⊆ denominatorGrid m' := by
  classical
  obtain ⟨N, hN, hNb, hNin, _⟩ := exists_bchSubgroup_map_grid_exp_bound e f φ hφ Γ hH hl
    (by intro i j; rw [LinearMap.toMatrix_apply]; exact hentries i j)
    hΓin hΓout hp hd hn hHp hlp
  have hpq : p ≤ (p + 2) ^ 9 := le_power_budget hp (by decide)
  have hexp := Real.exp_le_exp.mpr hpq
  exact F.exists_normal_cover_exp_quadratic f Δ (Γ.map (NilpotentLieBCHGroup.map φ)) m N hm hN
    hΔin hΔout hNin (by positivity) (hn.trans hpq) (hmp.trans hexp) hNb

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_controlled_surjective_reconstruction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι κ L M E : Type*} [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] [NormedAddCommGroup E]
      (F : NilpotentLieFiltration M s) (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (_hφ : Function.Surjective φ)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (Δ : Subgroup F.Group)
      (l m H : ℕ) (hl : 0 < l) (_hm : 0 < m) (_hH : 1 ≤ H)
      (_hΓin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hΓout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
      (_hΔin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Δ)
      (_hΔout : bchSubgroupCoordinates f Δ ⊆ denominatorGrid m),
      (∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) →
      (∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H) →
      ∀ (u : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL) ⧸
        Γ.map realificationHom) → E),
      (∀ k ∈ (realificationMap (hnil := hL) (hM := F.lowerCentralSeries_eq_bot) φ).ker, ∀ x,
        u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x)) →
      ∀ (ℓ B : ℝ≥0),
      (letI := realificationQuotientMetricSpace e Γ l hl hΓout; LipschitzWith ℓ u) →
      (∀ x, ‖u x‖ ≤ B) → ∀ (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      (ℓ : ℝ) ≤ Real.exp p → (B : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup F.Group, Λ ≤ Δ ∧
        Λ ≤ Γ.map (map (hM := F.lowerCentralSeries_eq_bot) φ) ∧
        (Λ.subgroupOf Δ).Characteristic ∧ (Λ.subgroupOf Δ).Normal ∧ (Λ.subgroupOf Δ).FiniteIndex ∧
        (Λ.relIndex Δ : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (m' : ℕ) (hm' : 0 < m') (hout : bchSubgroupCoordinates f Λ ⊆ denominatorGrid m'),
          (m' : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ scaledIntegerGrid m' ⊆ bchSubgroupCoordinates f Λ ∧
          letI := realificationQuotientMetricSpace f Λ m' hm' hout
          ∃ (v : (NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s
            (realification_lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot) ⧸
            Λ.map realificationHom) → E) (K : ℝ≥0),
            (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ LipschitzWith K v ∧ (∀ y, ‖v y‖ ≤ B) ∧
            ∀ x, v (QuotientGroup.mk (realificationMap (hnil := hL)
              (hM := F.lowerCentralSeries_eq_bot) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨N, hN, hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let C := N + 22
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro ι κ L M E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F hL e f φ hφ Γ Δ l m H hl hm hH
    hΓin hΓout hΔin hΔout hentries hstructure u hker ℓ B hu hub p hp hd hn hHp hlp hmp hℓp hBp
  obtain ⟨Λ, hcover, hΛ, hchar, hnormal, hfinite, hindex, m', hm', hmb, hmin, hmout⟩ :=
    F.exists_surjective_reconstruction_cover e f φ hφ Γ Δ l m H hl hm hH
      hΓin hΓout hΔin hΔout hentries p hp hd hn hHp hlp hmp
  have h22 : (p + 2) ^ 22 ≤ (p + C) ^ C := by
    have hC : (22 : ℝ) ≤ C := by exact_mod_cast (show 22 ≤ C by dsimp [C]; omega)
    apply (pow_le_pow_left₀ (by linarith) (show p + 2 ≤ p + C by linarith) 22).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hidx : 2 * ((p + 2) ^ 9) ^ 2 ≤ (p + C) ^ C := by
    apply le_trans _ h22
    calc
      2 * ((p + 2) ^ 9) ^ 2 ≤ (p + 2) * (p + 2) ^ 18 := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p + 2) ^ 19 := by ring
      _ ≤ (p + 2) ^ 22 := pow_le_pow_right₀ (by linarith) (by decide)
  have hgrid : ((p + 2) ^ 9 + 2) ^ 2 ≤ (p + C) ^ C :=
    (shifted_power_budget_le hp 9 2).trans h22
  refine ⟨Λ, hΛ, hcover, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hidx), m', hm', hmout,
    hmb.trans (Real.exp_le_exp.mpr hgrid), hmin, ?_⟩
  let := realificationQuotientMetricSpace f Λ m' hm' hmout
  obtain ⟨v, hv, hLip, hbound⟩ := exists_lipschitz_realification_reconstruction e f φ hφ Γ Λ hcover
    l m' H hl hm' hH hΓout hmout hentries hstructure u hker ℓ B hu hub
  refine ⟨v, rationalReconstructionLipschitzBound s (Fintype.card ι) (Fintype.card κ) H ℓ B,
    ?_, hLip, hbound, hv⟩
  apply (hcost _ _ _ ℓ B p hp hd hn hHp hℓp hBp).trans
  exact Real.exp_le_exp.mpr (shifted_power_self_mono hp (by omega : 1 ≤ N) (by dsimp [C]; omega))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankHorizontalSymbol
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial
open scoped BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def rankLayerCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.adaptedLieSubalgebra w →ₗ[ℚ] F.layer (Finsupp.weight w α) 1 :=
  (F.associatedDegree.adaptedCoefficientMap w α).codRestrict (F.layer (Finsupp.weight w α) 1) (by
    intro p
    rw [← F.rank_zero_eq_one]
    exact p.property α)

@[simp] theorem rankLayerCoefficient_coe (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.associatedDegree.adaptedLieSubalgebra w) :
    (F.rankLayerCoefficient w α p : L) = coefficients p.val α := rfl

noncomputable def higherHorizontalCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.adaptedLieSubalgebra w →ₗ[ℚ] F.HigherHorizontal (Finsupp.weight w α) :=
  (F.higherHorizontalMk (Finsupp.weight w α)).comp (F.rankLayerCoefficient w α)

theorem bracket_coefficient_mem_rank_two (w : σ → ℕ)
    (p q : F.associatedDegree.adaptedLieSubalgebra w) (α : σ →₀ ℕ) :
    coefficients ⁅p.val, q.val⁆ α ∈ F.layer (Finsupp.weight w α) 2 := by
  classical
  have hmono (β : σ →₀ ℕ) (x : L) (hx : x ∈ F.layer (Finsupp.weight w β) 2) :
      coefficients (monomial (R := ℚ) β x) α ∈ F.layer (Finsupp.weight w α) 2 := by
    by_cases hβα : β = α
    · subst β
      simpa using hx
    · simp [hβα]
  rw [← sum_monomial_coefficients p.val, ← sum_monomial_coefficients q.val]
  simp only [Finsupp.sum]
  rw [sum_lie_sum (coefficients p.val).support (coefficients q.val).support
    (fun β => monomial (R := ℚ) β (coefficients p.val β))
    (fun γ => monomial (R := ℚ) γ (coefficients q.val γ))]
  simp only [map_sum, Finsupp.finsetSum_apply]
  apply Submodule.sum_mem
  intro β _
  apply Submodule.sum_mem
  intro γ _
  rw [lie_monomial]
  apply hmono
  rw [map_add]
  exact F.lie_mem (F.rankLayerCoefficient w β p).property (F.rankLayerCoefficient w γ q).property

theorem higherHorizontalCoefficient_lie (w : σ → ℕ) (α : σ →₀ ℕ)
    (p q : F.associatedDegree.adaptedLieSubalgebra w) :
    F.higherHorizontalCoefficient w α ⁅p, q⁆ = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact F.bracket_coefficient_mem_rank_two w p q α

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def higherHorizontalSymbolCoefficient (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.PolynomialSymbol w →ₗ[ℚ] F.HigherHorizontal (Finsupp.weight w α) :=
  (F.associatedDegree.shiftedAdaptedIdeal w).toSubmodule.liftQ
    (F.higherHorizontalCoefficient w α) (by
      intro p hp
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact F.lex_antitone (Or.inl (Nat.lt_succ_self (Finsupp.weight w α))) (hp α))

@[simp] theorem higherHorizontalSymbolCoefficient_map (w : σ → ℕ) (α : σ →₀ ℕ)
    (p : F.associatedDegree.adaptedLieSubalgebra w) :
    F.higherHorizontalSymbolCoefficient w α (F.associatedDegree.polynomialSymbolMap w p) =
      F.higherHorizontalCoefficient w α p := rfl

theorem higherHorizontalSymbolCoefficient_lie (w : σ → ℕ) (α : σ →₀ ℕ)
    (p q : F.associatedDegree.PolynomialSymbol w) :
    F.higherHorizontalSymbolCoefficient w α ⁅p, q⁆ = 0 := by
  obtain ⟨p, rfl⟩ := F.associatedDegree.polynomialSymbolMap_surjective w p
  obtain ⟨q, rfl⟩ := F.associatedDegree.polynomialSymbolMap_surjective w q
  rw [← LieHom.map_lie, F.higherHorizontalSymbolCoefficient_map]
  exact F.higherHorizontalCoefficient_lie w α p q

theorem higherHorizontalCoefficient_translate (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (h : σ → ℚ) (α : σ →₀ ℕ) (p : F.associatedDegree.adaptedLieSubalgebra w) :
    F.higherHorizontalCoefficient w α
      ⟨translate h p.val, (F.associatedDegree.mem_adaptedSubmodule w _).mpr
        (F.associatedDegree.adapted_translate w hw h
          ((F.associatedDegree.mem_adaptedSubmodule w _).mp p.property))⟩ =
      F.higherHorizontalCoefficient w α p := by
  apply (F.higherHorizontalMk_eq _ _ _).mpr
  have hnext := F.associatedDegree.translate_sub_coefficient_mem w hw h
    ((F.associatedDegree.mem_adaptedSubmodule w _).mp p.property) α
  have hrank := F.lex_antitone (i := 2) (j := 0)
    (Or.inl (Nat.lt_succ_self (Finsupp.weight w α))) hnext
  simpa only [rankLayerCoefficient_coe, map_sub, Finsupp.sub_apply] using hrank

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ImageDefiningMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix TensorProduct

theorem ker_id_sub_comp_eq_range {R V W : Type*} [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (φ : V →ₗ[R] W) (σ : W →ₗ[R] V) (hσ : (φ.comp σ).comp φ = φ) :
    LinearMap.ker (LinearMap.id - φ.comp σ) = LinearMap.range φ := by
  ext y
  change y - φ (σ y) = 0 ↔ ∃ x, φ x = y
  constructor
  · intro h
    exact ⟨σ y, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨x, rfl⟩
    exact sub_eq_zero.mpr (DFunLike.congr_fun hσ x).symm

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem baseChange_matrix_apply [DecidableEq ι] [DecidableEq κ]
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (P : L →ₗ[ℚ] M) (x : ℝ ⊗[ℚ] L) :
    (fun i j => (LinearMap.toMatrix e f P i j : ℝ)) *ᵥ (e.baseChange ℝ).equivFun x =
      (f.baseChange ℝ).equivFun (P.baseChange ℝ x) := by
  have heq : (fun i j => (LinearMap.toMatrix e f P i j : ℝ)) =
      LinearMap.toMatrix (e.baseChange ℝ) (f.baseChange ℝ) (P.baseChange ℝ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, linearMap_baseChange_basis]
  rw [heq]
  simpa only [Basis.equivFun_apply] using
    LinearMap.toMatrix_mulVec_repr (e.baseChange ℝ) (f.baseChange ℝ) (P.baseChange ℝ) x

open NilpotentLieBCHGroup

variable {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem realificationMap_mem_range_iff (φ : L →ₗ⁅ℚ⁆ M)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s (realification_lowerCentralSeries_eq_bot hM)) :
    g ∈ (realificationMap (hnil := hL) (hM := hM) φ).range ↔
      g.coord ∈ LinearMap.range (φ.toLinearMap.baseChange ℝ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.coord, congrArg NilpotentLieBCHGroup.coord hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x⟩, ext hx⟩

theorem exists_realified_image_defining_matrix (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) {H : ℕ} (hH : 1 ≤ H)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) :
    ∃ Q : Matrix κ κ ℚ,
      (∀ i j, RationalHeightLE (Q i j)
        (2 * ((Fintype.card ι + 1) * (H * rationalKernelHeight (Fintype.card κ) H) ^ Fintype.card ι))) ∧
      ∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] M) s (realification_lowerCentralSeries_eq_bot hM),
        g ∈ (realificationMap (hnil := hL) (hM := hM) φ).range ↔
          (fun i j => (Q i j : ℝ)) *ᵥ (f.baseChange ℝ).equivFun g.coord = 0 := by
  classical
  obtain ⟨σ, hσ, hσH⟩ := exists_bounded_linear_image_section e f φ.toLinearMap hH hentries
  let P : M →ₗ[ℚ] M := LinearMap.id - φ.toLinearMap.comp σ
  let Q := LinearMap.toMatrix f f P
  have hQ : Q = 1 - LinearMap.toMatrix e f φ.toLinearMap * LinearMap.toMatrix f e σ := by
    dsimp [Q, P]
    rw [map_sub, LinearMap.toMatrix_id, LinearMap.toMatrix_comp f e f]
  refine ⟨Q, ?_, ?_⟩
  · intro i j
    have hI : RationalHeightLE ((1 : Matrix κ κ ℚ) i j) 1 := by
      by_cases hij : i = j
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
    have hprod := rationalHeightLE_matrix_mul (LinearMap.toMatrix e f φ.toLinearMap)
      (LinearMap.toMatrix f e σ)
      (fun i j => by rw [LinearMap.toMatrix_apply]; exact hentries i j)
      (fun i j => by rw [LinearMap.toMatrix_apply]; exact hσH i j) i j
    rw [hQ]
    simpa only [Matrix.sub_apply, mul_one] using hI.sub hprod
  · intro g
    have hσR := linearMap_baseChange_image_section φ.toLinearMap σ hσ
    have hker := ker_id_sub_comp_eq_range (φ.toLinearMap.baseChange ℝ) (σ.baseChange ℝ) hσR
    have hPR : P.baseChange ℝ = LinearMap.id - (φ.toLinearMap.baseChange ℝ).comp (σ.baseChange ℝ) := by
      simp only [P, LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp]
    rw [realificationMap_mem_range_iff, ← hker, ← hPR]
    change P.baseChange ℝ g.coord = 0 ↔ _
    rw [show (fun i j => (Q i j : ℝ)) *ᵥ (f.baseChange ℝ).equivFun g.coord =
      (f.baseChange ℝ).equivFun (P.baseChange ℝ g.coord) from baseChange_matrix_apply f f P g.coord]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      apply (f.baseChange ℝ).equivFun.injective
      simpa only [map_zero] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ImageLatticeSubgroup
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix TensorProduct

theorem matrix_mulVec_fine_grid {ι κ : Type*} [Fintype ι] [Fintype κ]
    (S : Matrix ι κ ℚ) (l : ℕ) :
    scaledIntegerGrid (l * matrixDenominator S) ⊆ S.mulVec ⁻¹' scaledIntegerGrid l := by
  classical
  rintro y ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := integralVector_denominator_mulVec S (fun j => (z j : ℚ)) ⟨z, fun _ => rfl⟩
  refine ⟨w, ?_⟩
  rw [Matrix.mulVec_smul]
  ext i
  have hi := hw i
  change (matrixDenominator S : ℚ) * (S *ᵥ fun j => (z j : ℚ)) i = (w i : ℚ) at hi
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  rw [mul_assoc, hi]

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem real_image_lattice_lift [DecidableEq ι] [DecidableEq κ]
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (σ : M →ₗ[ℚ] L)
    (hσ : (φ.toLinearMap.comp σ).comp φ.toLinearMap = φ.toLinearMap)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM)) (l B : ℕ)
    (hΓ : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (hΛ : bchSubgroupCoordinates f Λ ⊆ scaledIntegerGrid B)
    (hdiv : l * matrixDenominator (LinearMap.toMatrix f e σ) ∣ B) :
    Λ.map realificationHom ⊓ (realificationMap (hnil := hL) (hM := hM) φ).range ≤
      (Γ.map realificationHom).map (realificationMap (hnil := hL) (hM := hM) φ) := by
  rintro g ⟨hg, himage⟩
  obtain ⟨γ, hγ, rfl⟩ := hg
  obtain ⟨x, hx⟩ := himage
  have hxcoord := congrArg NilpotentLieBCHGroup.coord hx
  change φ.toLinearMap.baseChange ℝ x.coord = (1 : ℝ) ⊗ₜ[ℚ] γ.coord at hxcoord
  have hsection := DFunLike.congr_fun (linearMap_baseChange_image_section φ.toLinearMap σ hσ) x.coord
  change φ.toLinearMap.baseChange ℝ (σ.baseChange ℝ (φ.toLinearMap.baseChange ℝ x.coord)) =
    φ.toLinearMap.baseChange ℝ x.coord at hsection
  rw [hxcoord] at hsection
  have hpre : φ (σ γ.coord) = γ.coord := by
    apply rationalLieInclusion_injective f
    change (1 : ℝ) ⊗ₜ[ℚ] φ (σ γ.coord) = (1 : ℝ) ⊗ₜ[ℚ] γ.coord
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at hsection
    exact hsection
  let a : NilpotentLieBCHGroup L s hL := ⟨σ γ.coord⟩
  have ha : a ∈ Γ := by
    apply (bchSubgroupCoordinates_repr e Γ a).mp
    apply hΓ
    have hy := scaledIntegerGrid_subset_of_dvd hdiv
      (hΛ ((bchSubgroupCoordinates_repr f Λ γ).mpr hγ))
    have hs := matrix_mulVec_fine_grid (LinearMap.toMatrix f e σ) l hy
    change LinearMap.toMatrix f e σ *ᵥ f.equivFun γ.coord ∈ scaledIntegerGrid l at hs
    rw [basisMatrix_mulVec, LinearEquiv.symm_apply_apply] at hs
    exact hs
  refine ⟨realificationHom a, ⟨a, ha, rfl⟩, ?_⟩
  rw [realificationMap_realificationHom]
  apply congrArg realificationHom
  exact ext hpre

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι κ L M : Type*} [Fintype ι] [Fintype κ]
  [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}

theorem exists_image_lattice_subgroup (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (Γ : Subgroup (NilpotentLieBCHGroup L s hL))
    (Δ : Subgroup (NilpotentLieBCHGroup M s hM))
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hΓ : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (hΔ : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Δ)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H) :
    ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup M s hM)),
      0 < B ∧ m ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card κ ^ 3) *
        (m * (l * rationalKernelHeight (Fintype.card κ) H ^ (Fintype.card ι * Fintype.card κ))) ∧
      Λ ≤ Δ ∧ bchSubgroupCoordinates f Λ = scaledIntegerGrid B ∧
      Λ.map realificationHom ⊓ (realificationMap (hnil := hL) (hM := hM) φ).range ≤
        (Γ.map realificationHom).map (realificationMap (hnil := hL) (hM := hM) φ) := by
  classical
  obtain ⟨σ, hσ, hσH⟩ := exists_bounded_linear_image_section e f φ.toLinearMap hH hentries
  let D := matrixDenominator (LinearMap.toMatrix f e σ)
  have hD : 0 < D := matrixDenominator_pos _
  have hDb : D ≤ rationalKernelHeight (Fintype.card κ) H ^ (Fintype.card ι * Fintype.card κ) := by
    apply matrixDenominator_le
    intro i j
    rw [LinearMap.toMatrix_apply]
    exact hσH i j
  let q := m * (l * D)
  have hq : 0 < q := Nat.mul_pos hm (Nat.mul_pos hl hD)
  have hΔq : scaledIntegerGrid q ⊆ bchSubgroupCoordinates f Δ :=
    (scaledIntegerGrid_subset_of_dvd (dvd_mul_right m (l * D))).trans hΔ
  obtain ⟨B, Λ, hB, hqB, hBb, hΛ, hgrid⟩ := exists_integral_grid_subgroup f hM Δ q hq hc hΔq
  refine ⟨B, Λ, hB, (dvd_mul_right m (l * D)).trans hqB, ?_, hΛ, hgrid, ?_⟩
  · exact hBb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (Nat.mul_le_mul_left l hDb)))
  · apply real_image_lattice_lift e f φ σ hσ Γ Λ l B hΓ
    · exact hgrid.le
    · exact (dvd_mul_left (l * D) m).trans hqB

namespace NilpotentLieFiltration

theorem exists_image_lattice_cover (F : NilpotentLieFiltration M s)
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hL)) (Δ : Subgroup F.Group)
    (l m H : ℕ) (hl : 0 < l) (hm : 0 < m) (hH : 1 ≤ H)
    (hΓ : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (hΔin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates f Δ)
    (hΔout : bchSubgroupCoordinates f Δ ⊆ denominatorGrid m)
    (hentries : ∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants f i j k) H) :
    ∃ (B : ℕ) (Λ : Subgroup F.Group),
      0 < B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (Fintype.card κ ^ 3) *
        (m * (l * rationalKernelHeight (Fintype.card κ) H ^ (Fintype.card ι * Fintype.card κ))) ∧
      Λ ≤ Δ ∧ (Λ.subgroupOf Δ).Characteristic ∧ (Λ.subgroupOf Δ).Normal ∧
      (Λ.subgroupOf Δ).FiniteIndex ∧ Λ.relIndex Δ ≤ (m * B) ^ Fintype.card κ ∧
      scaledIntegerGrid ((m * B) * m) ⊆ bchSubgroupCoordinates f Λ ∧
      bchSubgroupCoordinates f Λ ⊆ denominatorGrid ((m * B) * m) ∧
      Λ.map realificationHom ⊓
        (realificationMap (hnil := hL) (hM := F.lowerCentralSeries_eq_bot) φ).range ≤
        (Γ.map realificationHom).map
          (realificationMap (hnil := hL) (hM := F.lowerCentralSeries_eq_bot) φ) := by
  obtain ⟨B, Λ₀, hB, _, hBb, _, hgrid, hlift⟩ := exists_image_lattice_subgroup e f φ Γ Δ
    l m H hl hm hH hΓ hΔin hentries hc
  obtain ⟨Λ, hΛ₀, hΛ, hchar, hnormal, hfinite, hindex, hin, hout⟩ :=
    F.exists_sharp_normal_cover f Δ Λ₀ m B hm hB hΔin hΔout hgrid.ge
  refine ⟨B, Λ, hB, hBb, hΛ, hchar, hnormal, hfinite, hindex, hin, hout, ?_⟩
  exact le_trans (inf_le_inf_right _ (Subgroup.map_mono hΛ₀)) hlift

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RationalBCHProducts
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realification_grid_mul (e : Basis ι ℚ L) (l m : ℕ) (hl : 0 < l)
    (hmul : ∀ a b : NilpotentLieBCHGroup L s hnil,
      e.equivFun a.coord ∈ denominatorGrid l → e.equivFun b.coord ∈ denominatorGrid l →
      e.equivFun (a * b).coord ∈ denominatorGrid m)
    (a b : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (ha : (e.baseChange ℝ).equivFun a.coord ∈ realDenominatorGrid l)
    (hb : (e.baseChange ℝ).equivFun b.coord ∈ realDenominatorGrid l) :
    (e.baseChange ℝ).equivFun (a * b).coord ∈ realDenominatorGrid m := by
  obtain ⟨aq, haq, heqa⟩ := (realification_grid_iff (hnil := hnil) e l hl a).mp ha
  obtain ⟨bq, hbq, heqb⟩ := (realification_grid_iff (hnil := hnil) e l hl b).mp hb
  rw [← heqa, ← heqb, ← map_mul, realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
  exact hmul aq bq haq hbq

theorem realification_grid_inv (e : Basis ι ℚ L) (l m : ℕ) (hl : 0 < l)
    (hinv : ∀ a : NilpotentLieBCHGroup L s hnil,
      e.equivFun a.coord ∈ denominatorGrid l → e.equivFun (a⁻¹).coord ∈ denominatorGrid m)
    (a : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (ha : (e.baseChange ℝ).equivFun a.coord ∈ realDenominatorGrid l) :
    (e.baseChange ℝ).equivFun (a⁻¹).coord ∈ realDenominatorGrid m := by
  obtain ⟨aq, haq, heqa⟩ := (realification_grid_iff (hnil := hnil) e l hl a).mp ha
  rw [← heqa, ← map_inv, realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
  exact hinv aq haq

end Erdos3.NilpotentLieBCHGroup

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_real_bch_rational_closure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ a b : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil),
          (e.baseChange ℝ).equivFun a.coord ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun b.coord ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (a * b).coord ∈ realDenominatorGrid m) ∧
        (∀ a : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil),
          (e.baseChange ℝ).equivFun a.coord ∈ realDenominatorGrid l →
          (e.baseChange ℝ).equivFun (a⁻¹).coord ∈ realDenominatorGrid m) := by
  obtain ⟨C, hC, hbound⟩ := exists_bch_rational_closure s
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hnil hp hd hH hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hmul⟩ := hbound e H p hp hd hH hc l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_, ?_⟩
  · exact NilpotentLieBCHGroup.realification_grid_mul (hnil := hnil) e l m hl
      (fun a b ha hb => hmul a.coord b.coord ha hb)
  · apply NilpotentLieBCHGroup.realification_grid_inv (hnil := hnil) e l m hl
    intro a ha
    change e.equivFun (-a.coord) ∈ denominatorGrid m
    rw [map_neg]
    exact denominatorGrid_subset_of_dvd hlm (denominatorGrid_neg l ha)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realDenominatorGrid_zero {ι : Type*} (l : ℕ) :
    (0 : ι → ℝ) ∈ realDenominatorGrid l := by
  exact ⟨0, by ext i; simp⟩

theorem realDenominatorGrid_subset_of_dvd {ι : Type*} {l m : ℕ} (hl : 0 < l) (hlm : l ∣ m) :
    (realDenominatorGrid l : Set (ι → ℝ)) ⊆ realDenominatorGrid m := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := realDenominatorGrid_exists_rational l hl x hx
  exact (real_cast_mem_denominatorGrid_iff m y).mpr (denominatorGrid_subset_of_dvd hlm hy)

theorem exists_real_bch_rational_product_bound (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (lieStructureConstants e i j z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ rs : List (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)),
          rs.length ≤ k →
          (∀ r ∈ rs, (e.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid l) →
          (e.baseChange ℝ).equivFun rs.prod.coord ∈ realDenominatorGrid m := by
  induction k with
  | zero =>
    refine ⟨2, by omega, ?_⟩
    intro ι L _ _ _ e H p hnil hp hd hH hc l hl hlp
    refine ⟨l, hl, hlp.trans (Real.exp_le_exp.mpr (le_power_budget hp (by omega))), dvd_refl l, ?_⟩
    intro rs hlen hrs
    have hrs0 : rs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst rs
    simpa only [List.prod_nil, NilpotentLieBCHGroup.coord_one, map_zero] using
      (realDenominatorGrid_zero (ι := ι) l)
  | succ k ih =>
    obtain ⟨K, hK, hprod⟩ := ih
    obtain ⟨J, _, hmul⟩ := exists_real_bch_rational_closure s
    let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C K) ^ K + Polynomial.C J) ^ J
    obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
    refine ⟨C, hC, ?_⟩
    intro ι L _ _ _ e H p hnil hp hd hH hc l hl hlp
    obtain ⟨m₁, hm₁, hm₁p, hlm₁, hprod₁⟩ := hprod e H p hnil hp hd hH hc l hl hlp
    let q : ℝ := (p + K) ^ K
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hpq : p ≤ q := by
      apply (show p ≤ p + K from le_add_of_nonneg_right (Nat.cast_nonneg K)).trans
      have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
      simpa only [pow_one] using pow_le_pow_right₀
        (show (1 : ℝ) ≤ p + K by linarith) (show 1 ≤ K by omega)
    obtain ⟨m₂, hm₂, hm₂p, hm₁m₂, hmul₂, _⟩ := hmul e H q hnil hq (hd.trans hpq)
      (hH.trans (Real.exp_le_exp.mpr hpq)) hc m₁ hm₁ hm₁p
    have hpoly : (q + J) ^ J ≤ (p + C) ^ C := by
      simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
    refine ⟨m₂, hm₂, hm₂p.trans (Real.exp_le_exp.mpr hpoly), hlm₁.trans hm₁m₂, ?_⟩
    intro rs hlen hrs
    cases rs with
    | nil =>
      simpa only [List.prod_nil, NilpotentLieBCHGroup.coord_one, map_zero] using
        (realDenominatorGrid_zero (ι := ι) m₂)
    | cons r rs =>
      rw [List.prod_cons]
      apply hmul₂
      · exact realDenominatorGrid_subset_of_dvd hl hlm₁ (hrs r (List.mem_cons_self))
      · apply hprod₁ rs (Nat.le_of_succ_le_succ hlen)
        exact fun x hx => hrs x (List.mem_cons_of_mem r hx)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

theorem exists_bch_rational_product_bound (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (H : ℕ) (p : ℝ)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (lieStructureConstants e i j z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ rs : List (NilpotentLieBCHGroup L s hnil), rs.length ≤ k →
          (∀ r ∈ rs, e.equivFun r.coord ∈ denominatorGrid l) →
          e.equivFun rs.prod.coord ∈ denominatorGrid m := by
  have hrealExists := exists_real_bch_rational_product_bound s k
  obtain ⟨C, hC, hreal⟩ := hrealExists
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e H p hnil hp hd hH hc l hl hlp
  have hproductsExists := hreal e H p hnil hp hd hH hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hproducts⟩ := hproductsExists
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro rs hlen hrs
  have hinputs : ∀ r ∈ rs.map (realificationHom (hnil := hnil)),
      (e.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid l := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
    exact hrs q hq
  have hout := hproducts (rs.map (realificationHom (hnil := hnil)))
    (by simpa only [List.length_map] using hlen) hinputs
  rw [← map_list_prod, realificationHom_coordinates, real_cast_mem_denominatorGrid_iff] at hout
  exact hout

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RankPolynomialFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hlayers

theorem adaptedBasis_weight_pos (i : ι) : 0 < ω i := by
  by_contra hi
  have hb : b i ∈ F.layer 1 := by rw [F.one_eq_top]; trivial
  have hz := (F.mem_layer_iff_basis_coordinates b ω hlayers 1 (b i)).mp hb i (by omega)
  simp at hz

theorem adaptedBasis_weight_le_step (i : ι) : ω i ≤ s := by
  by_contra hi
  have hb : b i ∈ F.layer (s + 1) := by
    rw [hlayers]
    exact Submodule.subset_span ⟨i, (show s + 1 ≤ ω i by omega), rfl⟩
  rw [F.terminal, Submodule.mem_bot] at hb
  exact b.ne_zero i hb

theorem polynomialSymbolBasis_bracket [DecidableEq σ] (w : σ → ℕ) (u v z : SymbolBasisIndex w ω) :
    (F.polynomialSymbolBasis b ω hlayers w).repr
      ⁅F.polynomialSymbolBasis b ω hlayers w u, F.polynomialSymbolBasis b ω hlayers w v⁆ z =
      if u.val.1 + v.val.1 = z.val.1 then b.repr ⁅b u.val.2, b v.val.2⁆ z.val.2 else 0 := by
  classical
  let lift (x : SymbolBasisIndex w ω) : F.adaptedLieSubalgebra w :=
    F.adaptedMonomialBasis b ω hlayers w ⟨x.val, x.property.le⟩
  have hlift (x : SymbolBasisIndex w ω) :
      (lift x : VectorPolynomial σ ℚ L) = monomial x.val.1 (b x.val.2) :=
    F.adaptedMonomialBasis_coe b ω hlayers w _
  have hbracket : (⁅lift u, lift v⁆ : F.adaptedLieSubalgebra w).val =
      monomial (u.val.1 + v.val.1) ⁅b u.val.2, b v.val.2⁆ := by
    change ⁅(lift u : VectorPolynomial σ ℚ L), (lift v : VectorPolynomial σ ℚ L)⁆ = _
    rw [hlift, hlift, lie_monomial]
  rw [F.polynomialSymbolBasis_apply b ω hlayers w u,
    F.polynomialSymbolBasis_apply b ω hlayers w v, ← LieHom.map_lie,
    F.polynomialSymbolBasis_repr_map]
  change b.repr (coefficients ((⁅lift u, lift v⁆ : F.adaptedLieSubalgebra w) :
    VectorPolynomial σ ℚ L) z.val.1) z.val.2 = _
  rw [hbracket, coefficients_monomial]
  by_cases h : u.val.1 + v.val.1 = z.val.1 <;> simp [h]

theorem polynomialSymbolBasis_bracket_height (w : σ → ℕ) {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H)
    (u v z : SymbolBasisIndex w ω) :
    RationalHeightLE ((F.polynomialSymbolBasis b ω hlayers w).repr
      ⁅F.polynomialSymbolBasis b ω hlayers w u, F.polynomialSymbolBasis b ω hlayers w v⁆ z) H := by
  classical
  rw [F.polynomialSymbolBasis_bracket]
  split_ifs
  · exact hb _ _ _
  · exact rationalHeightLE_zero hH

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped BigOperators

variable {σ ι : Type*} (w : σ → ℕ) (ω : ι → ℕ) (s : ℕ)
  (hw : ∀ i, 0 < w i) (hω : ∀ i, ω i ≤ s)

include hw hω

theorem symbolBasisIndex_degree_le (z : SymbolBasisIndex w ω) :
    z.val.1.sum (fun _ n => n) ≤ s := by
  apply le_trans ?_ (z.property.le.trans (hω z.val.2))
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_right _ (hw i))

noncomputable def symbolBasisCode (z : SymbolBasisIndex w ω) :
    (Σ n : Fin (s + 1), Fin n.val → σ) × ι :=
  (⟨⟨z.val.1.toMultiset.toList.length, by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Nat.lt_succ_of_le (symbolBasisIndex_degree_le w ω s hw hω z)⟩,
    z.val.1.toMultiset.toList.get⟩, z.val.2)

theorem symbolBasisCode_injective : Function.Injective (symbolBasisCode w ω s hw hω) := by
  classical
  intro z u h
  have hi := congrArg (fun t : (Σ n : Fin (s + 1), Fin n.val → σ) × ι => t.2) h
  change z.val.2 = u.val.2 at hi
  have hl := congrArg (fun t : (Σ n : Fin (s + 1), Fin n.val → σ) × ι => List.ofFn t.1.2) h
  change List.ofFn z.val.1.toMultiset.toList.get = List.ofFn u.val.1.toMultiset.toList.get at hl
  rw [List.ofFn_get, List.ofFn_get] at hl
  have hm := congrArg (fun t : List σ => (t : Multiset σ)) hl
  rw [Multiset.coe_toList, Multiset.coe_toList] at hm
  apply Subtype.ext
  apply Prod.ext _ hi
  ext i
  have hh := congrArg (fun t : Multiset σ => t.count i) hm
  simpa only [Finsupp.count_toMultiset] using hh

variable [Fintype σ] [Fintype ι]

theorem symbolBasisIndex_finite : Finite (SymbolBasisIndex w ω) :=
  Finite.of_injective (symbolBasisCode w ω s hw hω) (symbolBasisCode_injective w ω s hw hω)

@[instance_reducible] noncomputable def symbolBasisIndexFintype : Fintype (SymbolBasisIndex w ω) := by
  let : Finite (SymbolBasisIndex w ω) := symbolBasisIndex_finite w ω s hw hω
  exact Fintype.ofFinite _

theorem symbolBasisIndex_card_le [Fintype (SymbolBasisIndex w ω)] :
    Fintype.card (SymbolBasisIndex w ω) ≤ Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  have hc := Fintype.card_le_of_injective (symbolBasisCode w ω s hw hω)
    (symbolBasisCode_injective w ω s hw hω)
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hc
  apply hc.trans
  calc
    (∑ n : Fin (s + 1), Fintype.card σ ^ n.val) * Fintype.card ι ≤
        (∑ _ : Fin (s + 1), (Fintype.card σ + 1) ^ s) * Fintype.card ι := by
      apply Nat.mul_le_mul_right
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp; ring

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hlayers

omit hω in
theorem polynomialSymbol_finiteDimensional : FiniteDimensional ℚ (F.PolynomialSymbol w) := by
  let : Fintype (SymbolBasisIndex w ω) := symbolBasisIndexFintype w ω s hw
    (F.adaptedBasis_weight_le_step b ω hlayers)
  exact (F.polynomialSymbolBasis b ω hlayers w).finiteDimensional_of_finite

omit hω in
theorem polynomialSymbol_finrank_le :
    finrank ℚ (F.PolynomialSymbol w) ≤ Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  let : Fintype (SymbolBasisIndex w ω) := symbolBasisIndexFintype w ω s hw
    (F.adaptedBasis_weight_le_step b ω hlayers)
  rw [finrank_eq_card_basis (F.polynomialSymbolBasis b ω hlayers w)]
  exact symbolBasisIndex_card_le w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def polynomialSymbolFiltration (w : σ → ℕ) :
    NilpotentLieFiltration (F.PolynomialSymbol w) s :=
  (F.adaptedPolynomialFiltration w).quotientLie (F.shiftedAdaptedIdeal w) (by
    rw [(F.adaptedPolynomialFiltration w).terminal]
    exact bot_le)

theorem polynomialSymbolFiltration_layer (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (j : ℕ) :
    (F.polynomialSymbolFiltration w).layer j =
      Submodule.span ℚ (F.polynomialSymbolBasis b ω hlayers w ''
        {z : SymbolBasisIndex w ω | j ≤ ω z.val.2}) := by
  apply le_antisymm
  · rintro x ⟨p, hp, rfl⟩
    rw [basis_mem_span_image_iff]
    intro z hz
    change (F.polynomialSymbolBasis b ω hlayers w).repr (F.polynomialSymbolMap w p) z = 0
    rw [F.polynomialSymbolBasis_repr_map]
    exact (F.mem_layer_iff_basis_coordinates b ω hlayers j _).mp (hp z.val.1) z.val.2 hz
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    let p := F.adaptedMonomialBasis b ω hlayers w ⟨z.val, z.property.le⟩
    refine ⟨p, ?_, ?_⟩
    · change (p : VectorPolynomial σ ℚ L) ∈ F.polynomialLayer j
      change (F.adaptedMonomialBasis b ω hlayers w ⟨z.val, z.property.le⟩ :
        VectorPolynomial σ ℚ L) ∈ F.polynomialLayer j
      rw [F.adaptedMonomialBasis_coe]
      apply F.monomial_mem_polynomialLayer
      rw [hlayers]
      exact Submodule.subset_span ⟨z.val.2, hz, rfl⟩
    · exact (F.polynomialSymbolBasis_apply b ω hlayers w z).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

abbrev AdaptedBasisIndex {σ ι : Type*} (w : σ → ℕ) (ω : ι → ℕ) :=
  {z : (σ →₀ ℕ) × ι // Finsupp.weight w z.1 ≤ ω z.2}

section Structure

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem adaptedMonomialBasis_bracket [DecidableEq σ] (u v z : AdaptedBasisIndex w ω) :
    (F.adaptedMonomialBasis b ω hlayers w).repr
      ⁅F.adaptedMonomialBasis b ω hlayers w u, F.adaptedMonomialBasis b ω hlayers w v⁆ z =
      if u.val.1 + v.val.1 = z.val.1 then b.repr ⁅b u.val.2, b v.val.2⁆ z.val.2 else 0 := by
  classical
  rw [F.adaptedMonomialBasis_repr]
  change b.repr (coefficients
    ⁅(F.adaptedMonomialBasis b ω hlayers w u : VectorPolynomial σ ℚ L),
      (F.adaptedMonomialBasis b ω hlayers w v : VectorPolynomial σ ℚ L)⁆ z.val.1) z.val.2 = _
  rw [F.adaptedMonomialBasis_coe, F.adaptedMonomialBasis_coe, lie_monomial, coefficients_monomial]
  by_cases h : u.val.1 + v.val.1 = z.val.1
  · simp only [h, Finsupp.single_eq_same, ite_true]
  · simp only [Finsupp.single_eq_of_ne (Ne.symm h), map_zero, Finsupp.zero_apply, h, ite_false]

theorem adaptedMonomialBasis_bracket_height {H : ℕ} (hH : 1 ≤ H)
    (hb : ∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) :
    ∀ i j k, RationalHeightLE ((F.adaptedMonomialBasis b ω hlayers w).repr
      ⁅F.adaptedMonomialBasis b ω hlayers w i, F.adaptedMonomialBasis b ω hlayers w j⁆ k) H := by
  classical
  intro i j k
  rw [F.adaptedMonomialBasis_bracket]
  split_ifs
  · exact hb _ _ _
  · exact rationalHeightLE_zero hH

end Structure

section Dimension

variable {σ ι : Type*} (w : σ → ℕ) (ω : ι → ℕ) (s : ℕ)
  (hw : ∀ i, 0 < w i) (hω : ∀ i, ω i ≤ s)

include hw hω

theorem adaptedBasisIndex_degree_le (z : AdaptedBasisIndex w ω) :
    z.val.1.sum (fun _ n => n) ≤ s := by
  apply le_trans ?_ (z.property.trans (hω z.val.2))
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_right _ (hw i))

noncomputable def adaptedBasisCode (z : AdaptedBasisIndex w ω) :
    (Σ n : Fin (s + 1), Fin n.val → σ) × ι :=
  (⟨⟨z.val.1.toMultiset.toList.length, by
      rw [Multiset.length_toList, Finsupp.card_toMultiset]
      exact Nat.lt_succ_of_le (adaptedBasisIndex_degree_le w ω s hw hω z)⟩,
    z.val.1.toMultiset.toList.get⟩, z.val.2)

theorem adaptedBasisCode_injective : Function.Injective (adaptedBasisCode w ω s hw hω) := by
  classical
  intro z u h
  have hi := congrArg (fun t : (Σ n : Fin (s + 1), Fin n.val → σ) × ι => t.2) h
  change z.val.2 = u.val.2 at hi
  have hl := congrArg (fun t : (Σ n : Fin (s + 1), Fin n.val → σ) × ι => List.ofFn t.1.2) h
  change List.ofFn z.val.1.toMultiset.toList.get = List.ofFn u.val.1.toMultiset.toList.get at hl
  rw [List.ofFn_get, List.ofFn_get] at hl
  have hm := congrArg (fun t : List σ => (t : Multiset σ)) hl
  rw [Multiset.coe_toList, Multiset.coe_toList] at hm
  apply Subtype.ext
  apply Prod.ext _ hi
  ext i
  have hh := congrArg (fun t : Multiset σ => t.count i) hm
  simpa only [Finsupp.count_toMultiset] using hh

variable [Fintype σ] [Fintype ι]

theorem adaptedBasisIndex_finite : Finite (AdaptedBasisIndex w ω) :=
  Finite.of_injective (adaptedBasisCode w ω s hw hω) (adaptedBasisCode_injective w ω s hw hω)

@[instance_reducible] noncomputable def adaptedBasisIndexFintype : Fintype (AdaptedBasisIndex w ω) := by
  let : Finite (AdaptedBasisIndex w ω) := adaptedBasisIndex_finite w ω s hw hω
  exact Fintype.ofFinite _

theorem adaptedBasisIndex_card_le [Fintype (AdaptedBasisIndex w ω)] :
    Fintype.card (AdaptedBasisIndex w ω) ≤ Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  have hc := Fintype.card_le_of_injective (adaptedBasisCode w ω s hw hω)
    (adaptedBasisCode_injective w ω s hw hω)
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin] at hc
  apply hc.trans
  calc
    (∑ n : Fin (s + 1), Fintype.card σ ^ n.val) * Fintype.card ι ≤
        (∑ _ : Fin (s + 1), (Fintype.card σ + 1) ^ s) * Fintype.card ι := by
      apply Nat.mul_le_mul_right
      apply Finset.sum_le_sum
      intro n _
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ n.isLt))
    _ = _ := by simp; ring

end Dimension
end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem symbol_dimension_bound_le_power (s d m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) :
    ((d * (s + 1) * (m + 1) ^ s : ℕ) : ℝ) ≤ (p + (s + 2)) ^ (s + 2) := by
  push_cast
  have ht : 0 ≤ p + ((s : ℝ) + 2) := by positivity
  calc
    (d : ℝ) * ((s : ℝ) + 1) * ((m : ℝ) + 1) ^ s ≤
        (p + ((s : ℝ) + 2)) * (p + ((s : ℝ) + 2)) * (p + ((s : ℝ) + 2)) ^ s := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) (by linarith) s) (by positivity)
        (mul_nonneg ht ht)
      exact mul_le_mul (by linarith) (by linarith) (by positivity) ht
    _ = (p + ((s : ℝ) + 2)) ^ (s + 2) := by ring

theorem exists_symbol_bch_coordinate_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∃ P : SymbolBasisIndex w ω → MvPolynomial (Fin 2 × SymbolBasisIndex w ω) ℚ,
        (∀ (a b' : F.PolynomialSymbol w) k,
          MvPolynomial.aeval (fun xi : Fin 2 × SymbolBasisIndex w ω =>
            (F.polynomialSymbolBasis b ω hlayers w).repr (![a, b'] xi.1) xi.2) (P k) =
              (F.polynomialSymbolBasis b ω hlayers w).repr (lieBCH s a b') k) ∧
        (∀ k, (P k).totalDegree ≤ s) ∧
        ∀ k α, (((P k).coeff α).num.natAbs : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          (((P k).coeff α).den : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨c, _, hc⟩ := exists_bchCoordinateHeight_exp_budget s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.polynomialSymbolBasis b ω hlayers w
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q := by
    exact (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hstruct : ∀ i j k, RationalHeightLE (lieStructureConstants B i j k) H :=
    F.polynomialSymbolBasis_bracket_height b ω hlayers w hH hb
  have hcost := hc (Fintype.card (SymbolBasisIndex w ω)) H q hq hdim
    (hHp.trans (Real.exp_le_exp.mpr hpq))
  have hpoly : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  have hheight := hcost.trans (Real.exp_le_exp.mpr hpoly)
  refine ⟨bchCoordinatePolynomial (lieStructureConstants B) s,
    bchCoordinatePolynomial_eval B s, bchCoordinatePolynomial_totalDegree _ s, ?_⟩
  intro k α
  have h := bchCoordinatePolynomial_height (lieStructureConstants B) hstruct s k α
  exact ⟨(Nat.cast_le.mpr h.1).trans hheight, (Nat.cast_le.mpr h.2).trans hheight⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def polynomialOrbitCoordinates (w : σ → ℕ) :
    F.PolynomialOrbit w ≃* (F.adaptedPolynomialFiltration w).Group where
  toFun g := ⟨⟨g.log, g.property⟩⟩
  invFun g := ⟨⟨g.coord.val⟩, g.coord.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := by
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    exact (map_lieBCH (F.adaptedLieSubalgebra w).incl s
      (⟨g.log, g.property⟩ : F.adaptedLieSubalgebra w)
      (⟨h.log, h.property⟩ : F.adaptedLieSubalgebra w)).symm

@[simp] theorem polynomialOrbitCoordinates_log (w : σ → ℕ) (g : F.PolynomialOrbit w) :
    ((F.polynomialOrbitCoordinates w g).coord : VectorPolynomial σ ℚ L) = g.log := rfl

@[simp] theorem polynomialOrbitCoordinates_symm_log (w : σ → ℕ)
    (g : (F.adaptedPolynomialFiltration w).Group) :
    (F.polynomialOrbitCoordinates w |>.symm g).log = g.coord.val := rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def rankCoefficientOrbitHom (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.PolynomialOrbit w →* Multiplicative (F.HigherHorizontal (Finsupp.weight w α)) where
  toFun g := Multiplicative.ofAdd (F.higherHorizontalCoefficient w α
    (F.associatedDegree.polynomialOrbitCoordinates w g).coord)
  map_one' := by
    change Multiplicative.ofAdd (F.higherHorizontalCoefficient w α 0) = 1
    rw [map_zero]
    rfl
  map_mul' g h := by
    change Multiplicative.ofAdd (F.higherHorizontalCoefficient w α
      (F.associatedDegree.polynomialOrbitCoordinates w (g * h)).coord) =
      Multiplicative.ofAdd (F.higherHorizontalCoefficient w α
        (F.associatedDegree.polynomialOrbitCoordinates w g).coord +
        F.higherHorizontalCoefficient w α (F.associatedDegree.polynomialOrbitCoordinates w h).coord)
    rw [map_mul]
    exact congrArg Multiplicative.ofAdd (linearMap_lieBCH_eq_add
      (F.higherHorizontalCoefficient w α) (F.higherHorizontalCoefficient_lie w α) hs _ _)

theorem rankCoefficientOrbitHom_eq_iff (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (g h : F.associatedDegree.PolynomialOrbit w) :
    F.rankCoefficientOrbitHom hs w α g = F.rankCoefficientOrbitHom hs w α h ↔
      coefficients g.log α - coefficients h.log α ∈ F.layer (Finsupp.weight w α) 2 :=
  F.higherHorizontalMk_eq _ _ _

theorem rankCoefficientOrbitHom_eq_one_iff (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.PolynomialOrbit w) :
    F.rankCoefficientOrbitHom hs w α g = 1 ↔
      coefficients g.log α ∈ F.layer (Finsupp.weight w α) 2 := by
  have h := F.rankCoefficientOrbitHom_eq_iff hs w α g 1
  simpa only [map_one, show (1 : F.associatedDegree.PolynomialOrbit w).log = 0 from rfl,
    map_zero, Finsupp.zero_apply, sub_zero] using h

theorem polynomialOrbit_mul_coefficient_sub_mem_rank_two
    (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (g h : F.associatedDegree.PolynomialOrbit w) :
    coefficients (g * h).log α - (coefficients g.log α + coefficients h.log α) ∈
      F.layer (Finsupp.weight w α) 2 := by
  let q := F.associatedDegree.polynomialOrbitCoordinates w
  have hmap := congrArg Multiplicative.toAdd (map_mul (F.rankCoefficientOrbitHom hs w α) g h)
  change F.higherHorizontalMk (Finsupp.weight w α) (F.rankLayerCoefficient w α (q (g * h)).coord) =
    F.higherHorizontalMk (Finsupp.weight w α) (F.rankLayerCoefficient w α (q g).coord) +
      F.higherHorizontalMk (Finsupp.weight w α) (F.rankLayerCoefficient w α (q h).coord) at hmap
  rw [← map_add] at hmap
  exact (F.higherHorizontalMk_eq _ _ _).mp hmap

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open VectorPolynomial

theorem exists_polynomialOrbit_factorization_rank_two
    {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
    (F : DegreeRankLieFiltration L s r) (hs : 1 ≤ s) (w : σ → ℕ)
    (α : ι → σ →₀ ℕ) (g E A U Q : F.associatedDegree.PolynomialOrbit w)
    (hg : F.associatedDegree.polynomialOrbitEval w 0 g = 1)
    (hE : F.associatedDegree.polynomialOrbitEval w 0 E = 1)
    (hA : F.associatedDegree.polynomialOrbitEval w 0 A = 1)
    (hU : F.associatedDegree.polynomialOrbitEval w 0 U = 1)
    (hQ : F.associatedDegree.polynomialOrbitEval w 0 Q = 1)
    (hcoeff : ∀ i, coefficients g.log (α i) -
      (coefficients E.log (α i) + coefficients A.log (α i) +
        coefficients U.log (α i) + coefficients Q.log (α i)) ∈
          F.layer (Finsupp.weight w (α i)) 2) :
    ∃ K : F.associatedDegree.PolynomialOrbit w,
      F.associatedDegree.polynomialOrbitEval w 0 K = 1 ∧ E * A * K * U * Q = g ∧
      ∀ i, coefficients K.log (α i) ∈ F.layer (Finsupp.weight w (α i)) 2 := by
  let K := A⁻¹ * E⁻¹ * g * Q⁻¹ * U⁻¹
  have hhom (i : ι) :
      F.rankCoefficientOrbitHom hs w (α i) g =
        F.rankCoefficientOrbitHom hs w (α i) E * F.rankCoefficientOrbitHom hs w (α i) A *
          F.rankCoefficientOrbitHom hs w (α i) U * F.rankCoefficientOrbitHom hs w (α i) Q := by
    let z (v : F.associatedDegree.PolynomialOrbit w) :=
      F.rankLayerCoefficient w (α i) (F.associatedDegree.polynomialOrbitCoordinates w v).coord
    change F.higherHorizontalMk _ (z g) =
      F.higherHorizontalMk _ (z E) + F.higherHorizontalMk _ (z A) +
        F.higherHorizontalMk _ (z U) + F.higherHorizontalMk _ (z Q)
    rw [← map_add, ← map_add, ← map_add]
    exact (F.higherHorizontalMk_eq _ _ _).mpr (hcoeff i)
  refine ⟨K, ?_, ?_, ?_⟩
  · simp only [K, map_mul, map_inv, hg, hE, hA, hU, hQ, inv_one, one_mul]
  · dsimp only [K]
    group
  · intro i
    apply (F.rankCoefficientOrbitHom_eq_one_iff hs w (α i) K).mp
    simp only [K, map_mul, map_inv]
    rw [hhom i]
    group

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ImageRepresentatives
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]

omit [Fintype ι] in
theorem basis_repr_height_one (e : Basis ι ℚ L) (i j : ι) :
    RationalHeightLE (e.repr (e i) j) 1 := by
  classical
  simp only [Basis.repr_self, Finsupp.single_apply]
  split_ifs
  · exact rationalHeightLE_one (by omega)
  · exact rationalHeightLE_zero (by omega)

theorem lie_basis_bracket_height (e : Basis ι ℚ L) {H K : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : L) (hv : ∀ j, RationalHeightLE (e.repr v j) K) (i k : ι) :
    RationalHeightLE (e.repr ⁅e i, v⁆ k)
      ((Fintype.card ι ^ 2 + 1) * (H * K) ^ (Fintype.card ι ^ 2)) := by
  classical
  rw [lie_coordinate_formula]
  have h := rationalHeightLE_sum
    (fun ab : ι × ι => lieStructureConstants e ab.1 ab.2 k * e.repr (e i) ab.1 * e.repr v ab.2)
    (fun ab => ((hc ab.1 ab.2 k).mul (basis_repr_height_one e i ab.1)).mul (hv ab.2))
  simpa only [Fintype.card_prod, ← pow_two, mul_one] using h

theorem span_basis_brackets_layer (e : Basis ι ℚ L) (v : κ → L) (n : ℕ)
    (hv : Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule) :
    Submodule.span ℚ (Set.range (fun ij : ι × κ => ⁅e ij.1, v ij.2⁆)) =
      (LieModule.lowerCentralSeries ℚ L L (n + 1)).toSubmodule := by
  classical
  rw [LieModule.lowerCentralSeries_succ]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    apply LieSubmodule.lie_mem_lie (by simp)
    change v j ∈ (LieModule.lowerCentralSeries ℚ L L n).toSubmodule
    rw [← hv]
    exact Submodule.subset_span ⟨j, rfl⟩
  · rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, y, hy, rfl⟩
    have hy' : y ∈ Submodule.span ℚ (Set.range v) := hv.symm ▸ hy
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy'
    rw [← e.sum_repr x, ← ht]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(j, i), rfl⟩

omit [Fintype κ] in
theorem exists_small_bounded_spanning_family (e : Basis ι ℚ L) (P : Submodule ℚ L)
    (v : κ → L) (hspan : Submodule.span ℚ (Set.range v) = P) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (e.repr (v i) j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ w : Fin r → L,
      Submodule.span ℚ (Set.range w) = P ∧
      ∀ i j, RationalHeightLE (e.repr (w i) j) H := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan] at hex
  obtain ⟨w, hw, hwspan, _⟩ := hex
  refine ⟨finrank ℚ P, ?_, w, hwspan, ?_⟩
  · simpa only [Module.finrank_eq_card_basis e] using P.finrank_le
  · intro i j
    obtain ⟨a, ha⟩ := hw i
    rw [← ha]
    exact hv a j

theorem exists_bounded_layer_spanning (e : Basis ι ℚ L) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ v : Fin r → L,
      Submodule.span ℚ (Set.range v) = (LieModule.lowerCentralSeries ℚ L L n).toSubmodule ∧
      ∀ i j, RationalHeightLE (e.repr (v i) j) (lieCoordinateHeight (Fintype.card ι) H n) := by
  induction n with
  | zero =>
    apply exists_small_bounded_spanning_family e _ e
    · simp [e.span_eq]
    · intro i j
      exact (basis_repr_height_one e i j).mono (lieCoordinateHeight_pos _ _ _)
  | succ n ih =>
    obtain ⟨r, _, v, hvspan, hv⟩ := ih
    apply exists_small_bounded_spanning_family e _ (fun ij : ι × Fin r => ⁅e ij.1, v ij.2⁆)
    · exact span_basis_brackets_layer e v n hvspan
    · intro ij k
      exact (lie_basis_bracket_height e hc (v ij.2) (hv ij.2) ij.1 k).mono
        (lieCoordinateHeight_step _ _ _)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

def layerRoundingBound (d H l n : ℕ) : ℕ :=
  d * l * lieCoordinateHeight d H n ^ (d * d + 1)

theorem layerRoundingBound_mono_layer (d H l : ℕ) : Monotone (layerRoundingBound d H l) := by
  intro m n hmn
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lieCoordinateHeight_mono_length d H hmn) _)

theorem layerRoundingBound_le_exp (d H l n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    (layerRoundingBound d H l n : ℝ) ≤ Real.exp ((p + 2) ^ (3 * n + 5)) := by
  let t := p + 2
  let a := 3 * n + 2
  have ht : 2 ≤ t := by dsimp [t]; linarith
  have hK := lieCoordinateHeight_le_exp d H n hp hd hH
  have hdim : ((d * d + 1 : ℕ) : ℝ) ≤ t ^ 2 := by
    push_cast
    dsimp [t]
    nlinarith [mul_self_le_mul_self (Nat.cast_nonneg d) hd]
  have hpow : (lieCoordinateHeight d H n : ℝ) ^ (d * d + 1) ≤
      Real.exp (t ^ (a + 2)) := by
    calc
      _ ≤ (Real.exp (t ^ a)) ^ (d * d + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hK _
      _ = Real.exp (((d * d + 1 : ℕ) : ℝ) * t ^ a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (t ^ 2 * t ^ a) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdim (by positivity))
      _ = _ := by rw [← pow_add]; congr 2; omega
  have hdp : (d : ℝ) ≤ Real.exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  have hpA : p ≤ t ^ a := le_power_budget hp (by dsimp [a]; omega)
  have htwo : (2 : ℝ) ≤ t ^ 2 := by nlinarith
  have hp2 : 2 * p ≤ t ^ (a + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ t ^ a)]
  unfold layerRoundingBound
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp p * Real.exp (t ^ (a + 2)) :=
      mul_le_mul (mul_le_mul hdp hl (by positivity) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = Real.exp (2 * p + t ^ (a + 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (t ^ (a + 3)) := by
      apply Real.exp_le_exp.mpr
      rw [show a + 3 = (a + 2) + 1 by omega, pow_succ t (a + 2)]
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ t ^ (a + 2))]
    _ = _ := by rfl

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]

local notation "E" => ℝ ⊗[ℚ] L
local notation "G" => NilpotentLieBCHGroup E s (realification_lowerCentralSeries_eq_bot hnil)

theorem exists_bounded_realification_layer_reduction (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    ∃ K : Set G, IsCompact K ∧
      (∀ r ∈ K, ∀ i, |(e.baseChange ℝ).repr r.coord i| ≤
        layerRoundingBound (Fintype.card ι) H l n) ∧
      ∀ g : G, g.coord ∈ LieModule.lowerCentralSeries ℚ E E n →
        ∃ r ∈ K, ∃ w ∈ Γ.map NilpotentLieBCHGroup.realificationHom,
          (r⁻¹ * g * w⁻¹).coord ∈ LieModule.lowerCentralSeries ℚ E E (n + 1) := by
  obtain ⟨r, hr, v, hspan, hv⟩ := exists_bounded_layer_spanning e hc n
  let B := lieCoordinateHeight (Fintype.card ι) H n
  let m := rationalSpanGridStep e v l
  have hB : 1 ≤ B := lieCoordinateHeight_pos _ _ _
  have hm : m ≤ l * B ^ (Fintype.card ι * Fintype.card ι) := by
    apply (rationalSpanGridStep_le e v l (fun i j => hv j i)).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right hB
    simpa only [Fintype.card_fin] using Nat.mul_le_mul_left (Fintype.card ι) hr
  have hsize : r * m * B ≤ layerRoundingBound (Fintype.card ι) H l n := by
    calc
      _ ≤ Fintype.card ι * (l * B ^ (Fintype.card ι * Fintype.card ι)) * B :=
        Nat.mul_le_mul_right B (Nat.mul_le_mul hr hm)
      _ = _ := by simp [layerRoundingBound, pow_succ, mul_assoc, B]
  refine ⟨(fun x : E => (⟨x⟩ : G)) ''
    boundedSpanCell (fun j => rationalLieInclusion (v j)) (m : ℝ),
    (isCompact_boundedSpanCell _ _).image NilpotentLieBCHGroup.continuous_mk, ?_,
    realification_layer_reduction_in_cell e Γ l hl hinner n v hspan⟩
  rintro _ ⟨x, hx, rfl⟩ i
  have hcoord : ∀ j k, |(e.baseChange ℝ).repr (rationalLieInclusion (v j)) k| ≤ (B : ℝ) := by
    intro j k
    rw [rationalLieInclusion_coordinates]
    exact (hv j k).abs_real_le
  have hb := boundedSpanCell_coordinate_bound (e.baseChange ℝ) _
    (Nat.cast_nonneg m) hcoord hx i
  apply hb.trans
  simpa only [Fintype.card_fin, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hsize

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]

local notation "E" => ℝ ⊗[ℚ] L
local notation "G" => NilpotentLieBCHGroup E s (realification_lowerCentralSeries_eq_bot hnil)

theorem exists_bounded_realification_factors (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∀ g : G, ∃ rs : List G, rs.length = s ∧
      (∀ r ∈ rs, ∀ i, |(e.baseChange ℝ).repr r.coord i| ≤
        layerRoundingBound (Fintype.card ι) H l s) ∧
      ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = rs.prod * γ := by
  let J : ℕ → Subgroup G := fun n => NilpotentLieBCHGroup.subgroup
    (show LieIdeal ℚ E from LieModule.lowerCentralSeries ℚ E E n).toLieSubalgebra
  have hzero : J 0 = ⊤ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ E E 0) ↔ g ∈ (⊤ : Subgroup G)
    simp
  have hterminal : J s = ⊥ := by
    ext g
    change (g.coord ∈ LieModule.lowerCentralSeries ℚ E E s) ↔ g = 1
    rw [realification_lowerCentralSeries_eq_bot hnil, LieSubmodule.mem_bot]
    exact ⟨fun h => NilpotentLieBCHGroup.ext h, fun h => congrArg NilpotentLieBCHGroup.coord h⟩
  apply exists_representative_factors_of_reductions
    (Γ.map NilpotentLieBCHGroup.realificationHom) J s _ hzero hterminal
  intro i hi g hg
  obtain ⟨K, _, hbound, hreduce⟩ := exists_bounded_realification_layer_reduction e Γ l hl hinner hc i
  obtain ⟨r, hr, w, hw, hrem⟩ := hreduce g hg
  refine ⟨r, ?_, w, hw, hrem⟩
  intro k
  exact (hbound r hr k).trans (Nat.cast_le.mpr (layerRoundingBound_mono_layer _ _ _ hi.le))

end Erdos3

end

section

namespace Erdos3

open Module

def lieTreeHeight (d H n : ℕ) : ℕ := (d ^ 2 + H + 2) ^ ((3 * d ^ 2 + 3) ^ n)

theorem lieTreeHeight_ge_input (d H n : ℕ) : H ≤ lieTreeHeight d H n := by
  unfold lieTreeHeight
  have hE : 1 ≤ (3 * d ^ 2 + 3) ^ n := Nat.one_le_pow _ _ (by omega)
  calc
    H ≤ d ^ 2 + H + 2 := by omega
    _ = (d ^ 2 + H + 2) ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hE

theorem lieTreeHeight_mono (d H : ℕ) : Monotone (lieTreeHeight d H) := by
  intro i j hij
  unfold lieTreeHeight
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij)

theorem lieTreeHeight_step (d H n : ℕ) :
    (d ^ 2 + 1) * (H * lieTreeHeight d H n * lieTreeHeight d H n) ^ (d ^ 2) ≤
      lieTreeHeight d H (n + 1) := by
  let A := d ^ 2 + H + 2
  let N := d ^ 2
  let E := (3 * N + 3) ^ n
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hH : H ≤ A := by dsimp [A]; omega
  have hN : N + 1 ≤ A := by dsimp [A, N]; omega
  have hE : 1 ≤ E := Nat.one_le_pow _ _ (by dsimp [N]; omega)
  change (N + 1) * (H * A ^ E * A ^ E) ^ N ≤ A ^ ((3 * N + 3) ^ (n + 1))
  calc
    _ ≤ A * (A * A ^ E * A ^ E) ^ N := by gcongr
    _ = A ^ (1 + (1 + 2 * E) * N) := by
      rw [← pow_succ', ← pow_add, ← pow_mul, ← pow_succ']
      congr 1
      ring
    _ ≤ _ := by
      apply Nat.pow_le_pow_right hA
      rw [pow_succ]
      change 1 + (1 + 2 * E) * N ≤ E * (3 * N + 3)
      nlinarith

theorem lieTreeHeight_le_coordinateHeight (d H n : ℕ) :
    lieTreeHeight d H n ≤ lieCoordinateHeight d H (2 * n) := by
  unfold lieTreeHeight lieCoordinateHeight
  apply Nat.pow_le_pow_right (by omega)
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  nlinarith [sq_nonneg (d : ℤ)]

theorem lieTreeHeight_le_exp (d H n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (lieTreeHeight d H n : ℝ) ≤ Real.exp ((p + 2) ^ (6 * n + 2)) := by
  have h := lieCoordinateHeight_le_exp d H (2 * n) hp hd hH
  have hle : (lieTreeHeight d H n : ℝ) ≤ lieCoordinateHeight d H (2 * n) := by
    exact_mod_cast lieTreeHeight_le_coordinateHeight d H n
  simpa only [show 3 * (2 * n) + 2 = 6 * n + 2 by omega] using hle.trans h

theorem finiteLieTrees_coordinate_height {I ι L : Type*} [Fintype I] [Fintype ι]
    [LieRing L] [LieAlgebra ℚ L] (e : Basis ι ℚ L) (v : I → L) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (hv : ∀ i j, RationalHeightLE (e.repr (v i) j) H) (n : ℕ)
    (a : FreeMagma I) (ha : a ∈ finiteLieTrees I n) (k : ι) :
    RationalHeightLE (e.repr (lieTreeEval v a) k) (lieTreeHeight (Fintype.card ι) H n) := by
  classical
  induction n generalizing a k with
  | zero => simp only [finiteLieTrees, Finset.notMem_empty] at ha
  | succ n ih =>
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact (hv i k).mono (lieTreeHeight_ge_input _ _ _)
    · obtain ⟨⟨b, c⟩, hbc, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hb, hc'⟩ := Finset.mem_product.mp hbc
      exact (lie_bracket_coordinate_height e hc (lieTreeEval v b) (lieTreeEval v c)
        (fun j => ih b hb j) (fun j => ih c hc' j) k).mono (lieTreeHeight_step _ _ _)

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_realification_representatives_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∀ g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil),
        ∃ r, (∀ i, |(e.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = r * γ := by
  obtain ⟨C, hC, hprod⟩ := exists_bch_group_product_exp_bound s (3 * s + 5)
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ _ _ _ e hnil Γ l H p hl hinner hc hp hd hH hlbound g
  obtain ⟨rs, hlen, hcoords, γ, hγ, heq⟩ := exists_bounded_realification_factors e Γ l hl hinner hc g
  refine ⟨rs.prod, ?_, γ, hγ, heq⟩
  apply hprod (e.baseChange ℝ) (lieStructureConstants e) H p
    (realification_lowerCentralSeries_eq_bot hnil) rs
  · intro i j k
    exact (realLieBasis_structure e i j k).symm
  · exact hp
  · exact hd
  · exact hlen.le
  · exact hH
  · exact hc
  · intro r hr i
    exact (hcoords r hr i).trans (layerRoundingBound_le_exp _ _ _ _ hp hd hH hlbound)

theorem exists_compact_realification_representatives_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∃ K : Set (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)),
        IsCompact K ∧
        (∀ r ∈ K, ∀ i, |(e.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
        ∀ g, ∃ r ∈ K, ∃ γ ∈ Γ.map NilpotentLieBCHGroup.realificationHom, g = r * γ := by
  obtain ⟨C, hC, hrep⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H p hl hinner hc hp hd hH hlbound
  refine ⟨NilpotentLieBCHGroup.coordinateBox (e.baseChange ℝ) (Real.exp ((p + C) ^ C)),
    NilpotentLieBCHGroup.isCompact_coordinateBox _ _, fun _ hr => hr, ?_⟩
  intro g
  obtain ⟨r, hr, γ, hγ, heq⟩ := hrep e hnil Γ l H p hl hinner hc hp hd hH hlbound g
  exact ⟨r, hr, γ, hγ, heq⟩

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_rational_representatives_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m H : ℕ) (p : ℝ),
      Λ ≤ Γ → 0 < l → 0 < m → bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      scaledIntegerGrid m ⊆ bchSubgroupCoordinates e Λ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      ∀ g ∈ Γ, ∃ r ∈ Γ, (∀ i, |(e.repr r.coord i : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        ∃ γ ∈ Λ, g = r * γ := by
  obtain ⟨C, hC, hreal⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro ι L _ _ _ e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hmb g hg
  obtain ⟨τ, hA, hS, _⟩ := exists_realification_topology_of_grid e Γ l hl houter
  let : TopologicalSpace (ℝ ⊗[ℚ] L) := τ
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] L) := hA
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] L) := hS
  obtain ⟨r, hr, γR, hγR, heq⟩ :=
    hreal e hnil Λ m H p hm hinner hc hp hd hH hmb (NilpotentLieBCHGroup.realificationHom g)
  obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hγR
  let rQ := g * γ⁻¹
  have hphi : NilpotentLieBCHGroup.realificationHom rQ = r := by
    rw [map_mul, map_inv, heq]
    group
  refine ⟨rQ, Γ.mul_mem hg (Γ.inv_mem (hΛ hγ)), ?_, γ, hγ, ?_⟩
  · intro i
    have hi := hr i
    rw [← hphi] at hi
    change |(e.baseChange ℝ).equivFun (NilpotentLieBCHGroup.realificationHom rQ).coord i| ≤ _ at hi
    rwa [NilpotentLieBCHGroup.realificationHom_coordinates] at hi
  · dsimp [rQ]
    group

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_subgroup_index_exp_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m H : ℕ) (p : ℝ),
      Λ ≤ Γ → 0 < l → 0 < m → bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      scaledIntegerGrid m ⊆ bchSubgroupCoordinates e Λ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (l : ℝ) ≤ Real.exp p → (m : ℝ) ≤ Real.exp p →
      (Λ.subgroupOf Γ).FiniteIndex ∧ (Λ.relIndex Γ : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  obtain ⟨C, hC, hrep⟩ := exists_rational_representatives_exp_bound s
  refine ⟨C + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hlb hmb
  let f : NilpotentLieBCHGroup L s hnil → ι → ℚ := fun g => e.equivFun g.coord
  have hf : Function.Injective f := by
    intro x y hxy
    exact NilpotentLieBCHGroup.ext (e.equivFun.injective hxy)
  obtain ⟨hfinite, hindex⟩ := finite_index_of_bounded_grid_representatives f hf Γ Λ l
    ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ hl
    (fun g hg => houter ((bchSubgroupCoordinates_repr e Γ g).mpr hg))
    (Nat.le_ceil _) (hrep e hnil Γ Λ l m H p hΛ hl hm houter hinner hc hp hd hH hmb)
  refine ⟨hfinite, ?_⟩
  apply (Nat.cast_le.mpr hindex).trans
  simpa only [Nat.cast_add, Nat.cast_ofNat] using grid_box_count_le_exp C (Fintype.card ι) l hC hp hd hlb

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_controlled_normal_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ Λ₀ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l m₀ H : ℕ) (p : ℝ),
      0 < l → 0 < m₀ → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      scaledIntegerGrid m₀ ⊆ bchSubgroupCoordinates e Λ₀ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (l : ℝ) ≤ Real.exp p → (m₀ : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup (NilpotentLieBCHGroup L s hnil),
        Λ ≤ Λ₀ ∧ Λ ≤ Γ ∧ (Λ.subgroupOf Γ).Characteristic ∧ (Λ.subgroupOf Γ).Normal ∧
        (Λ.subgroupOf Γ).FiniteIndex ∧ (Λ.relIndex Γ : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ : ℝ) ≤ Real.exp ((p + 2) ^ 2) ∧
          scaledIntegerGrid ℓ ⊆ bchSubgroupCoordinates e Λ ∧
          bchSubgroupCoordinates e Λ ⊆ denominatorGrid ℓ := by
  obtain ⟨C, hC, hindex⟩ := exists_subgroup_index_exp_bound s
  refine ⟨2 * C + 5, by omega, ?_⟩
  intro ι L _ _ _ e hnil Γ Λ₀ l m₀ H p hl hm₀ hinner houter htarget hc hp hd hH hlb hm₀b
  let m := l * m₀
  let Λ := subgroupPowerCover Γ m
  let ℓ := m * l
  have hm : 0 < m := Nat.mul_pos hl hm₀
  have hℓ : 0 < ℓ := Nat.mul_pos hm hl
  have hallow : (ℓ : ℝ) ≤ Real.exp ((p + 2) ^ 2) :=
    powerCover_grid_allowance_le_exp l m₀ hp hlb hm₀b
  have hgrid := subgroupPowerCover_grid e Γ l m hinner houter
  have hle : Λ ≤ Γ := subgroupPowerCover_le Γ m
  have hpq : p ≤ (p + 2) ^ 2 := by nlinarith
  have hexp : Real.exp p ≤ Real.exp ((p + 2) ^ 2) := Real.exp_le_exp.mpr hpq
  obtain ⟨hfinite, hidx⟩ := hindex e hnil Γ Λ l ℓ H ((p + 2) ^ 2) hle hl hℓ
    houter hgrid.1 hc (by positivity) (hd.trans hpq) (hH.trans hexp) (hlb.trans hexp) hallow
  refine ⟨Λ, subgroupPowerCover_le_of_grid e Γ Λ₀ l m₀ m houter htarget dvd_rfl,
    hle, inferInstance, inferInstance, hfinite, ?_, ℓ, hℓ, hallow, hgrid⟩
  apply hidx.trans
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using quadratic_shift_exp_budget C hp

end Erdos3

end

section

namespace Erdos3

open Module

theorem product_grid_allowance_le_exp {κ : Type*} [Fintype κ] (m : κ → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hm : ∀ i, (m i : ℝ) ≤ Real.exp p) :
    ((∏ i, m i : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
  classical
  rw [Nat.cast_prod]
  calc
    _ ≤ ∏ _i : κ, Real.exp p := Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hm i)
    _ = Real.exp ((Fintype.card κ : ℝ) * p) := by rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    _ ≤ Real.exp (p ^ 2) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hκ hp])
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem exists_common_controlled_normal_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
      (Λ₀ : κ → Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (m : κ → ℕ) (p : ℝ),
      0 < l → (∀ i, 0 < m i) → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      (∀ i, scaledIntegerGrid (m i) ⊆ bchSubgroupCoordinates e (Λ₀ i)) →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p → (∀ i, (m i : ℝ) ≤ Real.exp p) →
      ∃ Λ : Subgroup (NilpotentLieBCHGroup L s hnil),
        (∀ i, Λ ≤ Λ₀ i) ∧ Λ ≤ Γ ∧ (Λ.subgroupOf Γ).Characteristic ∧ (Λ.subgroupOf Γ).Normal ∧
        (Λ.subgroupOf Γ).FiniteIndex ∧ (Λ.relIndex Γ : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ ℓ : ℕ, 0 < ℓ ∧ (ℓ : ℝ) ≤ Real.exp ((p + 2) ^ 8) ∧
          scaledIntegerGrid ℓ ⊆ bchSubgroupCoordinates e Λ ∧
          bchSubgroupCoordinates e Λ ⊆ denominatorGrid ℓ := by
  obtain ⟨C, hC, hcover⟩ := exists_controlled_normal_cover s
  refine ⟨2 * C + 5, by omega, ?_⟩
  intro ι κ L _ _ _ _ e hnil Γ Λ₀ l H m p hl hm hinner houter htarget hc hp hd hκ hH hlb hmb
  classical
  let M := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos (fun i _ => hm i)
  have hMgrid : scaledIntegerGrid M ⊆ bchSubgroupCoordinates e (⨅ i, Λ₀ i) := by
    intro x hx
    change (⟨e.equivFun.symm x⟩ : NilpotentLieBCHGroup L s hnil) ∈ ⨅ i, Λ₀ i
    apply Subgroup.mem_iInf.mpr
    intro i
    exact htarget i (scaledIntegerGrid_subset_of_dvd (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) hx)
  have hpq : p ≤ (p + 2) ^ 2 := by nlinarith
  have hexp : Real.exp p ≤ Real.exp ((p + 2) ^ 2) := Real.exp_le_exp.mpr hpq
  obtain ⟨Λ, hΛ, hΓ, hchar, hnormal, hfinite, hindex, ℓ, hℓ, hℓb, hlow, hupp⟩ :=
    hcover e hnil Γ (⨅ i, Λ₀ i) l M H ((p + 2) ^ 2) hl hM hinner houter hMgrid hc
      (by positivity) (hd.trans hpq) (hH.trans hexp) (hlb.trans hexp)
      (product_grid_allowance_le_exp m hp hκ hmb)
  refine ⟨Λ, fun i => hΛ.trans (iInf_le Λ₀ i), hΓ, hchar, hnormal, hfinite, ?_,
    ℓ, hℓ, ?_, hlow, hupp⟩
  · apply hindex.trans
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using quadratic_shift_exp_budget C hp
  · exact hℓb.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 2 2))

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped Matrix TensorProduct NNReal

theorem matrixDenominator_allowance_le_exp {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (l H : ℕ) (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((l * matrixDenominator A : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
  have hD : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply (Nat.cast_le.mpr (matrixDenominator_le A hA)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg H) hH _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_mul]
    calc
      (Fintype.card ι : ℝ) * Fintype.card κ * p ≤ (p + 2) * (p + 2) * (p + 2) := by
        gcongr <;> linarith
      _ = (p + 2) ^ 3 := by ring
  rw [Nat.cast_mul]
  calc
    (l : ℝ) * matrixDenominator A ≤ Real.exp p * Real.exp ((p + 2) ^ 3) :=
      mul_le_mul hl hD (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (p + (p + 2) ^ 3) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + 2) ^ 4) := by
      apply Real.exp_le_exp.mpr
      have hp3 := le_power_budget hp (by decide : 1 ≤ 3)
      nlinarith [mul_nonneg hp (pow_nonneg (by linarith : (0 : ℝ) ≤ p + 2) 3)]

theorem bch_comap_inner_grid {ι κ L M : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s : ℕ} {hL : LieModule.lowerCentralSeries ℚ L L s = ⊥}
    {hM : LieModule.lowerCentralSeries ℚ M M s = ⊥}
    (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
    (Λ : Subgroup (NilpotentLieBCHGroup M s hM)) (l : ℕ)
    (hΛ : scaledIntegerGrid l ⊆ bchSubgroupCoordinates f Λ) :
    scaledIntegerGrid (l * matrixDenominator (LinearMap.toMatrix e f φ.toLinearMap)) ⊆
      bchSubgroupCoordinates e (Λ.comap (map (hnil := hL) φ)) := by
  rw [bchSubgroupCoordinates_comap e f φ Λ]
  intro x hx
  exact hΛ (matrix_mulVec_fine_grid (LinearMap.toMatrix e f φ.toLinearMap) l hx)

theorem exists_bounded_image_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι κ L M : Type*} [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (hM : LieModule.lowerCentralSeries ℚ M M s = ⊥)
      (e : Basis ι ℚ L) (f : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M)
      (Λ : Subgroup (NilpotentLieBCHGroup M s hM)) (l H : ℕ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates f Λ →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (∀ i j, RationalHeightLE (f.repr (φ (e j)) i) H) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∀ y : CosetImage (realificationMap (hnil := hL) (hM := hM) φ) (Λ.map realificationHom),
        ∃ x, projectToCosetImage (realificationMap (hnil := hL) (hM := hM) φ)
            (Λ.map realificationHom) x = y ∧
          ∀ i, |(f.baseChange ℝ).repr (realificationMap (hnil := hL) (hM := hM) φ x).coord i| ≤
            Real.exp ((((p + 2) ^ 4 + C) ^ C) + (p + 2) ^ 2) := by
  obtain ⟨C, hC, hrep⟩ := exists_realification_representatives_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro ι κ L M _ _ _ _ _ _ _ _ _ hL hM e f φ Λ l H p hl hΛ hc hφ hp hι hκ hH hlp y
  classical
  let Γ := Λ.comap (map (hnil := hL) φ)
  let A := LinearMap.toMatrix e f φ.toLinearMap
  let q := l * matrixDenominator A
  have hA : ∀ i j, RationalHeightLE (A i j) H := by
    intro i j
    change RationalHeightLE (LinearMap.toMatrix e f φ.toLinearMap i j) H
    rw [LinearMap.toMatrix_apply]
    exact hφ i j
  have hq : 0 < q := Nat.mul_pos hl (matrixDenominator_pos A)
  have hqbound := matrixDenominator_allowance_le_exp A l H hA hp hκ hι hH hlp
  have hp' : p ≤ (p + 2) ^ 4 := le_power_budget hp (by decide)
  obtain ⟨g, hg⟩ := projectToCosetImage_surjective
    (realificationMap (hnil := hL) (hM := hM) φ) (Λ.map realificationHom) y
  obtain ⟨r, hr, γ, hγ, heq⟩ := hrep e hL Γ q H ((p + 2) ^ 4) hq
    (bch_comap_inner_grid e f φ Λ l hΛ) hc (by positivity) (hι.trans hp')
    (hH.trans (Real.exp_le_exp.mpr hp')) hqbound g
  have hγmap : realificationMap (hnil := hL) (hM := hM) φ γ ∈ Λ.map realificationHom :=
    realificationMap_subgroup φ Γ Λ le_rfl hγ
  refine ⟨r, ?_, ?_⟩
  · apply Subtype.ext
    have hgy := congrArg Subtype.val hg
    change (QuotientGroup.mk (realificationMap (hnil := hL) (hM := hM) φ g) :
      _ ⧸ Λ.map realificationHom) = y.val at hgy
    rw [← hgy, heq, map_mul]
    exact (quotient_mk_mul_mem (Λ.map realificationHom)
      (realificationMap (hnil := hL) (hM := hM) φ r) ⟨_, hγmap⟩).symm
  · intro i
    have hnorm : ‖(e.baseChange ℝ).equivFun r.coord‖ ≤ Real.exp (((p + 2) ^ 4 + C) ^ C) := by
      apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)).mpr
      intro j
      simpa only [Basis.equivFun_apply, Real.norm_eq_abs] using hr j
    have hbound := abs_matrix_mulVec_le (fun i j => (A i j : ℝ)) (H : ℝ≥0)
      (fun i j => (hA i j).abs_real_le) ((e.baseChange ℝ).equivFun r.coord) i
    dsimp only [A] at hbound
    rw [baseChange_matrix_apply e f φ.toLinearMap] at hbound
    have hfac : ((Fintype.card ι : ℝ) + 1) * ((H : ℝ) + 1) ≤
        (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H : ℝ) := by
      change _ ≤ ((Fintype.card κ : ℝ) + Fintype.card ι + 1) * ((H : ℝ) + 1)
      gcongr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ ((Fintype.card ι : ℝ) + 1) * ((H : ℝ) + 1) * ‖(e.baseChange ℝ).equivFun r.coord‖ := hbound
      _ ≤ (coordinateLipschitzBound (Fintype.card κ) (Fintype.card ι) H : ℝ) *
          Real.exp (((p + 2) ^ 4 + C) ^ C) := mul_le_mul hfac hnorm (norm_nonneg _) (NNReal.coe_nonneg _)
      _ ≤ Real.exp ((p + 2) ^ 2) * Real.exp (((p + 2) ^ 4 + C) ^ C) :=
        mul_le_mul_of_nonneg_right (coordinateLipschitzBound_le_exp _ _ _ hp hκ hι hH) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedOrbitNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {σ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem eval_zero_eq_coefficient (p : VectorPolynomial σ R V) :
    eval (fun _ => 0) p = coefficients p 0 := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => simp [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq]
  | add p q hp hq => simp [hp, hq]

end Erdos3.VectorPolynomial

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem horizontal_bch (a b : L) :
    lieQuotientMap (F.layerIdeal 2) (lieBCH s a b) =
      lieQuotientMap (F.layerIdeal 2) a + lieQuotientMap (F.layerIdeal 2) b := by
  rw [map_lieBCH]
  apply lieBCH_eq_add_of_lie_eq_zero
    (lie_quotient_lowerCentralSeries_eq_bot F.lowerCentralSeries_eq_bot (F.layerIdeal 2))
  rw [← LieHom.map_lie]
  apply (lieQuotientMap_eq_zero _ _).mpr
  exact F.lie_mem (show a ∈ F.layer 1 by rw [F.one_eq_top]; trivial)
    (show b ∈ F.layer 1 by rw [F.one_eq_top]; trivial)

def horizontalLog (g : F.Group) : L ⧸ F.layerIdeal 2 := lieQuotientMap (F.layerIdeal 2) g.coord

@[simp] theorem horizontalLog_mul (g h : F.Group) :
    F.horizontalLog (g * h) = F.horizontalLog g + F.horizontalLog h := F.horizontal_bch _ _

@[simp] theorem horizontalLog_inv (g : F.Group) : F.horizontalLog g⁻¹ = -F.horizontalLog g :=
  map_neg (lieQuotientMap (F.layerIdeal 2)) g.coord

theorem normalizedShift_horizontal_zero (h : σ → ℚ) (p : VectorPolynomial σ ℚ L)
    (ε γ : F.Group)
    (heq : (⟨eval h p⟩ : F.Group) * (⟨eval (fun _ => 0) p⟩ : F.Group)⁻¹ = ε * γ) :
    coefficients (normalizedShiftLog s h (-ε.coord) (-γ.coord) p - p) 0 ∈ F.layer 2 := by
  have hh := congrArg F.horizontalLog heq
  simp only [horizontalLog_mul, horizontalLog_inv] at hh
  rw [← sub_eq_add_neg] at hh
  change lieQuotientMap (F.layerIdeal 2) (eval h p) -
    lieQuotientMap (F.layerIdeal 2) (eval (fun _ => 0) p) =
    lieQuotientMap (F.layerIdeal 2) ε.coord + lieQuotientMap (F.layerIdeal 2) γ.coord at hh
  have hsolve := (sub_eq_iff_eq_add).mp hh
  apply (lieQuotientMap_eq_zero (F.layerIdeal 2) _).mp
  rw [← eval_zero_eq_coefficient]
  simp only [map_sub, eval_normalizedShiftLog, F.horizontal_bch, map_neg, zero_add]
  rw [hsolve]
  abel

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {τ L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} (F : NilpotentLieFiltration L s)

theorem dilationPair_coefficients_mem (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (a : τ →₀ ℕ) :
    coefficients q a ∈ F.dilationPairSubalgebra r := by
  by_cases ha : a = 0
  · rw [ha, hq0]
    exact (F.dilationPairSubalgebra r).zero_mem
  · have hpos : 0 < Finsupp.weight w a :=
      NilpotentLieFiltration.positive_weight_of_ne_zero w hw ha
    exact F.dilationPairLayer_antitone r (Nat.succ_le_of_lt hpos) (hq a)

noncomputable def restrictDilationPairPolynomial (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    VectorPolynomial τ ℚ (F.dilationPairSubalgebra r) :=
  restrictCoefficients (F.dilationPairSubalgebra r).toSubmodule q
    (F.dilationPair_coefficients_mem r w hw q hq hq0)

theorem restrictDilationPairPolynomial_adapted (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    (F.dilationPairFiltration r).Adapted w
      (F.restrictDilationPairPolynomial r w hw q hq hq0) := by
  apply ((F.dilationPairFiltration r).adapted_iff_coefficients w _).mpr
  intro a
  change (coefficients (F.restrictDilationPairPolynomial r w hw q hq hq0) a : L × L) ∈
    F.dilationPairLayer r (Finsupp.weight w a)
  rw [restrictDilationPairPolynomial, coefficients_restrictCoefficients]
  exact hq a

theorem restrictDilationPairPolynomial_eval (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (x : τ → ℚ) :
    (eval (V := F.dilationPairSubalgebra r) x
      (F.restrictDilationPairPolynomial r w hw q hq hq0) : L × L) = eval x q :=
  eval_restrictCoefficients (F.dilationPairSubalgebra r).toSubmodule q
    (F.dilationPair_coefficients_mem r w hw q hq hq0) x

noncomputable def restrictDilationPairOrbit (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) : (F.dilationPairFiltration r).PolynomialOrbit w :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (F.restrictDilationPairPolynomial r w hw q hq hq0)
    (F.restrictDilationPairPolynomial_adapted r w hw q hq hq0)

theorem restrictDilationPairOrbit_eval (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (x : τ → ℤ) :
    (((F.dilationPairFiltration r).polynomialOrbitEval w x
      (F.restrictDilationPairOrbit r w hw q hq hq0)).coord : L × L) =
      eval (fun j => (x j : ℚ)) q :=
  F.restrictDilationPairPolynomial_eval r w hw q hq hq0 _

theorem restrictDilationPairOrbit_zero (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    (F.dilationPairFiltration r).polynomialOrbitEval w 0
      (F.restrictDilationPairOrbit r w hw q hq hq0) = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change (((F.dilationPairFiltration r).polynomialOrbitEval w 0
    (F.restrictDilationPairOrbit r w hw q hq hq0)).coord : L × L) = 0
  rw [F.restrictDilationPairOrbit_eval]
  simpa only [Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using hq0

theorem exists_dilationPairOrbit_of_coefficients (r : ℚ) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L))
    (hq : ∀ a, coefficients q a ∈ F.dilationPairLayer r (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    ∃ g : (F.dilationPairFiltration r).PolynomialOrbit w,
      (F.dilationPairFiltration r).polynomialOrbitEval w 0 g = 1 ∧
      ∀ x : τ → ℤ,
        (((F.dilationPairFiltration r).polynomialOrbitEval w x g).coord : L × L) =
          eval (fun j => (x j : ℚ)) q :=
  ⟨F.restrictDilationPairOrbit r w hw q hq hq0,
    F.restrictDilationPairOrbit_zero r w hw q hq hq0,
    F.restrictDilationPairOrbit_eval r w hw q hq hq0⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

noncomputable def weightedGroupInclusion (c : σ → ℕ) :
    (F.weightedFiltration c).Group →* F.Group :=
  NilpotentLieBCHGroup.mapOfSteps (F.weightedSubalgebra c).incl

theorem weightedGroupInclusion_injective (c : σ → ℕ) :
    Function.Injective (F.weightedGroupInclusion c) :=
  NilpotentLieBCHGroup.mapOfSteps_injective _ (fun _ _ h => Subtype.ext h)

noncomputable def weightedNormalizationLog (p : VectorPolynomial τ ℚ L) (a b : F.Group) :
    VectorPolynomial τ ℚ L :=
  lieBCH s (lieBCH s (monomial 0 (-a.coord)) p) (monomial 0 (-b.coord))

theorem weightedNormalizationLog_adapted (c : σ → ℕ) (v : τ → ℕ)
    {p : VectorPolynomial τ ℚ L} (hp : F.WeightedAdapted c v p) (a b : F.Group) :
    F.WeightedAdapted c v (F.weightedNormalizationLog p a b) :=
  F.weightedAdapted_bch c v s
    (F.weightedAdapted_bch c v s (F.weightedAdapted_constant c v _) hp)
    (F.weightedAdapted_constant c v _)

theorem weightedNormalizationLog_eval (p : VectorPolynomial τ ℚ L) (a b : F.Group)
    (x : τ → ℚ) :
    eval x (F.weightedNormalizationLog p a b) =
      (a⁻¹ * (⟨eval x p⟩ : F.Group) * b⁻¹).coord := by
  simp only [weightedNormalizationLog, eval_lieBCH, eval_monomial,
    Finsupp.prod_zero_index, one_smul, NilpotentLieBCHGroup.coord_mul,
    NilpotentLieBCHGroup.coord_inv]

theorem weightedNormalizationLog_zero (p : VectorPolynomial τ ℚ L) (a b : F.Group)
    (hzero : (⟨eval (fun _ => 0) p⟩ : F.Group) = a * b) :
    coefficients (F.weightedNormalizationLog p a b) 0 = 0 := by
  rw [← eval_zero_eq_coefficient, F.weightedNormalizationLog_eval, hzero]
  simp

noncomputable def normalizedWeightedOrbit (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (a b : F.Group)
    (hzero : (⟨eval (fun _ => 0) p⟩ : F.Group) = a * b) :
    (F.weightedFiltration c).PolynomialOrbit v :=
  F.restrictWeightedOrbit c v hv (F.weightedNormalizationLog p a b)
    (F.weightedNormalizationLog_adapted c v hp a b) (F.weightedNormalizationLog_zero p a b hzero)

theorem normalizedWeightedOrbit_eval (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (a b : F.Group)
    (hzero : (⟨eval (fun _ => 0) p⟩ : F.Group) = a * b) (x : τ → ℤ) :
    F.weightedGroupInclusion c ((F.weightedFiltration c).polynomialOrbitEval v x
      (F.normalizedWeightedOrbit c v hv p hp a b hzero)) =
      a⁻¹ * (⟨eval (fun i => (x i : ℚ)) p⟩ : F.Group) * b⁻¹ := by
  apply NilpotentLieBCHGroup.ext
  change (((F.weightedFiltration c).polynomialOrbitEval v x
    (F.restrictWeightedOrbit c v hv _ _ _)).coord : L) = _
  rw [F.restrictWeightedOrbit_eval, F.weightedNormalizationLog_eval]

theorem normalizedWeightedOrbit_zero (c : σ → ℕ) (v : τ → ℕ) (hv : ∀ i, 0 < v i)
    (p : VectorPolynomial τ ℚ L) (hp : F.WeightedAdapted c v p) (a b : F.Group)
    (hzero : (⟨eval (fun _ => 0) p⟩ : F.Group) = a * b) :
    (F.weightedFiltration c).polynomialOrbitEval v 0
      (F.normalizedWeightedOrbit c v hv p hp a b hzero) = 1 := by
  apply F.weightedGroupInclusion_injective c
  rw [F.normalizedWeightedOrbit_eval, map_one]
  simp only [Pi.zero_apply, Int.cast_zero, hzero, inv_mul_cancel_left, mul_inv_cancel]

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquareGradedRelative
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial

noncomputable def unitMonomial (n : ℕ) : Unit →₀ ℕ := Finsupp.single () n

@[simp] theorem weight_unitMonomial (n : ℕ) :
    Finsupp.weight (fun _ : Unit => 1) (unitMonomial n) = n := by
  simp [unitMonomial, Finsupp.weight_single]

@[simp] theorem unitMonomial_weight (α : Unit →₀ ℕ) :
    unitMonomial (Finsupp.weight (fun _ : Unit => 1) α) = α := by
  have h : α = Finsupp.single () (α ()) := by
    apply Finsupp.ext
    intro i
    cases i
    simp
  rw [h]
  simp [unitMonomial, Finsupp.weight_single]

theorem unitMonomial_injective : Function.Injective unitMonomial := by
  intro m n h
  have hh := congrArg (Finsupp.weight (fun _ : Unit => 1)) h
  simpa only [weight_unitMonomial] using hh

@[simp] theorem unitMonomial_add (m n : ℕ) :
    unitMonomial (m + n) = unitMonomial m + unitMonomial n :=
  Finsupp.single_add _ _ _

namespace NilpotentLieFiltration

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

abbrev AssociatedGraded (F : NilpotentLieFiltration L s) :=
  F.PolynomialSymbol (fun _ : Unit => 1)

noncomputable def associatedGradedIndexEquiv (ω : ι → ℕ) :
    SymbolBasisIndex (fun _ : Unit => 1) ω ≃ ι where
  toFun z := z.val.2
  invFun i := ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg unitMonomial z.property.symm).trans (unitMonomial_weight z.val.1)
    · rfl
  right_inv _ := rfl

variable (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def associatedGradedBasis : Basis ι ℚ F.AssociatedGraded :=
  (F.polynomialSymbolBasis b ω hlayers (fun _ : Unit => 1)).reindex (associatedGradedIndexEquiv ω)

@[simp] theorem associatedGradedBasis_apply (i : ι) :
    F.associatedGradedBasis b ω hlayers i =
      F.polynomialSymbolBasis b ω hlayers (fun _ : Unit => 1)
        ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩ := by
  rw [associatedGradedBasis, Basis.reindex_apply]
  rfl

theorem associatedGradedBasis_repr (x : F.AssociatedGraded) (i : ι) :
    (F.associatedGradedBasis b ω hlayers).repr x i =
      (F.polynomialSymbolBasis b ω hlayers (fun _ : Unit => 1)).repr x
        ⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩ := by
  rw [associatedGradedBasis, Basis.repr_reindex_apply]
  rfl

theorem associatedGradedBasis_bracket (i j k : ι) :
    (F.associatedGradedBasis b ω hlayers).repr
      ⁅F.associatedGradedBasis b ω hlayers i, F.associatedGradedBasis b ω hlayers j⁆ k =
      if ω i + ω j = ω k then b.repr ⁅b i, b j⁆ k else 0 := by
  classical
  rw [F.associatedGradedBasis_repr, F.associatedGradedBasis_apply,
    F.associatedGradedBasis_apply, F.polynomialSymbolBasis_bracket]
  simp only [← unitMonomial_add, unitMonomial_injective.eq_iff]

noncomputable def associatedGradedFiltration : NilpotentLieFiltration F.AssociatedGraded s :=
  F.polynomialSymbolFiltration (fun _ : Unit => 1)

theorem associatedGradedFiltration_layer (j : ℕ) :
    F.associatedGradedFiltration.layer j =
      Submodule.span ℚ (F.associatedGradedBasis b ω hlayers '' {i | j ≤ ω i}) := by
  rw [associatedGradedFiltration, F.polynomialSymbolFiltration_layer b ω hlayers]
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.val.2, hz, ?_⟩
    rw [F.associatedGradedBasis_apply]
    congr 1
    exact (associatedGradedIndexEquiv ω).left_inv z
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨(unitMonomial (ω i), i), weight_unitMonomial (ω i)⟩, hi, ?_⟩
    exact (F.associatedGradedBasis_apply b ω hlayers i).symm

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def gradedMonomialLinear (j : ℕ) :
    F.layer j →ₗ[ℚ] F.adaptedLieSubalgebra (fun _ : Unit => 1) where
  toFun v := ⟨monomial (unitMonomial j) (v : L),
    F.monomial_mem_adaptedSubmodule (fun _ : Unit => 1) (unitMonomial j)
      (by simpa only [weight_unitMonomial] using v.property)⟩
  map_add' x y := by
    apply Subtype.ext
    exact TensorProduct.tmul_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    exact TensorProduct.tmul_smul a _ _

@[simp] theorem gradedMonomialLinear_coe (j : ℕ) (v : F.layer j) :
    (F.gradedMonomialLinear j v : VectorPolynomial Unit ℚ L) = monomial (unitMonomial j) (v : L) := rfl

noncomputable def associatedGradedPieceMap (j : ℕ) : F.layer j →ₗ[ℚ] F.AssociatedGraded :=
  (F.polynomialSymbolMap (fun _ : Unit => 1)).toLinearMap.comp (F.gradedMonomialLinear j)

@[simp] theorem associatedGradedPieceMap_apply (j : ℕ) (v : F.layer j) :
    F.associatedGradedPieceMap j v =
      F.polynomialSymbolMap (fun _ : Unit => 1) (F.gradedMonomialLinear j v) := rfl

theorem associatedGradedPieceMap_eq_zero_iff (j : ℕ) (v : F.layer j) :
    F.associatedGradedPieceMap j v = 0 ↔ (v : L) ∈ F.layer (j + 1) := by
  rw [F.associatedGradedPieceMap_apply, F.polynomialSymbolMap_eq_zero_iff]
  simp only [F.gradedMonomialLinear_coe, coefficients_monomial]
  constructor
  · intro h
    simpa only [Finsupp.single_eq_same, weight_unitMonomial] using h (unitMonomial j)
  · intro h α
    by_cases hα : unitMonomial j = α
    · subst α
      simpa only [Finsupp.single_eq_same, weight_unitMonomial] using h
    · rw [Finsupp.single_eq_of_ne (Ne.symm hα)]
      exact Submodule.zero_mem _

theorem associatedGradedPieceMap_ker (j : ℕ) :
    LinearMap.ker (F.associatedGradedPieceMap j) =
      (F.layer (j + 1)).comap (F.layer j).subtype := by
  ext v
  exact F.associatedGradedPieceMap_eq_zero_iff j v

theorem associatedGradedPieceMap_lie (i j : ℕ) (u : F.layer i) (v : F.layer j) :
    ⁅F.associatedGradedPieceMap i u, F.associatedGradedPieceMap j v⁆ =
      F.associatedGradedPieceMap (i + j) ⟨⁅(u : L), (v : L)⁆, F.lie_mem u.property v.property⟩ := by
  simp only [F.associatedGradedPieceMap_apply]
  rw [← LieHom.map_lie]
  apply congrArg (F.polynomialSymbolMap (fun _ : Unit => 1))
  apply Subtype.ext
  change ⁅monomial (unitMonomial i) (u : L), monomial (unitMonomial j) (v : L)⁆ = _
  rw [lie_monomial, ← unitMonomial_add]
  rfl

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem associatedGradedPieceMap_coordinate (j : ℕ) (v : F.layer j) (i : ι) :
    (F.associatedGradedBasis b ω hlayers).repr (F.associatedGradedPieceMap j v) i =
      if j = ω i then b.repr (v : L) i else 0 := by
  classical
  rw [F.associatedGradedBasis_repr, F.associatedGradedPieceMap_apply,
    F.polynomialSymbolBasis_repr_map]
  simp only [F.gradedMonomialLinear_coe, coefficients_monomial]
  by_cases h : j = ω i
  · simp [h]
  · have h' : unitMonomial j ≠ unitMonomial (ω i) := fun he => h (unitMonomial_injective he)
    simp [h, h']

theorem associatedGradedPieceMap_basis (j : ℕ) (i : ι) (hi : j ≤ ω i) (he : j = ω i) :
    F.associatedGradedPieceMap j
      ⟨b i, by rw [hlayers]; exact Submodule.subset_span ⟨i, hi, rfl⟩⟩ =
        F.associatedGradedBasis b ω hlayers i := by
  classical
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext k
  rw [F.associatedGradedPieceMap_coordinate]
  simp only [Basis.repr_self, Finsupp.single_apply]
  by_cases h : i = k
  · subst k
    simp only [he, ite_true]
  · simp only [h, ite_false, ite_self]

theorem associatedGradedPieceMap_range (j : ℕ) :
    LinearMap.range (F.associatedGradedPieceMap j) =
      Submodule.span ℚ (F.associatedGradedBasis b ω hlayers '' {i | ω i = j}) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [basis_mem_span_image_iff]
    intro i hi
    rw [F.associatedGradedPieceMap_coordinate]
    exact ite_eq_right (Ne.symm hi)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨⟨b i, ?_⟩, ?_⟩
    · rw [hlayers]
      exact Submodule.subset_span ⟨i, hi.symm.le, rfl⟩
    · exact F.associatedGradedPieceMap_basis b ω hlayers j i hi.symm.le hi.symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (U : LieSubalgebra ℚ F.AssociatedGraded)

noncomputable def gradedRefiltrationLayer (j : ℕ) : Submodule ℚ L :=
  (U.toSubmodule.comap (F.associatedGradedPieceMap j)).map (F.layer j).subtype

theorem mem_gradedRefiltrationLayer (j : ℕ) (v : L) :
    v ∈ F.gradedRefiltrationLayer U j ↔
      ∃ hv : v ∈ F.layer j, F.associatedGradedPieceMap j ⟨v, hv⟩ ∈ U := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
  · rintro ⟨hv, hU⟩
    exact ⟨⟨v, hv⟩, hU, rfl⟩

theorem mem_gradedRefiltrationLayer_iff (j : ℕ) (v : F.layer j) :
    (v : L) ∈ F.gradedRefiltrationLayer U j ↔ F.associatedGradedPieceMap j v ∈ U := by
  rw [F.mem_gradedRefiltrationLayer]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨v.property, h⟩⟩

theorem gradedRefiltrationLayer_le (j : ℕ) : F.gradedRefiltrationLayer U j ≤ F.layer j := by
  intro v hv
  exact ((F.mem_gradedRefiltrationLayer U j v).mp hv).choose

theorem layer_succ_le_gradedRefiltrationLayer (j : ℕ) :
    F.layer (j + 1) ≤ F.gradedRefiltrationLayer U j := by
  intro v hv
  rw [F.mem_gradedRefiltrationLayer]
  refine ⟨F.antitone (Nat.le_succ j) hv, ?_⟩
  rw [(F.associatedGradedPieceMap_eq_zero_iff j _).mpr hv]
  exact U.zero_mem

theorem gradedRefiltrationLayer_antitone : Antitone (F.gradedRefiltrationLayer U) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact (F.gradedRefiltrationLayer_le U j).trans
      ((F.antitone hlt).trans (F.layer_succ_le_gradedRefiltrationLayer U i))
  · exact le_rfl

theorem gradedRefiltrationLayer_lie_mem {i j : ℕ} {v z : L}
    (hv : v ∈ F.gradedRefiltrationLayer U i) (hz : z ∈ F.gradedRefiltrationLayer U j) :
    ⁅v, z⁆ ∈ F.gradedRefiltrationLayer U (i + j) := by
  obtain ⟨hv, hUv⟩ := (F.mem_gradedRefiltrationLayer U i v).mp hv
  obtain ⟨hz, hUz⟩ := (F.mem_gradedRefiltrationLayer U j z).mp hz
  rw [F.mem_gradedRefiltrationLayer]
  refine ⟨F.lie_mem hv hz, ?_⟩
  rw [← F.associatedGradedPieceMap_lie i j ⟨v, hv⟩ ⟨z, hz⟩]
  exact U.lie_mem hUv hUz

theorem gradedRefiltrationLayer_terminal : F.gradedRefiltrationLayer U (s + 1) = ⊥ :=
  bot_unique ((F.gradedRefiltrationLayer_le U (s + 1)).trans F.terminal.le)

noncomputable def gradedRefiltrationSubalgebra : LieSubalgebra ℚ L :=
  { F.gradedRefiltrationLayer U 1 with
    lie_mem' := fun hv hz => F.gradedRefiltrationLayer_antitone U (by decide : 1 ≤ 1 + 1)
      (F.gradedRefiltrationLayer_lie_mem U hv hz) }

noncomputable def gradedRefiltration :
    NilpotentLieFiltration (F.gradedRefiltrationSubalgebra U) s where
  layer j := (F.gradedRefiltrationLayer U j).comap (F.gradedRefiltrationSubalgebra U).incl.toLinearMap
  antitone := fun _ _ hij _ hv => F.gradedRefiltrationLayer_antitone U hij hv
  one_eq_top := by
    apply top_unique
    intro v _
    exact v.property
  lie_mem := fun hv hz => F.gradedRefiltrationLayer_lie_mem U hv hz
  terminal := by
    apply bot_unique
    intro v hv
    change v = 0
    apply Subtype.ext
    exact (Submodule.mem_bot ℚ).mp ((F.gradedRefiltrationLayer_terminal U) ▸ hv)

@[simp] theorem mem_gradedRefiltration_layer (j : ℕ) (v : F.gradedRefiltrationSubalgebra U) :
    v ∈ (F.gradedRefiltration U).layer j ↔ (v : L) ∈ F.gradedRefiltrationLayer U j := Iff.rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squareDiagonalLayer (j : ℕ) : F.layer j →ₗ[ℚ] F.squareFiltration.layer j where
  toFun x := ⟨⟨(x, x), (F.mem_squareLieSubalgebra _).mpr (by simp)⟩,
    x.property, x.property, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def squareRelativeLayer (j : ℕ) (hj : 1 ≤ j) :
    F.layer (j + 1) →ₗ[ℚ] F.squareFiltration.layer j where
  toFun x := ⟨⟨(x, 0), (F.mem_squareLieSubalgebra _).mpr (by
    simpa only [sub_zero] using F.antitone (Nat.add_le_add_right hj 1) x.property)⟩,
    F.antitone (Nat.le_succ j) x.property, (F.layer j).zero_mem, by
      change (x : L) - 0 ∈ F.layer (j + 1)
      simpa only [sub_zero] using x.property⟩
  map_add' _ _ := by apply Subtype.ext; apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; apply Subtype.ext; simp

noncomputable def squareGradedDiagonalPiece (j : ℕ) :
    F.layer j →ₗ[ℚ] F.squareFiltration.AssociatedGraded :=
  (F.squareFiltration.associatedGradedPieceMap j).comp (F.squareDiagonalLayer j)

noncomputable def squareGradedRelativePiece (j : ℕ) (hj : 1 ≤ j) :
    F.layer (j + 1) →ₗ[ℚ] F.squareFiltration.AssociatedGraded :=
  (F.squareFiltration.associatedGradedPieceMap j).comp (F.squareRelativeLayer j hj)

theorem squareGradedDiagonalPiece_eq_zero_iff (j : ℕ) (x : F.layer j) :
    F.squareGradedDiagonalPiece j x = 0 ↔ (x : L) ∈ F.layer (j + 1) := by
  change F.squareFiltration.associatedGradedPieceMap j (F.squareDiagonalLayer j x) = 0 ↔ _
  rw [F.squareFiltration.associatedGradedPieceMap_eq_zero_iff]
  change ((x : L) ∈ F.layer (j + 1) ∧ (x : L) ∈ F.layer (j + 1) ∧
    (x : L) - x ∈ F.layer (j + 1 + 1)) ↔ _
  simp only [sub_self, Submodule.zero_mem, and_true, and_self]

theorem squareGradedRelativePiece_eq_zero_iff (j : ℕ) (hj : 1 ≤ j) (x : F.layer (j + 1)) :
    F.squareGradedRelativePiece j hj x = 0 ↔ (x : L) ∈ F.layer (j + 2) := by
  change F.squareFiltration.associatedGradedPieceMap j (F.squareRelativeLayer j hj x) = 0 ↔ _
  rw [F.squareFiltration.associatedGradedPieceMap_eq_zero_iff]
  change ((x : L) ∈ F.layer (j + 1) ∧ (0 : L) ∈ F.layer (j + 1) ∧
    (x : L) - 0 ∈ F.layer (j + 1 + 1)) ↔ _
  simp only [x.property, Submodule.zero_mem, sub_zero, true_and, Nat.add_assoc]

theorem squareGradedDiagonalPiece_lie (i j : ℕ) (x : F.layer i) (y : F.layer j) :
    ⁅F.squareGradedDiagonalPiece i x, F.squareGradedDiagonalPiece j y⁆ =
      F.squareGradedDiagonalPiece (i + j) ⟨⁅(x : L), (y : L)⁆, F.lie_mem x.property y.property⟩ := by
  change ⁅F.squareFiltration.associatedGradedPieceMap i _,
    F.squareFiltration.associatedGradedPieceMap j _⁆ = _
  rw [F.squareFiltration.associatedGradedPieceMap_lie]
  rfl

theorem squareGradedDiagonal_relative_lie (i j : ℕ) (hj : 1 ≤ j)
    (x : F.layer i) (y : F.layer (j + 1)) :
    ⁅F.squareGradedDiagonalPiece i x, F.squareGradedRelativePiece j hj y⁆ =
      F.squareGradedRelativePiece (i + j) (by omega)
        ⟨⁅(x : L), (y : L)⁆, by simpa only [Nat.add_assoc] using F.lie_mem x.property y.property⟩ := by
  change ⁅F.squareFiltration.associatedGradedPieceMap i _,
    F.squareFiltration.associatedGradedPieceMap j _⁆ = _
  rw [F.squareFiltration.associatedGradedPieceMap_lie]
  apply congrArg (F.squareFiltration.associatedGradedPieceMap (i + j))
  apply Subtype.ext
  apply Subtype.ext
  change (⁅(x : L), (y : L)⁆, ⁅(x : L), (0 : L)⁆) = (⁅(x : L), (y : L)⁆, 0)
  rw [lie_zero]

theorem squareGradedRelativePiece_lie_eq_zero (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
    (x : F.layer (i + 1)) (y : F.layer (j + 1)) :
    ⁅F.squareGradedRelativePiece i hi x, F.squareGradedRelativePiece j hj y⁆ = 0 := by
  change ⁅F.squareFiltration.associatedGradedPieceMap i _,
    F.squareFiltration.associatedGradedPieceMap j _⁆ = 0
  rw [F.squareFiltration.associatedGradedPieceMap_lie,
    F.squareFiltration.associatedGradedPieceMap_eq_zero_iff]
  have hxy : ⁅(x : L), (y : L)⁆ ∈ F.layer (i + j + 2) := by
    convert F.lie_mem x.property y.property using 1; congr 1; omega
  change ⁅(x : L), (y : L)⁆ ∈ F.layer (i + j + 1) ∧
    ⁅(0 : L), (0 : L)⁆ ∈ F.layer (i + j + 1) ∧
    ⁅(x : L), (y : L)⁆ - ⁅(0 : L), (0 : L)⁆ ∈ F.layer (i + j + 1 + 1)
  rw [lie_zero, sub_zero]
  exact ⟨F.antitone (by omega) hxy, (F.layer _).zero_mem, hxy⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

def squareGradedRelativeGenerators : Set F.squareFiltration.AssociatedGraded :=
  {z | ∃ (j : ℕ) (hj : 1 ≤ j) (x : F.layer (j + 1)), z = F.squareGradedRelativePiece j hj x}

noncomputable def squareGradedRelativeSubmodule : Submodule ℚ F.squareFiltration.AssociatedGraded :=
  Submodule.span ℚ F.squareGradedRelativeGenerators

theorem squareGradedRelative_lie_eq_zero {x y : F.squareFiltration.AssociatedGraded}
    (hx : x ∈ F.squareGradedRelativeSubmodule) (hy : y ∈ F.squareGradedRelativeSubmodule) :
    ⁅x, y⁆ = 0 := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, hi, a, rfl⟩ := hx
    obtain ⟨j, hj, b, rfl⟩ := hy
    exact F.squareGradedRelativePiece_lie_eq_zero i j hi hj a b
  | zero_left y _ => exact zero_lie y
  | zero_right x _ => exact lie_zero x
  | add_left x y z _ _ _ hx hy => rw [add_lie, hx, hy, add_zero]
  | add_right x y z _ _ _ hx hy => rw [lie_add, hx, hy, add_zero]
  | smul_left r x y _ _ h => rw [smul_lie, h, smul_zero]
  | smul_right r x y _ _ h => rw [lie_smul, h, smul_zero]

noncomputable def squareGradedRelativeSubalgebra : LieSubalgebra ℚ F.squareFiltration.AssociatedGraded :=
  { F.squareGradedRelativeSubmodule with
    lie_mem' := fun hx hy => by
      rw [F.squareGradedRelative_lie_eq_zero hx hy]
      exact F.squareGradedRelativeSubmodule.zero_mem }

theorem squareGradedRelative_diagonal_lie_mem (i : ℕ) (x : F.layer i)
    {y : F.squareFiltration.AssociatedGraded} (hy : y ∈ F.squareGradedRelativeSubmodule) :
    ⁅F.squareGradedDiagonalPiece i x, y⁆ ∈ F.squareGradedRelativeSubmodule := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, b, rfl⟩ := hy
    rw [F.squareGradedDiagonal_relative_lie]
    exact Submodule.subset_span ⟨i + j, by omega, _, rfl⟩
  | zero => rw [lie_zero]; exact F.squareGradedRelativeSubmodule.zero_mem
  | add y z _ _ hy hz =>
    rw [lie_add]
    exact F.squareGradedRelativeSubmodule.add_mem hy hz
  | smul r y _ hy =>
    rw [lie_smul]
    exact F.squareGradedRelativeSubmodule.smul_mem r hy

theorem squareGradedPiece_decomposition (j : ℕ) (hj : 1 ≤ j)
    (x : F.squareFiltration.layer j) :
    F.squareFiltration.associatedGradedPieceMap j x =
      F.squareGradedDiagonalPiece j ⟨x.val.val.2, x.property.2.1⟩ +
      F.squareGradedRelativePiece j hj ⟨x.val.val.1 - x.val.val.2, x.property.2.2⟩ := by
  change F.squareFiltration.associatedGradedPieceMap j x =
    F.squareFiltration.associatedGradedPieceMap j (F.squareDiagonalLayer j _) +
      F.squareFiltration.associatedGradedPieceMap j (F.squareRelativeLayer j hj _)
  rw [← map_add]
  apply congrArg (F.squareFiltration.associatedGradedPieceMap j)
  apply Subtype.ext
  apply Subtype.ext
  change x.val.val = (x.val.val.2, x.val.val.2) + (x.val.val.1 - x.val.val.2, 0)
  apply Prod.ext
  · change x.val.val.1 = x.val.val.2 + (x.val.val.1 - x.val.val.2)
    abel
  · exact (add_zero _).symm

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymbolAbsorptionBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_symbol_rational_closure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ a b' : F.PolynomialSymbolGroup w,
          (fun z => (F.polynomialSymbolBasis b ω hlayers w).repr a.coord z) ∈ denominatorGrid l →
          (fun z => (F.polynomialSymbolBasis b ω hlayers w).repr b'.coord z) ∈ denominatorGrid l →
          (fun z => (F.polynomialSymbolBasis b ω hlayers w).repr (a * b').coord z) ∈ denominatorGrid m) ∧
        (∀ a : F.PolynomialSymbolGroup w,
          (fun z => (F.polynomialSymbolBasis b ω hlayers w).repr a.coord z) ∈ denominatorGrid l →
          (fun z => (F.polynomialSymbolBasis b ω hlayers w).repr (a⁻¹).coord z) ∈ denominatorGrid m) := by
  obtain ⟨K, _, hK⟩ := exists_bch_rational_closure s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.polynomialSymbolBasis b ω hlayers w
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hstruct : ∀ i j k, RationalHeightLE (lieStructureConstants B i j k) H :=
    F.polynomialSymbolBasis_bracket_height b ω hlayers w hH hb
  obtain ⟨m, hm, hmp, hlm, hmul⟩ := hK B H q hq hdim
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hstruct l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  have hpoly : (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  refine ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpoly), hlm, ?_, ?_⟩
  · intro a b' ha hb'
    exact hmul a.coord b'.coord ha hb'
  · intro a ha
    have hneg := denominatorGrid_subset_of_dvd hlm (denominatorGrid_neg l ha)
    change B.equivFun (-a.coord) ∈ denominatorGrid m
    rw [map_neg]
    exact hneg

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

abbrev RealPolynomialSymbol {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ) :=
  ℝ ⊗[ℚ] F.PolynomialSymbol w

abbrev RealPolynomialSymbolGroup {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ) :=
  NilpotentLieBCHGroup (F.RealPolynomialSymbol w) s
    (realification_lowerCentralSeries_eq_bot (F.polynomialSymbol_lowerCentralSeries_eq_bot w))

theorem exists_real_symbol_rational_closure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        (∀ a b' : F.RealPolynomialSymbolGroup w,
          (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr a.coord z)
            ∈ realDenominatorGrid l →
          (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr b'.coord z)
            ∈ realDenominatorGrid l →
          (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr (a * b').coord z)
            ∈ realDenominatorGrid m) ∧
        (∀ a : F.RealPolynomialSymbolGroup w,
          (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr a.coord z)
            ∈ realDenominatorGrid l →
          (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr (a⁻¹).coord z)
            ∈ realDenominatorGrid m) := by
  obtain ⟨C, hC, hbound⟩ := exists_symbol_rational_closure s
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  obtain ⟨m, hm, hmp, hlm, hmul, hinv⟩ :=
    hbound F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_, ?_⟩
  · exact NilpotentLieBCHGroup.realification_grid_mul
      (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.polynomialSymbolBasis b ω hlayers w) l m hl hmul
  · exact NilpotentLieBCHGroup.realification_grid_inv
      (hnil := F.polynomialSymbol_lowerCentralSeries_eq_bot w)
      (F.polynomialSymbolBasis b ω hlayers w) l m hl hinv

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem realPolynomialSymbolBasis_bracket_support (u v z : SymbolBasisIndex w ω)
    (h : ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
      ⁅(F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ u,
        (F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ v⁆ z ≠ 0) :
    u.val.1 + v.val.1 = z.val.1 := by
  classical
  by_contra hn
  apply h
  rw [realLieBasis_structure]
  change (((F.polynomialSymbolBasis b ω hlayers w).repr
    ⁅F.polynomialSymbolBasis b ω hlayers w u,
      F.polynomialSymbolBasis b ω hlayers w v⁆ z : ℚ) : ℝ) = 0
  simp only [F.polynomialSymbolBasis_bracket, hn, ↓reduceIte, Rat.cast_zero]

noncomputable def scaledRealPolynomialSymbolBasis (T : σ → ℝ) (hT : ∀ i, 0 < T i) :
    Basis (SymbolBasisIndex w ω) ℝ (F.RealPolynomialSymbol w) :=
  inverseScaledBasis ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ)
    (fun z => monomialScale T z.val.1) (fun z => monomialScale_pos T hT z.val.1)

theorem scaledRealPolynomialSymbolBasis_repr (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x : F.RealPolynomialSymbol w) (z : SymbolBasisIndex w ω) :
    (F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT).repr x z =
      monomialScale T z.val.1 *
        ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x z :=
  inverseScaledBasis_repr _ _ _ _ _

theorem scaledRealPolynomialSymbolBasis_structure (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (u v z : SymbolBasisIndex w ω) :
    (F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT).repr
      ⁅F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT u,
        F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT v⁆ z =
      (lieStructureConstants (F.polynomialSymbolBasis b ω hlayers w) u v z : ℝ) := by
  apply Eq.trans (inverseScaledBasis_bracket _ _ _ ?_ u v z)
  · exact realLieBasis_structure _ u v z
  · intro i j k h
    have hijk := F.realPolynomialSymbolBasis_bracket_support b ω hlayers w i j k h
    rw [← hijk, monomialScale_add]

theorem scaledRealPolynomialSymbolBasis_bound_iff (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x : F.RealPolynomialSymbol w) (z : SymbolBasisIndex w ω) (M : ℝ) :
    |(F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT).repr x z| ≤ M ↔
      |((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x z| ≤
        M / monomialScale T z.val.1 := by
  rw [F.scaledRealPolynomialSymbolBasis_repr, abs_mul,
    abs_of_pos (monomialScale_pos T hT z.val.1), le_div_iff₀ (monomialScale_pos T hT z.val.1)]
  rw [mul_comm]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

theorem realDenominatorGrid_neg {ι : Type*} (l : ℕ) {x : ι → ℝ}
    (hx : x ∈ realDenominatorGrid l) : -x ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨-z, ?_⟩
  funext i
  have hi := congrFun hz i
  change (z i : ℝ) = (l : ℝ) * x i at hi
  change ((-z i : ℤ) : ℝ) = (l : ℝ) * (-x i)
  rw [Int.cast_neg, hi, mul_neg]

namespace NilpotentLieFiltration

open Module

def SymbolRationalGrid {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (l : ℕ) (g : F.RealPolynomialSymbolGroup w) : Prop :=
  (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr g.coord z)
    ∈ realDenominatorGrid l

theorem symbolRationalGrid_inv {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (l : ℕ) {g : F.RealPolynomialSymbolGroup w}
    (hg : F.SymbolRationalGrid b ω hlayers w l g) :
    F.SymbolRationalGrid b ω hlayers w l g⁻¹ := by
  change (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr (-g.coord) z)
    ∈ realDenominatorGrid l
  have heq : (fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr (-g.coord) z) =
      -(fun z => ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr g.coord z) := by
    funext z
    simp only [map_neg, Finsupp.neg_apply, Pi.neg_apply]
  rw [heq]
  exact realDenominatorGrid_neg l hg

theorem exists_symbol_rational_product_bound (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ rs : List (F.RealPolynomialSymbolGroup w), rs.length ≤ k →
          (∀ r ∈ rs, F.SymbolRationalGrid b ω hlayers w l r) →
          F.SymbolRationalGrid b ω hlayers w m rs.prod := by
  obtain ⟨K, _, hK⟩ := exists_real_bch_rational_product_bound s k
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb l hl hlp
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.polynomialSymbolBasis b ω hlayers w
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hstruct : ∀ i j z, RationalHeightLE (lieStructureConstants B i j z) H :=
    F.polynomialSymbolBasis_bracket_height b ω hlayers w hH hb
  obtain ⟨m, hm, hmp, hlm, hprod⟩ := hK B H q
    (F.polynomialSymbol_lowerCentralSeries_eq_bot w) hq hdim
    (hHp.trans (Real.exp_le_exp.mpr hpq)) hstruct l hl (hlp.trans (Real.exp_le_exp.mpr hpq))
  have hpoly : (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  exact ⟨m, hm, hmp.trans (Real.exp_le_exp.mpr hpoly), hlm, hprod⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

def SymbolSlowBound {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (T : σ → ℝ) (M : ℝ) (g : F.RealPolynomialSymbolGroup w) : Prop :=
  ∀ z : SymbolBasisIndex w ω,
    |((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr g.coord z| ≤
      M / monomialScale T z.val.1

@[simp] theorem symbolSlowBound_inv_iff {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (T : σ → ℝ) (M : ℝ) (g : F.RealPolynomialSymbolGroup w) :
    F.SymbolSlowBound b ω hlayers w T M g⁻¹ ↔ F.SymbolSlowBound b ω hlayers w T M g := by
  simp only [SymbolSlowBound, NilpotentLieBCHGroup.coord_inv, map_neg, Finsupp.neg_apply, abs_neg]

theorem exists_symbol_slow_product_bound (s a k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
      ∀ rs : List (F.RealPolynomialSymbolGroup w), rs.length ≤ k →
      (∀ r ∈ rs, F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + 2) ^ a)) r) →
      F.SymbolSlowBound b ω hlayers w T (Real.exp ((p + C) ^ C)) rs.prod := by
  obtain ⟨K, _, hK⟩ := exists_bch_fixed_product_exp_bound s a k
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C (s + 2)) ^ (s + 2) + Polynomial.C K) ^ K
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hlayers w hw H p hH hp hι hσ hHp hb T hT rs hlen hrs
  let : Fintype (SymbolBasisIndex w ω) :=
    symbolBasisIndexFintype w ω s hw (F.adaptedBasis_weight_le_step b ω hlayers)
  let B := F.polynomialSymbolBasis b ω hlayers w
  let E := F.scaledRealPolynomialSymbolBasis b ω hlayers w T hT
  let q : ℝ := (p + (s + 2)) ^ (s + 2)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    apply (show p ≤ p + (s + 2 : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    simpa only [pow_one] using pow_le_pow_right₀
      (show (1 : ℝ) ≤ p + (s + 2) by have := Nat.cast_nonneg (α := ℝ) s; linarith)
      (show 1 ≤ s + 2 by omega)
  have hdim : (Fintype.card (SymbolBasisIndex w ω) : ℝ) ≤ q :=
    (Nat.cast_le.mpr (symbolBasisIndex_card_le w ω s hw
      (F.adaptedBasis_weight_le_step b ω hlayers))).trans
        (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hstruct : ∀ i j z, algebraMap ℚ ℝ (lieStructureConstants B i j z) = E.repr ⁅E i, E j⁆ z :=
    fun i j z => (F.scaledRealPolynomialSymbolBasis_structure b ω hlayers w T hT i j z).symm
  have hheight : ∀ i j z, RationalHeightLE (lieStructureConstants B i j z) H :=
    F.polynomialSymbolBasis_bracket_height b ω hlayers w hH hb
  have hinput : ∀ r ∈ rs, ∀ z, |E.repr r.coord z| ≤ Real.exp ((q + 2) ^ a) := by
    intro r hr z
    have hscaled := (F.scaledRealPolynomialSymbolBasis_bound_iff b ω hlayers w T hT
      r.coord z (Real.exp ((p + 2) ^ a))).mpr (hrs r hr z)
    exact hscaled.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) a))
  have hpoly : (q + K) ^ K ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  intro z
  apply (F.scaledRealPolynomialSymbolBasis_bound_iff b ω hlayers w T hT
    rs.prod.coord z (Real.exp ((p + C) ^ C))).mp
  exact (hK E (lieStructureConstants B) H q
    (realification_lowerCentralSeries_eq_bot (F.polynomialSymbol_lowerCentralSeries_eq_bot w))
    rs hstruct hq hdim hlen (hHp.trans (Real.exp_le_exp.mpr hpq)) hheight hinput z).trans
      (Real.exp_le_exp.mpr hpoly)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

include hlayers

theorem symbolBasisIndex_monomial_ne_zero (z : SymbolBasisIndex w ω) : z.val.1 ≠ 0 := by
  intro hz
  have hd := z.property
  rw [hz, map_zero] at hd
  have hp := F.adaptedBasis_weight_pos b ω hlayers z.val.2
  omega

theorem symbolSlowBound_log_norm [Fintype (SymbolBasisIndex w ω)]
    (T : σ → ℝ) {R M : ℝ} (hR : 1 ≤ R) (hT : ∀ i, R ≤ T i) (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hlayers w T M g) :
    ‖((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).equivFun g.coord‖ ≤ M / R := by
  apply (pi_norm_le_iff_of_nonneg (div_nonneg hM (zero_le_one.trans hR))).mpr
  intro z
  change |((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr g.coord z| ≤ M / R
  have hscale := le_monomialScale_of_ne_zero T hR hT
    (F.symbolBasisIndex_monomial_ne_zero b ω hlayers w z)
  exact (hg z).trans (div_le_div_of_nonneg_left hM (zero_lt_one.trans_le hR) hscale)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem sub_realGradeTruncation_mem (j : ℕ) (x : ℝ ⊗[ℚ] L) :
    x - basisBelowProjection (b.baseChange ℝ) w j x ∈ F.realification.layer j := by
  change x - basisBelowProjection (b.baseChange ℝ) w j x ∈ (F.realLayer j).toSubmodule
  rw [F.realLayer_eq_span_basis b j {i | j ≤ w i} (hlayers j)]
  exact sub_basisBelowProjection_mem (b.baseChange ℝ) w j x

include hlayers in
theorem realGradeTruncation_eq_iff (j : ℕ) (x y : ℝ ⊗[ℚ] L) :
    basisBelowProjection (b.baseChange ℝ) w j x = basisBelowProjection (b.baseChange ℝ) w j y ↔
      x - y ∈ F.realification.layer j := by
  change _ ↔ x - y ∈ (F.realLayer j).toSubmodule
  rw [F.realLayer_eq_span_basis b j {i | j ≤ w i} (hlayers j)]
  exact basisBelowProjection_eq_iff (b.baseChange ℝ) w j x y

include hlayers in
theorem realGradeTruncation_quotient (j : ℕ) (x : ℝ ⊗[ℚ] L) :
    lieQuotientMap (F.realification.layerIdeal j) (basisBelowProjection (b.baseChange ℝ) w j x) =
      lieQuotientMap (F.realification.layerIdeal j) x := by
  have h := (lieQuotientMap_eq_zero (F.realification.layerIdeal j) _).mpr
    (F.sub_realGradeTruncation_mem b w hlayers j x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

noncomputable def truncateRealGrades (j : ℕ) (g : F.realification.Group) : F.realification.Group :=
  ⟨basisBelowProjection (b.baseChange ℝ) w j g.coord⟩

@[simp] theorem truncateRealGrades_coord (j : ℕ) (g : F.realification.Group) :
    (F.truncateRealGrades b w j g).coord = basisBelowProjection (b.baseChange ℝ) w j g.coord := rfl

include hlayers in
theorem truncateRealGrades_quotient (j : ℕ) (g : F.realification.Group) :
    NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) (F.truncateRealGrades b w j g) =
      NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) g := by
  apply NilpotentLieBCHGroup.ext
  exact F.realGradeTruncation_quotient b w hlayers j g.coord

include hlayers in

theorem truncateRealGrades_mem_of_quotient_mem (U : LieSubalgebra ℝ (ℝ ⊗[ℚ] L))
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U.toSubmodule)
    (j : ℕ) (g : F.realification.Group)
    (hg : NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j) g ∈
      (NilpotentLieBCHGroup.realLieSubgroup (hnil := F.realification.lowerCentralSeries_eq_bot) U).map
        (NilpotentLieBCHGroup.quotientHom (hnil := F.realification.lowerCentralSeries_eq_bot) (F.realification.layerIdeal j))) :
    (F.truncateRealGrades b w j g).coord ∈ U := by
  obtain ⟨u, hu, heq⟩ := Subgroup.mem_map.mp hg
  have hdiff : g.coord - u.coord ∈ F.realification.layer j := by
    apply (lieQuotientMap_eq_zero (F.realification.layerIdeal j) _).mp
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg NilpotentLieBCHGroup.coord heq).symm
  have ht := (F.realGradeTruncation_eq_iff b w hlayers j g.coord u.coord).mpr hdiff
  change basisBelowProjection (b.baseChange ℝ) w j g.coord ∈ U
  rw [ht]
  exact hU.below_mem (b.baseChange ℝ) w U.toSubmodule j u.coord hu

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i})) (v : σ → ℕ)

theorem symbolSlowBound_mono (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M N : ℝ} (hMN : M ≤ N)
    (g : F.RealPolynomialSymbolGroup v) (hg : F.SymbolSlowBound b w hlayers v T M g) :
    F.SymbolSlowBound b w hlayers v T N g := by
  intro z
  exact (hg z).trans (div_le_div_of_nonneg_right hMN (le_of_lt (monomialScale_pos T hT z.val.1)))

theorem symbolRationalGrid_mono {l m : ℕ} (hl : 0 < l) (hlm : l ∣ m)
    (g : F.RealPolynomialSymbolGroup v) (hg : F.SymbolRationalGrid b w hlayers v l g) :
    F.SymbolRationalGrid b w hlayers v m g :=
  realDenominatorGrid_subset_of_dvd hl hlm hg

noncomputable def truncateRealSymbol (j : ℕ) (g : F.RealPolynomialSymbolGroup v) :
    F.RealPolynomialSymbolGroup v :=
  (F.polynomialSymbolFiltration v).truncateRealGrades
    (F.polynomialSymbolBasis b w hlayers v) (fun z => w z.val.2) j g

@[simp] theorem truncateRealSymbol_coord (j : ℕ) (g : F.RealPolynomialSymbolGroup v) :
    (F.truncateRealSymbol b w hlayers v j g).coord =
      basisBelowProjection ((F.polynomialSymbolBasis b w hlayers v).baseChange ℝ)
        (fun z => w z.val.2) j g.coord := rfl

theorem truncateRealSymbol_slow (j : ℕ) (g : F.RealPolynomialSymbolGroup v)
    (T : σ → ℝ) (M : ℝ) (hg : F.SymbolSlowBound b w hlayers v T M g) :
    F.SymbolSlowBound b w hlayers v T M (F.truncateRealSymbol b w hlayers v j g) := by
  intro z
  exact (basisCoordinateProjection_abs_repr_le
    ((F.polynomialSymbolBasis b w hlayers v).baseChange ℝ) {z | w z.val.2 < j} g.coord z).trans (hg z)

theorem truncateRealSymbol_rational (j : ℕ) (g : F.RealPolynomialSymbolGroup v)
    (l : ℕ) (hg : F.SymbolRationalGrid b w hlayers v l g) :
    F.SymbolRationalGrid b w hlayers v l (F.truncateRealSymbol b w hlayers v j g) :=
  basisCoordinateProjection_real_grid ((F.polynomialSymbolBasis b w hlayers v).baseChange ℝ)
    {z | w z.val.2 < j} l g.coord hg

theorem truncateRealSymbol_quotient (j : ℕ) (g : F.RealPolynomialSymbolGroup v) :
    NilpotentLieBCHGroup.quotientHom
        ((F.polynomialSymbolFiltration v).realification.layerIdeal j)
        (F.truncateRealSymbol b w hlayers v j g) =
      NilpotentLieBCHGroup.quotientHom ((F.polynomialSymbolFiltration v).realification.layerIdeal j) g :=
  (F.polynomialSymbolFiltration v).truncateRealGrades_quotient
    (F.polynomialSymbolBasis b w hlayers v) (fun z => w z.val.2)
    (F.polynomialSymbolFiltration_layer b w hlayers v) j g

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ : Type*}

def reindexSymbolBasisIndex (w : σ → ℕ) (ω : ι → ℕ) (e : ι ≃ κ) :
    SymbolBasisIndex w ω ≃ SymbolBasisIndex w (fun k => ω (e.symm k)) where
  toFun z := ⟨(z.val.1, e z.val.2), by simpa only [Equiv.symm_apply_apply] using z.property⟩
  invFun z := ⟨(z.val.1, e.symm z.val.2), z.property⟩
  left_inv z := by apply Subtype.ext; simp only [Equiv.symm_apply_apply]
  right_inv z := by apply Subtype.ext; simp only [Equiv.apply_symm_apply]

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (e : ι ≃ κ)
  (hF' : ∀ j, F.layer j = Submodule.span ℚ ((b.reindex e) '' {k | j ≤ ω (e.symm k)}))
  (w : σ → ℕ)

theorem polynomialSymbolBasis_repr_reindex (x : F.PolynomialSymbol w)
    (z : SymbolBasisIndex w (fun k => ω (e.symm k))) :
    (F.polynomialSymbolBasis (b.reindex e) (fun k => ω (e.symm k)) hF' w).repr x z =
      (F.polynomialSymbolBasis b ω hF w).repr x ((reindexSymbolBasisIndex w ω e).symm z) := by
  obtain ⟨p, rfl⟩ := F.polynomialSymbolMap_surjective w x
  rw [F.polynomialSymbolBasis_repr_map, F.polynomialSymbolBasis_repr_map,
    Basis.repr_reindex_apply]
  rfl

theorem realPolynomialSymbolBasis_repr_reindex (x : F.RealPolynomialSymbol w)
    (z : SymbolBasisIndex w (fun k => ω (e.symm k))) :
    ((F.polynomialSymbolBasis (b.reindex e) (fun k => ω (e.symm k)) hF' w).baseChange ℝ).repr x z =
      ((F.polynomialSymbolBasis b ω hF w).baseChange ℝ).repr x
        ((reindexSymbolBasisIndex w ω e).symm z) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul,
      F.polynomialSymbolBasis_repr_reindex b ω hF e hF' w]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem symbolSlowBound_reindex_iff (T : σ → ℝ) (M : ℝ) (g : F.RealPolynomialSymbolGroup w) :
    F.SymbolSlowBound (b.reindex e) (fun k => ω (e.symm k)) hF' w T M g ↔
      F.SymbolSlowBound b ω hF w T M g := by
  constructor
  · intro hg z
    have hz := hg (reindexSymbolBasisIndex w ω e z)
    rw [F.realPolynomialSymbolBasis_repr_reindex b ω hF e hF' w,
      Equiv.symm_apply_apply] at hz
    exact hz
  · intro hg z
    rw [F.realPolynomialSymbolBasis_repr_reindex b ω hF e hF' w]
    exact hg ((reindexSymbolBasisIndex w ω e).symm z)

theorem symbolRationalGrid_reindex_iff (l : ℕ) (g : F.RealPolynomialSymbolGroup w) :
    F.SymbolRationalGrid (b.reindex e) (fun k => ω (e.symm k)) hF' w l g ↔
      F.SymbolRationalGrid b ω hF w l g := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun z => a (reindexSymbolBasisIndex w ω e z), ?_⟩
    funext z
    have hz := congrFun ha (reindexSymbolBasisIndex w ω e z)
    change (a (reindexSymbolBasisIndex w ω e z) : ℝ) = (l : ℝ) *
      ((F.polynomialSymbolBasis (b.reindex e) (fun k => ω (e.symm k)) hF' w).baseChange ℝ).repr
        g.coord (reindexSymbolBasisIndex w ω e z) at hz
    rw [F.realPolynomialSymbolBasis_repr_reindex b ω hF e hF' w,
      Equiv.symm_apply_apply] at hz
    exact hz
  · rintro ⟨a, ha⟩
    refine ⟨fun z => a ((reindexSymbolBasisIndex w ω e).symm z), ?_⟩
    funext z
    change (a ((reindexSymbolBasisIndex w ω e).symm z) : ℝ) = (l : ℝ) *
      ((F.polynomialSymbolBasis (b.reindex e) (fun k => ω (e.symm k)) hF' w).baseChange ℝ).repr
        g.coord z
    rw [F.realPolynomialSymbolBasis_repr_reindex b ω hF e hF' w]
    exact congrFun ha ((reindexSymbolBasisIndex w ω e).symm z)

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_symbol_slow_mul_inv_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ (T : σ → ℝ), (∀ i, 0 < T i) → ∀ E A : F.RealPolynomialSymbolGroup w,
      F.SymbolSlowBound b ω hF w T (Real.exp (p + 2)) E →
      F.SymbolSlowBound b ω hF w T (Real.exp (p + 2)) A →
      F.SymbolSlowBound b ω hF w T (Real.exp ((p + C) ^ C)) (E * A⁻¹) := by
  obtain ⟨C, hC, hprod⟩ := exists_symbol_slow_product_bound s 1 2
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hc T hT E A hE hA
  have hinputs : ∀ x ∈ [E, A⁻¹], F.SymbolSlowBound b ω hF w T (Real.exp ((p + 2) ^ 1)) x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa only [pow_one] using hE
    · simpa only [pow_one] using (F.symbolSlowBound_inv_iff b ω hF w T _ A).mpr hA
  simpa only [List.prod_cons, List.prod_nil, mul_one] using
    hprod F b ω hF w hw H p hH hp hι hσ hHp hc T hT [E, A⁻¹] (by simp) hinputs

theorem exists_symbol_rational_inv_mul_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (H : ℕ) (p : ℝ), 1 ≤ H → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (b.repr ⁅b i, b j⁆ k) H) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ D R : F.RealPolynomialSymbolGroup w,
          F.SymbolRationalGrid b ω hF w l D → F.SymbolRationalGrid b ω hF w l R →
          F.SymbolRationalGrid b ω hF w m (D⁻¹ * R) := by
  obtain ⟨C, hC, hprod⟩ := exists_symbol_rational_product_bound s 2
  refine ⟨C, hC, ?_⟩
  intro σ ι L _ _ _ _ F b ω hF w hw H p hH hp hι hσ hHp hc l hl hlp
  obtain ⟨m, hm, hmp, hlm, hproducts⟩ := hprod F b ω hF w hw H p hH hp hι hσ hHp hc l hl hlp
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro D R hD hR
  have hinputs : ∀ x ∈ [D⁻¹, R], F.SymbolRationalGrid b ω hF w l x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact F.symbolRationalGrid_inv b ω hF w l hD
    · exact hR
  simpa only [List.prod_cons, List.prod_nil, mul_one] using hproducts [D⁻¹, R] (by simp) hinputs

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeHorizontalLiftBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def absorbedInitialParameter (p : ℝ) : ℝ :=
  3 * p + 1 + (p + 2) ^ 36 + (p + 2) ^ 19

theorem absorbedInitialParameter_bounds {p : ℝ} (hp : 0 ≤ p) :
    p ≤ absorbedInitialParameter p ∧
    Real.exp p + Real.exp p * Real.exp ((p + 2) ^ 19) * Real.exp p ≤
      Real.exp (absorbedInitialParameter p) ∧
    Real.exp p * (Real.exp p * (Real.exp p * Real.exp ((p + 2) ^ 36))) ≤
      Real.exp (absorbedInitialParameter p) := by
  have h19 : 0 ≤ (p + 2) ^ 19 := by positivity
  have h36 : 0 ≤ (p + 2) ^ 36 := by positivity
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ)
  refine ⟨by unfold absorbedInitialParameter; linarith, ?_, ?_⟩
  · calc
      _ = Real.exp p + Real.exp (2 * p + (p + 2) ^ 19) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (2 * p + (p + 2) ^ 19) + Real.exp (2 * p + (p + 2) ^ 19) := by
        gcongr
        linarith
      _ = 2 * Real.exp (2 * p + (p + 2) ^ 19) := (two_mul _).symm
      _ ≤ Real.exp 1 * Real.exp (2 * p + (p + 2) ^ 19) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (1 + (2 * p + (p + 2) ^ 19)) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold absorbedInitialParameter; linarith)
  · rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold absorbedInitialParameter
    linarith

theorem absorbedInitialParameter_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ absorbedInitialParameter p := hp.trans (absorbedInitialParameter_bounds hp).1

theorem exists_absorbedInitialParameter_budget (C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      absorbedInitialParameter p ≤ (p + D) ^ D ∧
      (absorbedInitialParameter p + 2) ^ 2 ≤ (p + D) ^ D ∧
      (absorbedInitialParameter p + C) ^ C ≤ (p + D) ^ D := by
  let P : Polynomial ℕ := 3 * Polynomial.X + 1 + (Polynomial.X + 2) ^ 36 + (Polynomial.X + 2) ^ 19
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (P + (P + 2) ^ 2 + (P + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  have h := hbudget p hp
  change _ ≤ _ at h
  have hsum : absorbedInitialParameter p + (absorbedInitialParameter p + 2) ^ 2 +
      (absorbedInitialParameter p + C) ^ C ≤ (p + D) ^ D := by
    simpa [P, absorbedInitialParameter, Polynomial.eval₂_pow] using h
  have h0 := absorbedInitialParameter_nonneg hp
  have h1 : 0 ≤ (absorbedInitialParameter p + 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (absorbedInitialParameter p + C) ^ C := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def imageDefiningHeight (d n H : ℕ) : ℕ :=
  2 * ((d + 1) * (H * rationalKernelHeight n H) ^ d)

theorem imageDefiningHeight_le_exp (d n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (imageDefiningHeight d n H : ℝ) ≤ Real.exp ((p + 2) ^ 10) := by
  have hK := rationalKernelHeight_le_budget n H hp hn hH
  have hp7 : p ≤ (p + 2) ^ 7 := le_power_budget hp (by decide)
  have hbase : (H : ℝ) * rationalKernelHeight n H ≤ Real.exp ((p + 2) ^ 8) := by
    calc
      _ ≤ Real.exp p * Real.exp ((p + 2) ^ 7) := mul_le_mul hH hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (p + (p + 2) ^ 7) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          p + (p + 2) ^ 7 ≤ 2 * (p + 2) ^ 7 := by linarith
          _ ≤ (p + 2) * (p + 2) ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (p + 2) ^ 8 := by ring
  have hpow : (((H * rationalKernelHeight n H) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
    rw [Nat.cast_pow, Nat.cast_mul]
    apply (pow_le_pow_left₀ (by positivity) hbase d).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      (d : ℝ) * (p + 2) ^ 8 ≤ (p + 2) * (p + 2) ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (p + 2) ^ 9 := by ring
  have hfront : 2 * ((d : ℝ) + 1) ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul htwo ((by linarith : (d : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)) (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  change ((2 * ((d + 1) * (H * rationalKernelHeight n H) ^ d) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  calc
    2 * (((d : ℝ) + 1) * (((H * rationalKernelHeight n H) ^ d : ℕ) : ℝ)) =
        (2 * ((d : ℝ) + 1)) * (((H * rationalKernelHeight n H) ^ d : ℕ) : ℝ) := by ring
    _ ≤ Real.exp (p + 1) * Real.exp ((p + 2) ^ 9) := mul_le_mul hfront hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + 1 + (p + 2) ^ 9) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hp9 : p + 1 ≤ (p + 2) ^ 9 := by
        apply (show p + 1 ≤ p + 2 by linarith).trans
        simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p + 2) (by decide : 1 ≤ 9)
      calc
        p + 1 + (p + 2) ^ 9 ≤ 2 * (p + 2) ^ 9 := by linarith
        _ ≤ (p + 2) * (p + 2) ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (p + 2) ^ 10 := by ring

theorem imageSection_bound_le_exp (d n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (coordinateLipschitzBound d n (rationalKernelHeight n H) : ℝ) ≤ Real.exp ((p + 2) ^ 18) := by
  have hpp := le_power_budget hp (by decide : 1 ≤ 7)
  have h := coordinateLipschitzBound_le_exp d n (rationalKernelHeight n H)
    (by positivity : 0 ≤ (p + 2) ^ 7) (hd.trans hpp) (hn.trans hpp)
    (by exact_mod_cast rationalKernelHeight_le_budget n H hp hn hH)
  exact h.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 7 2))

theorem imageDefiningDenominator_le_exp {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℚ) (d H m : ℕ)
    (hQ : ∀ i j, RationalHeightLE (Q i j) (imageDefiningHeight d (Fintype.card ι) H))
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp p) :
    ((matrixDenominator Q * m : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 48) := by
  have hpp := le_power_budget hp (by decide : 1 ≤ 10)
  have h := matrixDenominator_allowance_le_exp Q m (imageDefiningHeight d (Fintype.card ι) H) hQ
    (by positivity : 0 ≤ (p + 2) ^ 10) (hn.trans hpp) (hn.trans hpp)
    (imageDefiningHeight_le_exp d _ H hp hd hn hH) (hm.trans (Real.exp_le_exp.mpr hpp))
  rw [Nat.mul_comm] at h
  exact h.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 10 4))

theorem imageDefiningRow_bound_le_exp (d n H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((n : ℝ) + 1) * ((imageDefiningHeight d n H : ℝ) + 1) ≤ Real.exp ((p + 2) ^ 24) := by
  have hpp := le_power_budget hp (by decide : 1 ≤ 10)
  have h := coordinateLipschitzBound_le_exp n n (imageDefiningHeight d n H)
    (by positivity : 0 ≤ (p + 2) ^ 10) (hn.trans hpp) (hn.trans hpp)
    (by exact_mod_cast imageDefiningHeight_le_exp d n H hp hd hn hH)
  apply le_trans _ (h.trans (Real.exp_le_exp.mpr (shifted_power_budget_le hp 10 2)))
  change _ ≤ ((n : ℝ) + n + 1) * ((imageDefiningHeight d n H : ℝ) + 1)
  gcongr
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem exists_bchLogMetricConstant_exp_bound (s : ℕ) :
    ∃ Z : ℕ, 2 ≤ Z ∧ ∀ (n H : ℕ) (p : ℝ), 0 ≤ p → (n : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (bchLogMetricConstant s n H 1 : ℝ) ≤ Real.exp ((p + Z) ^ Z + 1) := by
  obtain ⟨Z, hZ, hbox⟩ := exists_bchBoxMetricConstant_exp_bound s 0
  refine ⟨Z, hZ, ?_⟩
  intro n H p hp hn hH
  have h := (bchBoxCoordinateBound_le_bchBoxMetricConstant s n H 1).trans
    (hbox n H 1 p hp hn hH (by simp only [NNReal.coe_one, pow_zero]; exact Real.one_le_exp (by norm_num)))
  change bchBoxCoordinateBound s n H 1 ≤ Real.exp ((p + Z) ^ Z) at h
  change bchBoxCoordinateBound s n H 1 + 1 ≤ _
  have h1 : 1 ≤ Real.exp ((p + Z) ^ Z) := Real.one_le_exp (by positivity)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.exp_pos ((p + Z) ^ Z)]

end Erdos3

end

section

namespace Erdos3

def separationBudget (p : ℝ) : ℝ := (p + 2) ^ 48 + (p + 2) ^ 24 + p + 1

theorem separationBudget_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ separationBudget p := by
  unfold separationBudget
  positivity

theorem separationBudget_small {p D K r : ℝ}
    (hD : D ≤ Real.exp ((p + 2) ^ 48)) (hK : K ≤ Real.exp ((p + 2) ^ 24))
    (hK0 : 0 ≤ K) (hr0 : 0 ≤ r)
    (hr : r ≤ Real.exp p / Real.exp (separationBudget p)) :
    D * K * r < 1 := by
  calc
    D * K * r ≤ Real.exp ((p + 2) ^ 48) * Real.exp ((p + 2) ^ 24) *
        (Real.exp p / Real.exp (separationBudget p)) :=
      mul_le_mul (mul_le_mul hD hK hK0 (Real.exp_nonneg _)) hr hr0 (by positivity)
    _ = Real.exp (-1) := by
      rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold separationBudget
      ring
    _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

theorem exists_separationBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → separationBudget p ≤ (p + C) ^ C := by
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + 2) ^ 48 + (Polynomial.X + 2) ^ 24 + Polynomial.X + 1)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa [separationBudget, Polynomial.eval₂_pow] using h p hp

end Erdos3

end

section

namespace Erdos3

def extractedInitialParameter (p : ℝ) : ℝ := (p + 2) ^ 3 + 3 * p + 3

theorem extractedInitialParameter_controls {p : ℝ} (hp : 0 ≤ p) :
    p ≤ extractedInitialParameter p ∧ 3 * p ≤ extractedInitialParameter p ∧
      (p + 2) ^ 3 ≤ extractedInitialParameter p := by
  have h : 0 ≤ (p + 2) ^ 3 := by positivity
  unfold extractedInitialParameter
  exact ⟨by linarith, by linarith, by linarith⟩

theorem extractedInitialParameter_products {p B C : ℝ} (hp : 0 ≤ p)
    (hB : 0 ≤ B) (hBp : B ≤ Real.exp p) (hC : 0 ≤ C) (hCp : C ≤ Real.exp p)
    (δ l : ℕ) (hδ : (δ : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ B ^ 2) :
    B * C ≤ Real.exp (extractedInitialParameter p) ∧
      ((δ * l : ℕ) : ℝ) ≤ Real.exp (extractedInitialParameter p) := by
  have hq := (extractedInitialParameter_controls hp).2.1
  constructor
  · calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hBp hCp hC (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * (Real.exp p) ^ 2 := by
        apply mul_le_mul hδ _ (Nat.cast_nonneg _) (Real.exp_nonneg _)
        exact hl.trans (pow_le_pow_left₀ hB hBp 2)
      _ = Real.exp (3 * p) := by rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hq

theorem exists_extractedInitialParameter_budget (C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 0 ≤ p →
      separationBudget (extractedInitialParameter p) ≤ (p + D) ^ D ∧
      absorbedInitialParameter (extractedInitialParameter p) ≤ (p + D) ^ D ∧
      (absorbedInitialParameter (extractedInitialParameter p) + 2) ^ 2 ≤ (p + D) ^ D ∧
      (absorbedInitialParameter (extractedInitialParameter p) + C) ^ C ≤ (p + D) ^ D := by
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ 3 + 3 * Polynomial.X + 3
  let A : Polynomial ℕ := 3 * Q + 1 + (Q + 2) ^ 36 + (Q + 2) ^ 19
  let S : Polynomial ℕ := (Q + 2) ^ 48 + (Q + 2) ^ 24 + Q + 1
  obtain ⟨D, hD, hbudget⟩ := exists_natPolynomial_eval_budget
    (S + A + (A + 2) ^ 2 + (A + Polynomial.C C) ^ C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  have hq : 0 ≤ extractedInitialParameter p := hp.trans (extractedInitialParameter_controls hp).1
  have ha := absorbedInitialParameter_nonneg hq
  have hs := separationBudget_nonneg hq
  have h2 : 0 ≤ (absorbedInitialParameter (extractedInitialParameter p) + 2) ^ 2 := sq_nonneg _
  have hc : 0 ≤ (absorbedInitialParameter (extractedInitialParameter p) + C) ^ C := by positivity
  have hsum : separationBudget (extractedInitialParameter p) +
      absorbedInitialParameter (extractedInitialParameter p) +
      (absorbedInitialParameter (extractedInitialParameter p) + 2) ^ 2 +
      (absorbedInitialParameter (extractedInitialParameter p) + C) ^ C ≤ (p + D) ^ D := by
    simpa [Q, A, S, extractedInitialParameter, absorbedInitialParameter, separationBudget,
      Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

theorem exists_native_horizontal_lift_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let Q := (p + a) ^ a
      let P := (Q + 3) ^ 4
      Q ≤ (p + C) ^ C ∧ separationBudget P ≤ (p + C) ^ C ∧
        (P + 2) ^ 3 + (P + 2) ^ 18 + P ≤ (p + C) ^ C ∧
        Q + s * (P + ((P + 2) ^ 3 + (P + 2) ^ 36)) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C a) ^ a
  let P := (Q + 3) ^ 4
  let B := (P + 2) ^ 48 + (P + 2) ^ 24 + P + 1
  let E := (P + 2) ^ 3 + (P + 2) ^ 18 + P
  let M := Q + Polynomial.C s * (P + ((P + 2) ^ 3 + (P + 2) ^ 36))
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Q + B + E + M)
  refine ⟨C, hC, ?_⟩
  intro p hp Q' P'
  have hQ : 0 ≤ Q' := by dsimp only [Q']; positivity
  have hP : 0 ≤ P' := by dsimp only [P']; positivity
  have hB := separationBudget_nonneg hP
  have hE : 0 ≤ (P' + 2) ^ 3 + (P' + 2) ^ 18 + P' := by positivity
  have hM : 0 ≤ Q' + s * (P' + ((P' + 2) ^ 3 + (P' + 2) ^ 36)) := by positivity
  have hsum : Q' + separationBudget P' + ((P' + 2) ^ 3 + (P' + 2) ^ 18 + P') +
      (Q' + s * (P' + ((P' + 2) ^ 3 + (P' + 2) ^ 36))) ≤ (p + C) ^ C := by
    simpa [X, Q, P, B, E, M, Q', P', separationBudget, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hsum, hB, hE, hM],
    by linarith only [hsum, hQ, hE, hM],
    by linarith only [hsum, hQ, hB, hM], by linarith only [hsum, hQ, hB, hE]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MultidegreeCoordinateFreezing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [DecidableEq σ]

def retainedCoordinateWeight (S : Finset σ) (i : σ) : ℕ := if i ∈ S then 1 else 0

def freezeCoordinates (S : Finset σ) (b : σ → ℤ) (x : S → ℤ) (i : σ) : ℤ :=
  if h : i ∈ S then x ⟨i, h⟩ else b i

noncomputable def freezingPolynomial (S : Finset σ) (b : σ → ℤ) (i : σ) :
    MvPolynomial S ℚ :=
  if h : i ∈ S then MvPolynomial.X ⟨i, h⟩ else MvPolynomial.C (b i : ℚ)

theorem freezingPolynomial_support (S : Finset σ) (b : σ → ℤ) (i : σ) :
    freezingPolynomial S b i ∈ weightedSupportLE (fun _ : S => 1) (retainedCoordinateWeight S i) := by
  by_cases hi : i ∈ S
  · simp only [freezingPolynomial, retainedCoordinateWeight, dite_eq_left hi, ite_eq_left hi]
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : S => 1) (Finsupp.single (⟨i, hi⟩ : S) 1) (1 : ℚ)
  · simp only [freezingPolynomial, retainedCoordinateWeight, dite_eq_right hi, ite_eq_right hi]
    exact weightedSupportLE_C _ _ _

theorem freezingPolynomial_eval (S : Finset σ) (b : σ → ℤ) (x : S → ℤ) (i : σ) :
    MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (freezingPolynomial S b i) =
      (freezeCoordinates S b x i : ℚ) := by
  by_cases hi : i ∈ S <;> simp [freezingPolynomial, freezeCoordinates, hi]

theorem retainedCoordinate_degree [Fintype σ] (S : Finset σ) (bound : σ → ℕ) :
    multidegreeWeight (retainedCoordinateWeight S) bound = ∑ i ∈ S, bound i := by
  simp [multidegreeWeight, retainedCoordinateWeight]

namespace MultidegreeLieFiltration

open VectorPolynomial

variable {L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem exists_normalized_frozen_orbit (S : Finset σ) (b : σ → ℤ)
    (p : F.PolynomialOrbit) (a γ : F.Group)
    (hzero : F.polynomialOrbitEval (freezeCoordinates S b 0) p = a * γ) :
    ∃ q : (F.weightedFiltration (retainedCoordinateWeight S)).PolynomialOrbit (fun _ : S => 1),
      (F.weightedFiltration (retainedCoordinateWeight S)).polynomialOrbitEval _ 0 q = 1 ∧
      ∀ x : S → ℤ, F.weightedGroupInclusion (retainedCoordinateWeight S)
        ((F.weightedFiltration (retainedCoordinateWeight S)).polynomialOrbitEval _ x q) =
          a⁻¹ * F.polynomialOrbitEval (freezeCoordinates S b x) p * γ⁻¹ := by
  let r := VectorPolynomial.substitute (freezingPolynomial S b) (p.log F)
  have hr : F.WeightedAdapted (retainedCoordinateWeight S) (fun _ : S => 1) r :=
    F.weightedAdapted_substitute _ _ _ (freezingPolynomial_support S b) (p.adapted F)
  have heval (x : S → ℤ) : (⟨eval (fun i => (x i : ℚ)) r⟩ : F.Group) =
      F.polynomialOrbitEval (freezeCoordinates S b x) p := by
    apply NilpotentLieBCHGroup.ext
    change eval (fun i => (x i : ℚ)) r = _
    simp only [r, eval_substitute, freezingPolynomial_eval, F.polynomialOrbitEval_coord]
  have hz : (⟨eval (fun _ => 0) r⟩ : F.Group) = a * γ := by
    simpa only [Pi.zero_apply, Int.cast_zero] using (heval 0).trans hzero
  refine ⟨F.normalizedWeightedOrbit _ _ (fun _ => by decide) r hr a γ hz,
    F.normalizedWeightedOrbit_zero _ _ (fun _ => by decide) r hr a γ hz, ?_⟩
  intro x
  rw [F.normalizedWeightedOrbit_eval, heval]

theorem exists_frozen_orbit (S : Finset σ) (b : σ → ℤ) (p : F.PolynomialOrbit) :
    ∃ q : (F.weightedFiltration (retainedCoordinateWeight S)).PolynomialOrbit (fun _ : S => 1),
      (F.weightedFiltration (retainedCoordinateWeight S)).polynomialOrbitEval _ 0 q = 1 ∧
      ∀ x : S → ℤ, F.weightedGroupInclusion (retainedCoordinateWeight S)
        ((F.weightedFiltration (retainedCoordinateWeight S)).polynomialOrbitEval _ x q) =
          (F.polynomialOrbitEval (freezeCoordinates S b 0) p)⁻¹ *
            F.polynomialOrbitEval (freezeCoordinates S b x) p := by
  obtain ⟨q, hq, hval⟩ := F.exists_normalized_frozen_orbit S b p
    (F.polynomialOrbitEval (freezeCoordinates S b 0) p) 1 (by rw [mul_one])
  exact ⟨q, hq, fun x => by simpa only [inv_one, mul_one] using hval x⟩

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealGradedSymbolPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module

variable {σ ι R S V : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

noncomputable def mixedCoordinates (b : Basis ι S V) :
    VectorPolynomial σ R V ≃ₗ[R] ((σ →₀ ℕ) × ι) →₀ S :=
  coefficients.trans ((Finsupp.mapRange.linearEquiv (b.repr.restrictScalars R)).trans
    (Finsupp.curryLinearEquiv R).symm)

@[simp] theorem mixedCoordinates_apply (b : Basis ι S V)
    (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) (i : ι) :
    mixedCoordinates b p (α, i) = b.repr (coefficients p α) i := rfl

@[simp] theorem mixedCoordinates_symm_apply (b : Basis ι S V)
    (c : ((σ →₀ ℕ) × ι) →₀ S) (α : σ →₀ ℕ) (i : ι) :
    b.repr (coefficients ((mixedCoordinates b).symm c : VectorPolynomial σ R V) α) i =
      c (α, i) := by
  rw [← mixedCoordinates_apply, LinearEquiv.apply_symm_apply]

noncomputable def ofSupportedCoordinates (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) : (A →₀ S) →ₗ[R] VectorPolynomial σ R V :=
  (mixedCoordinates b).symm.toLinearMap.comp (Finsupp.lmapDomain S R Subtype.val)

@[simp] theorem ofSupportedCoordinates_apply (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) (c : A →₀ S) (z : A) :
    b.repr (coefficients (ofSupportedCoordinates (R := R) b A c) z.val.1) z.val.2 = c z := by
  change mixedCoordinates b ((mixedCoordinates b).symm _) z.val = _
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective c z

theorem ofSupportedCoordinates_apply_of_not_mem (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) (c : A →₀ S) (α : σ →₀ ℕ) (i : ι)
    (h : (α, i) ∉ A) :
    b.repr (coefficients (ofSupportedCoordinates (R := R) b A c) α) i = 0 := by
  change mixedCoordinates b ((mixedCoordinates b).symm _) (α, i) = _
  rw [LinearEquiv.apply_symm_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨z, hz⟩
  exact h (hz ▸ z.property)

noncomputable def supportedCoordinates (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) : VectorPolynomial σ R V →ₗ[R] A →₀ S :=
  (Finsupp.lsubtypeDomain A).comp (mixedCoordinates b).toLinearMap

@[simp] theorem supportedCoordinates_apply (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) (p : VectorPolynomial σ R V) (z : A) :
    supportedCoordinates b A p z = b.repr (coefficients p z.val.1) z.val.2 := rfl

@[simp] theorem supportedCoordinates_ofSupportedCoordinates (b : Basis ι S V)
    (A : Set ((σ →₀ ℕ) × ι)) (c : A →₀ S) :
    supportedCoordinates b A (ofSupportedCoordinates (R := R) b A c) = c := by
  ext z
  exact ofSupportedCoordinates_apply b A c z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

section Linear

variable {σ V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def realificationLinearEquiv :
    (ℝ ⊗[ℚ] VectorPolynomial σ ℚ V) ≃ₗ[ℚ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V) :=
  TensorProduct.leftComm ℚ ℝ (MvPolynomial σ ℚ) V

@[simp] theorem coefficients_realificationLinearEquiv_tmul
    (a : ℝ) (p : VectorPolynomial σ ℚ V) (α : σ →₀ ℕ) :
    coefficients (realificationLinearEquiv (a ⊗ₜ[ℚ] p)) α = a ⊗ₜ[ℚ] coefficients p α := by
  induction p using TensorProduct.inductionOn with
  | tmul f v =>
    change coefficients (f ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] v)) α = _
    rw [coefficients_tmul, coefficients_tmul, TensorProduct.tmul_smul]
  | add p q hp hq =>
    simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hp, hq]

theorem realificationLinearEquiv_eq_zero_iff
    (x : ℝ ⊗[ℚ] VectorPolynomial σ ℚ V) :
    x = 0 ↔ ∀ α, coefficients (realificationLinearEquiv x) α = 0 := by
  constructor
  · rintro rfl α
    simp only [map_zero, Finsupp.zero_apply]
  · intro hx
    apply realificationLinearEquiv.injective
    apply coefficients.injective
    ext α
    simpa only [map_zero, Finsupp.zero_apply] using hx α

end Linear

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

section General

private theorem ring_zero_lie {K : Type*} [LieRing K] (x : K) : ⁅(0 : K), x⁆ = 0 := zero_lie x

private theorem ring_lie_zero {K : Type*} [LieRing K] (x : K) : ⁅x, (0 : K)⁆ = 0 := lie_zero x

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {N : Type*} [LieRing N] [LieAlgebra R N]

noncomputable def lieTensorLeftComm :
    (A ⊗[R] (B ⊗[R] N)) ≃ₗ⁅R⁆ (B ⊗[R] (A ⊗[R] N)) :=
  { TensorProduct.leftComm R A B N with
  map_lie' {x y} := by
    change TensorProduct.leftComm R A B N ⁅x, y⁆ =
      ⁅TensorProduct.leftComm R A B N x, TensorProduct.leftComm R A B N y⁆
    induction x using TensorProduct.inductionOn with
    | tmul a p =>
      induction y using TensorProduct.inductionOn with
      | tmul b q =>
        induction p using TensorProduct.inductionOn with
        | tmul f u =>
          induction q using TensorProduct.inductionOn with
          | tmul g v =>
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.leftComm_tmul]
          | add q r hq hr =>
            rw [TensorProduct.tmul_add, LieRing.lie_add, map_add, hq, hr, map_add, LieRing.lie_add]
        | add p q hp hq =>
          rw [TensorProduct.tmul_add, LieRing.add_lie, map_add, hp, hq, map_add, LieRing.add_lie]
      | add y z hy hz => rw [LieRing.lie_add, map_add, hy, hz, map_add, LieRing.lie_add]
    | add x z hx hz => rw [LieRing.add_lie, map_add, hx, hz, map_add, LieRing.add_lie] }

end General

noncomputable def realificationLieEquiv :
    (ℝ ⊗[ℚ] VectorPolynomial σ ℚ L) ≃ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) :=
  lieTensorLeftComm

@[simp] theorem realificationLieEquiv_tmul_tmul (a : ℝ) (p : MvPolynomial σ ℚ) (v : L) :
    realificationLieEquiv (a ⊗ₜ[ℚ] (p ⊗ₜ[ℚ] v)) = p ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] v) :=
  TensorProduct.leftComm_tmul ℚ _ _ _

@[simp] theorem coefficients_realificationLieEquiv_tmul
    (a : ℝ) (p : VectorPolynomial σ ℚ L) (α : σ →₀ ℕ) :
    coefficients (realificationLieEquiv (a ⊗ₜ[ℚ] p)) α = a ⊗ₜ[ℚ] coefficients p α := by
  induction p using TensorProduct.inductionOn with
  | tmul f v =>
    rw [realificationLieEquiv_tmul_tmul, coefficients_tmul, coefficients_tmul,
      TensorProduct.tmul_smul]
  | add p q hp hq =>
    simp only [TensorProduct.tmul_add, map_add, Finsupp.add_apply, hp, hq]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

theorem eval_realificationLieEquiv_tmul {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (r : ℝ) (p : VectorPolynomial σ ℚ L) (x : σ → ℚ) :
    eval x (realificationLieEquiv (r ⊗ₜ[ℚ] p)) = r ⊗ₜ[ℚ] eval x p := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
    rw [realificationLieEquiv_tmul_tmul, eval_tmul, eval_tmul, TensorProduct.tmul_smul]
  | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

section Linear

variable {σ V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable instance realModule : Module ℝ (VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V)) :=
  (realificationLinearEquiv (σ := σ) (V := V)).symm.toAddEquiv.module ℝ

noncomputable def realificationRealLinearEquiv :
    (ℝ ⊗[ℚ] VectorPolynomial σ ℚ V) ≃ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V) :=
  ((realificationLinearEquiv (σ := σ) (V := V)).symm.toAddEquiv.linearEquiv ℝ).symm

@[simp] theorem realificationRealLinearEquiv_apply
    (x : ℝ ⊗[ℚ] VectorPolynomial σ ℚ V) :
    realificationRealLinearEquiv x = realificationLinearEquiv x := rfl

instance realScalarTower : IsScalarTower ℚ ℝ (VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V)) :=
  LinearEquiv.isScalarTower ℝ (realificationLinearEquiv (σ := σ) (V := V)).symm

theorem coefficients_realification_smul (a : ℝ)
    (x : ℝ ⊗[ℚ] VectorPolynomial σ ℚ V) (α : σ →₀ ℕ) :
    coefficients (realificationLinearEquiv (a • x)) α =
      a • coefficients (realificationLinearEquiv x) α := by
  induction x using TensorProduct.inductionOn with
  | tmul r p =>
    rw [TensorProduct.smul_tmul', coefficients_realificationLinearEquiv_tmul,
      coefficients_realificationLinearEquiv_tmul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    simp only [smul_add, map_add, Finsupp.add_apply, hx, hy]

@[simp] theorem coefficients_smul_real (a : ℝ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V)) (α : σ →₀ ℕ) :
    coefficients (a • P) α = a • coefficients P α := by
  obtain ⟨x, rfl⟩ := realificationRealLinearEquiv.surjective P
  rw [← map_smul, realificationRealLinearEquiv_apply, realificationRealLinearEquiv_apply]
  exact coefficients_realification_smul a x α

noncomputable def realCoefficient (α : σ →₀ ℕ) :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V) →ₗ[ℝ] ℝ ⊗[ℚ] V where
  toFun P := coefficients P α
  map_add' P Q := by simp only [map_add, Finsupp.add_apply]
  map_smul' a P := coefficients_smul_real a P α

@[simp] theorem realCoefficient_apply (α : σ →₀ ℕ)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V)) : realCoefficient α P = coefficients P α := rfl

noncomputable def realMonomial (α : σ →₀ ℕ) :
    (ℝ ⊗[ℚ] V) →ₗ[ℝ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] V) where
  toFun := monomial α
  map_add' x y := by
    apply coefficients.injective
    simp only [coefficients_monomial, map_add, Finsupp.single_add]
  map_smul' a x := by
    apply coefficients.injective
    ext β
    simp only [coefficients_smul_real, coefficients_monomial]
    exact DFunLike.congr_fun (Finsupp.smul_single a α x).symm β

@[simp] theorem realMonomial_apply (α : σ →₀ ℕ) (x : ℝ ⊗[ℚ] V) :
    realMonomial α x = monomial (R := ℚ) α x := rfl

end Linear

section Lie

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realificationLieEquiv_smul (a : ℝ)
    (x : ℝ ⊗[ℚ] VectorPolynomial σ ℚ L) :
    realificationLieEquiv (a • x) = a • realificationLieEquiv x :=
  (realificationRealLinearEquiv (σ := σ) (V := L)).map_smul a x

noncomputable instance realLieAlgebra : LieAlgebra ℝ (VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) where
  lie_smul a P Q := by
    obtain ⟨p, rfl⟩ := realificationLieEquiv.surjective P
    obtain ⟨q, rfl⟩ := realificationLieEquiv.surjective Q
    change ⁅realificationLieEquiv p, a • realificationLieEquiv q⁆ =
      a • ⁅realificationLieEquiv p, realificationLieEquiv q⁆
    rw [← realificationLieEquiv_smul, ← LieEquiv.map_lie, lie_smul,
      realificationLieEquiv_smul, LieEquiv.map_lie]

end Lie

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open Module VectorPolynomial

section BasisCriterion

attribute [local instance 100] LieRing.ofAssociativeRing

theorem linear_map_lie_of_basis {R V W ι : Type*} [CommRing R]
    [LieRing V] [LieAlgebra R V] [LieRing W] [LieAlgebra R W]
    (b : Basis ι R V) (f : V →ₗ[R] W)
    (h : ∀ i j, f ⁅b i, b j⁆ = ⁅f (b i), f (b j)⁆) (x y : V) :
    f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  have he : (LieModule.toEnd R V V).toLinearMap.compr₂ f =
      (LieModule.toEnd R W W).toLinearMap.compl₁₂ f f :=
    LinearMap.ext_basis b b h
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

end BasisCriterion

namespace VectorPolynomial

theorem ofSupportedCoordinates_single {σ ι R S V : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    (b : Basis ι S V) (A : Set ((σ →₀ ℕ) × ι)) (z : A) (c : S) :
    ofSupportedCoordinates (R := R) b A (Finsupp.single z c) =
      monomial z.val.1 (c • b z.val.2) := by
  classical
  apply (mixedCoordinates b).injective
  change mixedCoordinates b ((mixedCoordinates b).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  change Finsupp.mapDomain Subtype.val (Finsupp.single z c) = _
  rw [Finsupp.mapDomain_single]
  apply Finsupp.ext
  rintro ⟨α, i⟩
  rw [mixedCoordinates_apply, coefficients_monomial]
  by_cases hα : z.val.1 = α <;> by_cases hi : z.val.2 = i <;>
    simp [Finsupp.single_apply, Prod.ext_iff, hα, hi]

end VectorPolynomial

namespace NilpotentLieFiltration

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def gradedSymbolPolynomial :
    F.PolynomialSymbol w →ₗ[ℚ] VectorPolynomial σ ℚ F.AssociatedGraded :=
  (ofSupportedCoordinates (F.associatedGradedBasis b ω hlayers)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}).comp
      (F.polynomialSymbolBasis b ω hlayers w).repr.toLinearMap

@[simp] theorem gradedSymbolPolynomial_coefficient (x : F.PolynomialSymbol w)
    (z : SymbolBasisIndex w ω) :
    (F.associatedGradedBasis b ω hlayers).repr
      (coefficients (F.gradedSymbolPolynomial b ω hlayers w x) z.val.1) z.val.2 =
      (F.polynomialSymbolBasis b ω hlayers w).repr x z := by
  dsimp only [gradedSymbolPolynomial, LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize (F.polynomialSymbolBasis b ω hlayers w).repr x = c
  have h := ofSupportedCoordinates_apply (R := ℚ) (F.associatedGradedBasis b ω hlayers)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}
    c z
  convert h using 2

theorem gradedSymbolPolynomial_coefficient_of_ne (x : F.PolynomialSymbol w)
    (α : σ →₀ ℕ) (i : ι) (h : Finsupp.weight w α ≠ ω i) :
    (F.associatedGradedBasis b ω hlayers).repr
      (coefficients (F.gradedSymbolPolynomial b ω hlayers w x) α) i = 0 := by
  dsimp only [gradedSymbolPolynomial, LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize (F.polynomialSymbolBasis b ω hlayers w).repr x = c
  have hh := ofSupportedCoordinates_apply_of_not_mem (R := ℚ) (F.associatedGradedBasis b ω hlayers)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}
    c α i h
  convert hh using 2

@[simp] theorem gradedSymbolPolynomial_basis (z : SymbolBasisIndex w ω) :
    F.gradedSymbolPolynomial b ω hlayers w (F.polynomialSymbolBasis b ω hlayers w z) =
      monomial z.val.1 (F.associatedGradedBasis b ω hlayers z.val.2) := by
  simp only [gradedSymbolPolynomial, LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.repr_self]
  have h := ofSupportedCoordinates_single (R := ℚ) (F.associatedGradedBasis b ω hlayers)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2} z (1 : ℚ)
  simpa only [one_smul] using h

theorem gradedSymbolPolynomial_injective :
    Function.Injective (F.gradedSymbolPolynomial b ω hlayers w) := by
  intro x y hxy
  apply (F.polynomialSymbolBasis b ω hlayers w).repr.injective
  ext z
  rw [← F.gradedSymbolPolynomial_coefficient, ← F.gradedSymbolPolynomial_coefficient, hxy]

theorem gradedSymbolPolynomial_lie_basis (u v : SymbolBasisIndex w ω) :
    F.gradedSymbolPolynomial b ω hlayers w
      ⁅F.polynomialSymbolBasis b ω hlayers w u, F.polynomialSymbolBasis b ω hlayers w v⁆ =
      ⁅F.gradedSymbolPolynomial b ω hlayers w (F.polynomialSymbolBasis b ω hlayers w u),
        F.gradedSymbolPolynomial b ω hlayers w (F.polynomialSymbolBasis b ω hlayers w v)⁆ := by
  classical
  rw [F.gradedSymbolPolynomial_basis, F.gradedSymbolPolynomial_basis, lie_monomial]
  apply coefficients.injective
  ext α
  apply (F.associatedGradedBasis b ω hlayers).repr.injective
  ext i
  rw [coefficients_monomial]
  by_cases hα : u.val.1 + v.val.1 = α
  · subst α
    rw [Finsupp.single_eq_same]
    rw [F.associatedGradedBasis_bracket]
    by_cases hd : Finsupp.weight w (u.val.1 + v.val.1) = ω i
    · have hgrade : ω u.val.2 + ω v.val.2 = ω i := by
        simpa only [map_add, u.property, v.property] using hd
      rw [ite_eq_left hgrade]
      have hc := F.gradedSymbolPolynomial_coefficient b ω hlayers w
        ⁅F.polynomialSymbolBasis b ω hlayers w u, F.polynomialSymbolBasis b ω hlayers w v⁆
        ⟨(u.val.1 + v.val.1, i), hd⟩
      exact hc.trans (by rw [F.polynomialSymbolBasis_bracket, ite_eq_left rfl])
    · have hgrade : ω u.val.2 + ω v.val.2 ≠ ω i := by
        simpa only [map_add, u.property, v.property] using hd
      rw [ite_eq_right hgrade]
      exact F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ _ _ hd
  · rw [Finsupp.single_eq_of_ne (Ne.symm hα), map_zero, Finsupp.zero_apply]
    by_cases hd : Finsupp.weight w α = ω i
    · have hc := F.gradedSymbolPolynomial_coefficient b ω hlayers w
        ⁅F.polynomialSymbolBasis b ω hlayers w u, F.polynomialSymbolBasis b ω hlayers w v⁆
        ⟨(α, i), hd⟩
      exact hc.trans (by rw [F.polynomialSymbolBasis_bracket, ite_eq_right hα])
    · exact F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w _ _ _ hd

noncomputable def gradedSymbolPolynomialLie :
    F.PolynomialSymbol w →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ F.AssociatedGraded where
  toLinearMap := F.gradedSymbolPolynomial b ω hlayers w
  map_lie' {x y} := by
    change F.gradedSymbolPolynomial b ω hlayers w ⁅x, y⁆ =
      ⁅F.gradedSymbolPolynomial b ω hlayers w x, F.gradedSymbolPolynomial b ω hlayers w y⁆
    apply linear_map_lie_of_basis (F.polynomialSymbolBasis b ω hlayers w)
      (F.gradedSymbolPolynomial b ω hlayers w) ?_ x y
    intro u v
    have h := F.gradedSymbolPolynomial_lie_basis b ω hlayers w u v
    convert h using 2

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def realGradedSymbolPolynomial :
    F.RealPolynomialSymbol w →ₗ⁅ℚ⁆ VectorPolynomial σ ℚ (ℝ ⊗[ℚ] F.AssociatedGraded) :=
  VectorPolynomial.realificationLieEquiv.toLieHom.comp
    (LieAlgebra.ExtendScalars.map (AlgHom.id ℚ ℝ) (F.gradedSymbolPolynomialLie b ω hlayers w))

@[simp] theorem realGradedSymbolPolynomial_coefficient_tmul
    (a : ℝ) (x : F.PolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (F.realGradedSymbolPolynomial b ω hlayers w (a ⊗ₜ[ℚ] x)) α =
      a ⊗ₜ[ℚ] coefficients (F.gradedSymbolPolynomial b ω hlayers w x) α := by
  simp only [realGradedSymbolPolynomial, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    LieAlgebra.ExtendScalars.map_apply_tmul, AlgHom.id_apply]
  have he : F.gradedSymbolPolynomialLie b ω hlayers w x = F.gradedSymbolPolynomial b ω hlayers w x := rfl
  rw [he]
  exact coefficients_realificationLieEquiv_tmul a (F.gradedSymbolPolynomial b ω hlayers w x) α

theorem realGradedSymbolPolynomial_coordinate (x : F.RealPolynomialSymbol w)
    (z : SymbolBasisIndex w ω) :
    ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) z.val.1) z.val.2 =
      ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x z := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [F.realGradedSymbolPolynomial_coefficient_tmul, Basis.baseChange_repr_tmul,
      F.gradedSymbolPolynomial_coefficient, Basis.baseChange_repr_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem realGradedSymbolPolynomial_coordinate_of_ne (x : F.RealPolynomialSymbol w)
    (α : σ →₀ ℕ) (i : ι) (h : Finsupp.weight w α ≠ ω i) :
    ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) i = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [F.realGradedSymbolPolynomial_coefficient_tmul, Basis.baseChange_repr_tmul,
      F.gradedSymbolPolynomial_coefficient_of_ne b ω hlayers w x α i h, zero_smul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_zero]

theorem realGradedSymbolPolynomial_injective :
    Function.Injective (F.realGradedSymbolPolynomial b ω hlayers w) := by
  intro x y h
  apply ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.injective
  ext z
  rw [← F.realGradedSymbolPolynomial_coordinate, ← F.realGradedSymbolPolynomial_coordinate, h]

theorem realGradedSymbolPolynomial_map_coefficient {W : Type*} [AddCommGroup W] [Module ℚ W]
    (f : F.AssociatedGraded →ₗ[ℚ] W) (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) :
    coefficients (VectorPolynomial.realificationLinearEquiv
      (((VectorPolynomial.map f).comp (F.gradedSymbolPolynomial b ω hlayers w)).baseChange ℝ x)) α =
      f.baseChange ℝ (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, coefficients_realificationLinearEquiv_tmul,
      LinearMap.comp_apply, coefficients_map, F.realGradedSymbolPolynomial_coefficient_tmul,
      LinearMap.baseChange_tmul]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.QuotientProjectionCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {K V ι κ δ : Type*} [Field K] [AddCommGroup V] [Module K V]

def BasisBlockInvariant (b : Basis ι K V) (c : ι → δ) (U : Submodule K V) : Prop :=
  ∀ d x, x ∈ U → basisCoordinateProjection b {i | c i = d} x ∈ U

theorem sum_basisBlockProjection [Fintype ι] [DecidableEq δ]
    (b : Basis ι K V) (c : ι → δ) (x : V) :
    ∑ d ∈ Finset.univ.image c, basisCoordinateProjection b {i | c i = d} x = x := by
  classical
  apply b.repr.injective
  ext i
  have hi : c i ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  simp only [map_sum, Finsupp.finsetSum_apply, basisCoordinateProjection_repr]
  change (∑ d ∈ Finset.univ.image c, if c i = d then b.repr x i else 0) = b.repr x i
  simp [hi]

noncomputable def blockSpanningFamily (b : Basis ι K V) (c : ι → δ) (v : κ → V) : ι × κ → V :=
  fun z => basisCoordinateProjection b {i | c i = c z.1} (v z.2)

theorem blockSpanningFamily_repr [DecidableEq δ] (b : Basis ι K V) (c : ι → δ) (v : κ → V)
    (z : ι × κ) (i : ι) :
    b.repr (blockSpanningFamily b c v z) i = if c i = c z.1 then b.repr (v z.2) i else 0 := by
  exact basisCoordinateProjection_repr b {i | c i = c z.1} (v z.2) i

theorem blockSpanningFamily_span [Fintype ι] (b : Basis ι K V) (c : ι → δ)
    (U : Submodule K V) (v : κ → V) (hspan : Submodule.span K (Set.range v) = U)
    (hU : BasisBlockInvariant b c U) :
    Submodule.span K (Set.range (blockSpanningFamily b c v)) = U := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    apply hU (c z.1) (v z.2)
    rw [← hspan]
    exact Submodule.subset_span ⟨z.2, rfl⟩
  · rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← sum_basisBlockProjection b c (v j)]
    apply Submodule.sum_mem
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact Submodule.subset_span ⟨(i, j), rfl⟩

theorem blockSpanningFamily_height {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (c : ι → δ) (v : κ → V) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H) :
    ∀ z i, RationalHeightLE (b.repr (blockSpanningFamily b c v z) i) H := by
  classical
  intro z i
  rw [blockSpanningFamily_repr]
  split_ifs
  · exact hv z.2 i
  · exact rationalHeightLE_zero hH

end Erdos3

end

section

namespace Erdos3

open Module

variable {K V W ι κ δ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem basisBlockMap_commutes (e : Basis ι K V) (f : Basis κ K W)
    (c : ι → δ) (d : κ → δ) (T : V →ₗ[K] W)
    (hT : ∀ i j, d j ≠ c i → f.repr (T (e i)) j = 0) (a : δ) (x : V) :
    T (basisCoordinateProjection e {i | c i = a} x) =
      basisCoordinateProjection f {j | d j = a} (T x) := by
  classical
  have he : T.comp (basisCoordinateProjection e {i | c i = a}) =
      (basisCoordinateProjection f {j | d j = a}).comp T := by
    apply e.ext
    intro i
    apply f.repr.injective
    ext j
    by_cases hi : c i = a <;> by_cases hj : d j = a
    · simp [LinearMap.comp_apply, basisCoordinateProjection_basis, basisCoordinateProjection_repr, hi, hj]
    · have hij : d j ≠ c i := fun h => hj (h.trans hi)
      simp [LinearMap.comp_apply, basisCoordinateProjection_basis, basisCoordinateProjection_repr, hi, hj, hT i j hij]
    · have hij : d j ≠ c i := fun h => hi (h.symm.trans hj)
      simp [LinearMap.comp_apply, basisCoordinateProjection_basis, basisCoordinateProjection_repr, hi, hj, hT i j hij]
    · simp [LinearMap.comp_apply, basisCoordinateProjection_basis, basisCoordinateProjection_repr, hi, hj]
  exact DFunLike.congr_fun he x

theorem BasisBlockInvariant.map (e : Basis ι K V) (f : Basis κ K W)
    (c : ι → δ) (d : κ → δ) (T : V →ₗ[K] W)
    (hT : ∀ i j, d j ≠ c i → f.repr (T (e i)) j = 0)
    (U : Submodule K V) (hU : BasisBlockInvariant e c U) :
    BasisBlockInvariant f d (U.map T) := by
  rintro a y ⟨x, hx, rfl⟩
  exact ⟨basisCoordinateProjection e {i | c i = a} x, hU a x hx,
    basisBlockMap_commutes e f c d T hT a x⟩

theorem basisBlockInvariant_ker (e : Basis ι K V) (f : Basis κ K W)
    (c : ι → δ) (d : κ → δ) (T : V →ₗ[K] W)
    (hT : ∀ i j, d j ≠ c i → f.repr (T (e i)) j = 0) :
    BasisBlockInvariant e c (LinearMap.ker T) := by
  intro a x hx
  change T (basisCoordinateProjection e {i | c i = a} x) = 0
  rw [basisBlockMap_commutes e f c d T hT a x, show T x = 0 from hx, map_zero]

theorem BasisBlockInvariant.inf (e : Basis ι K V) (c : ι → δ)
    (U Z : Submodule K V) (hU : BasisBlockInvariant e c U) (hZ : BasisBlockInvariant e c Z) :
    BasisBlockInvariant e c (U ⊓ Z) :=
  fun a x hx => ⟨hU a x hx.1, hZ a x hx.2⟩

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

section Algebra

variable {ι κ μ δ K : Type*} [Semiring K]

noncomputable def matrixBlockPart (r : ι → δ) (c : κ → δ) (A : Matrix ι κ K) : Matrix ι κ K := by
  classical
  exact fun i j => if r i = c j then A i j else 0

theorem matrixBlockPart_eq (r : ι → δ) (c : κ → δ) (A : Matrix ι κ K)
    (hA : ∀ i j, r i ≠ c j → A i j = 0) : matrixBlockPart r c A = A := by
  classical
  ext i j
  by_cases h : r i = c j
  · simp only [matrixBlockPart, h, ↓reduceIte]
  · simp only [matrixBlockPart, h, ↓reduceIte, hA i j h]

theorem matrixBlockPart_off_block (r : ι → δ) (c : κ → δ) (A : Matrix ι κ K)
    (i : ι) (j : κ) (h : r i ≠ c j) : matrixBlockPart r c A i j = 0 := by
  classical
  simp only [matrixBlockPart, h, ↓reduceIte]

theorem matrix_mul_blockPart [Fintype κ] (r : ι → δ) (c : κ → δ) (d : μ → δ)
    (A : Matrix ι κ K) (B : Matrix κ μ K)
    (hA : ∀ i j, r i ≠ c j → A i j = 0) :
    A * matrixBlockPart c d B = matrixBlockPart r d (A * B) := by
  classical
  ext i k
  have hterm (j : κ) :
      A i j * (if c j = d k then B j k else 0) =
        if r i = d k then A i j * B j k else 0 := by
    by_cases hij : r i = c j
    · rw [hij]
      split_ifs <;> simp only [mul_zero]
    · rw [hA i j hij]
      split_ifs <;> simp only [zero_mul]
  simp only [Matrix.mul_apply, matrixBlockPart, hterm]
  by_cases h : r i = d k <;> simp only [h, ↓reduceIte, Finset.sum_const_zero]

theorem matrix_blockPart_mul [Fintype κ] (r : ι → δ) (c : κ → δ) (d : μ → δ)
    (A : Matrix ι κ K) (B : Matrix κ μ K)
    (hB : ∀ j k, c j ≠ d k → B j k = 0) :
    matrixBlockPart r c A * B = matrixBlockPart r d (A * B) := by
  classical
  ext i k
  have hterm (j : κ) :
      (if r i = c j then A i j else 0) * B j k =
        if r i = d k then A i j * B j k else 0 := by
    by_cases hjk : c j = d k
    · rw [hjk]
      split_ifs <;> simp only [zero_mul]
    · rw [hB j k hjk]
      split_ifs <;> simp only [mul_zero]
  simp only [Matrix.mul_apply, matrixBlockPart, hterm]
  by_cases h : r i = d k <;> simp only [h, ↓reduceIte, Finset.sum_const_zero]

theorem matrixBlockPart_image_section [Fintype ι] [Fintype κ]
    (r : ι → δ) (c : κ → δ) (A : Matrix ι κ K) (S : Matrix κ ι K)
    (hA : ∀ i j, r i ≠ c j → A i j = 0) (hS : A * S * A = A) :
    A * matrixBlockPart c r S * A = A := by
  rw [matrix_mul_blockPart r c r A S hA, matrix_blockPart_mul r r c (A * S) A hA,
    hS, matrixBlockPart_eq r c A hA]

end Algebra

theorem exists_bounded_block_image_section {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → δ) (c : κ → δ) (A : Matrix ι κ ℚ)
    (hblock : ∀ i j, r i ≠ c j → A i j = 0) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ S : Matrix κ ι ℚ, A * S * A = A ∧
      (∀ i j, c i ≠ r j → S i j = 0) ∧
      ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight (Fintype.card ι) H) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  refine ⟨matrixBlockPart c r S, matrixBlockPart_image_section r c A S hblock hS,
    matrixBlockPart_off_block c r S, ?_⟩
  intro i j
  by_cases h : c i = r j
  · simpa only [matrixBlockPart, h, ↓reduceIte] using hSH i j
  · simpa only [matrixBlockPart, h, ↓reduceIte] using
      rationalHeightLE_zero (rationalKernelHeight_pos (Fintype.card ι) hH)

end Erdos3

end

section

open scoped Matrix

namespace Erdos3

theorem real_matrix_image_section {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (S : Matrix κ ι ℚ) (hS : A * S * A = A) :
    Matrix.of (fun i j => (A i j : ℝ)) * Matrix.of (fun i j => (S i j : ℝ)) *
      Matrix.of (fun i j => (A i j : ℝ)) = Matrix.of (fun i j => (A i j : ℝ)) := by
  ext i j
  have he := congrArg (fun q : ℚ => (q : ℝ)) (congrFun (congrFun hS i) j)
  simpa only [Matrix.mul_apply, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul] using he

theorem exists_real_span_defining_matrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ Q : Matrix ι ι ℚ,
      (∀ i j, RationalHeightLE (Q i j) (imageDefiningHeight (Fintype.card κ) (Fintype.card ι) H)) ∧
      LinearMap.ker (Matrix.mulVecLin (fun i j => (Q i j : ℝ))) =
        LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
  classical
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_image_section A hH hA
  let Q : Matrix ι ι ℚ := 1 - A * S
  have hSr := real_matrix_image_section A S hS
  have hQr : Matrix.of (fun i j => (Q i j : ℝ)) =
      1 - Matrix.of (fun i j => (A i j : ℝ)) * Matrix.of (fun i j => (S i j : ℝ)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Q, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, hij]
  refine ⟨Q, ?_, ?_⟩
  · intro i j
    have hI : RationalHeightLE ((1 : Matrix ι ι ℚ) i j) 1 := by
      by_cases hij : i = j
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
    have hprod := rationalHeightLE_matrix_mul A S hA hSH i j
    simpa only [Q, Matrix.sub_apply, imageDefiningHeight, mul_one] using hI.sub hprod
  · ext x
    change Matrix.of (fun i j => (Q i j : ℝ)) *ᵥ x = 0 ↔
      ∃ y, Matrix.of (fun i j => (A i j : ℝ)) *ᵥ y = x
    rw [hQr, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    constructor
    · intro hx
      exact ⟨(fun i j => (S i j : ℝ)) *ᵥ x, (sub_eq_zero.mp hx).symm⟩
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSr, sub_self]

theorem real_column_span_mem_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (x : ι → ℝ) :
    x ∈ Submodule.span ℝ (Set.range (fun j i => (A i j : ℝ))) ↔
      x ∈ LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
  have h := congrArg (fun U : Submodule ℝ (ι → ℝ) => x ∈ U)
    (Matrix.range_mulVecLin (Matrix.of (fun i j => (A i j : ℝ))))
  exact (iff_of_eq h).symm

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

theorem imageDefiningHeight_pos (d n H : ℕ) (hH : 1 ≤ H) :
    0 < imageDefiningHeight d n H := by
  have hHp : 0 < H := lt_of_lt_of_le Nat.zero_lt_one hH
  have hK := rationalKernelHeight_pos n hH
  unfold imageDefiningHeight
  positivity

theorem exists_bounded_block_quotient_projection {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → δ) (d : κ → δ) (A : Matrix ι κ ℚ)
    (hblock : ∀ i j, c i ≠ d j → A i j = 0) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ Q : Matrix ι ι ℚ, Q * Q = Q ∧
      LinearMap.ker Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      (∀ i j, c i ≠ c j → Q i j = 0) ∧
      ∀ i j, RationalHeightLE (Q i j) (imageDefiningHeight (Fintype.card κ) (Fintype.card ι) H) := by
  classical
  obtain ⟨S, hS, hSb, hSH⟩ := exists_bounded_block_image_section c d A hblock hH hA
  let Q : Matrix ι ι ℚ := 1 - A * S
  have hId : (A * S) * (A * S) = A * S := by rw [← Matrix.mul_assoc, hS]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hId, sub_self, sub_zero]
  · ext x
    change (1 - A * S) *ᵥ x = 0 ↔ ∃ y, A *ᵥ y = x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    constructor
    · intro hx
      exact ⟨S *ᵥ x, (sub_eq_zero.mp hx).symm⟩
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hS, sub_self]
  · intro i j hij
    have hne : i ≠ j := fun h => hij (congrArg c h)
    have hprod : (A * S) i j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : c i = d k
      · exact (congrArg (fun z : ℚ => A i k * z)
          (hSb k j (fun hkj => hij (hik.trans hkj)))).trans (mul_zero _)
      · exact (congrArg (fun z : ℚ => z * S k j) (hblock i k hik)).trans (zero_mul _)
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, hprod, sub_self]
  · intro i j
    have hI : RationalHeightLE ((1 : Matrix ι ι ℚ) i j) 1 := by
      by_cases hij : i = j
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
    have hp := rationalHeightLE_matrix_mul A S hA hSH i j
    simpa only [Q, Matrix.sub_apply, imageDefiningHeight, mul_one] using hI.sub hp

theorem exists_submodule_block_quotient_projection
    {V ι κ δ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]
    (b : Basis ι ℚ V) (c : ι → δ) (U : Submodule ℚ V) (v : κ → V)
    (hspan : Submodule.span ℚ (Set.range v) = U) (hU : BasisBlockInvariant b c U)
    {H : ℕ} (hH : 1 ≤ H) (hv : ∀ j i, RationalHeightLE (b.repr (v j) i) H) :
    ∃ Q : Matrix ι ι ℚ, Q * Q = Q ∧
      LinearMap.ker Q.mulVecLin = U.map b.equivFun.toLinearMap ∧
      (∀ i j, c i ≠ c j → Q i j = 0) ∧
      ∀ i j, RationalHeightLE (Q i j)
        (imageDefiningHeight (Fintype.card ι * Fintype.card κ) (Fintype.card ι) H) := by
  classical
  let v' := blockSpanningFamily b c v
  let A : Matrix ι (ι × κ) ℚ := fun i j => b.repr (v' j) i
  have hA : ∀ i j, RationalHeightLE (A i j) H :=
    fun i j => blockSpanningFamily_height b c v hH hv j i
  have hAb : ∀ i j, c i ≠ c j.1 → A i j = 0 := by
    intro i j hij
    exact (blockSpanningFamily_repr b c v j i).trans (ite_eq_right hij)
  have he := exists_bounded_block_quotient_projection c (fun j : ι × κ => c j.1) A hAb hH hA
  obtain ⟨Q, hQQ, hker, hblock, hQ⟩ := he
  refine ⟨Q, hQQ, hker.trans ?_, hblock, ?_⟩
  · rw [Matrix.range_mulVecLin, ← blockSpanningFamily_span b c U v hspan hU,
      Submodule.map_span, ← Set.range_comp]
    rfl
  · simpa only [Fintype.card_prod] using hQ

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem exists_real_block_span_defining_matrix {ι κ δ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → δ) (c : κ → δ) (A : Matrix ι κ ℚ)
    (hblock : ∀ i j, r i ≠ c j → A i j = 0) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ Q : Matrix ι ι ℚ,
      (∀ i j, RationalHeightLE (Q i j) (imageDefiningHeight (Fintype.card κ) (Fintype.card ι) H)) ∧
      (∀ i j, r i ≠ r j → Q i j = 0) ∧
      LinearMap.ker (Matrix.mulVecLin (fun i j => (Q i j : ℝ))) =
        LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
  classical
  obtain ⟨S, hS, hSb, hSH⟩ := exists_bounded_block_image_section r c A hblock hH hA
  let Q : Matrix ι ι ℚ := 1 - A * S
  have hSr := real_matrix_image_section A S hS
  have hQr : Matrix.of (fun i j => (Q i j : ℝ)) =
      1 - Matrix.of (fun i j => (A i j : ℝ)) * Matrix.of (fun i j => (S i j : ℝ)) := by
    ext i j
    by_cases hij : i = j <;>
      simp [Q, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, hij]
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i j
    have hI : RationalHeightLE ((1 : Matrix ι ι ℚ) i j) 1 := by
      by_cases hij : i = j
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
      · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
    have hprod := rationalHeightLE_matrix_mul A S hA hSH i j
    simpa only [Q, Matrix.sub_apply, imageDefiningHeight, mul_one] using hI.sub hprod
  · intro i j hij
    have hne : i ≠ j := fun h => hij (congrArg r h)
    have hprod : (A * S) i j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : r i = c k
      · exact (congrArg (fun x : ℚ => A i k * x)
          (hSb k j (fun hkj => hij (hik.trans hkj)))).trans (mul_zero _)
      · exact (congrArg (fun x : ℚ => x * S k j) (hblock i k hik)).trans (zero_mul _)
    simp only [Q, Matrix.sub_apply, Matrix.one_apply, hne, ↓reduceIte, hprod, sub_self]
  · ext x
    change Matrix.of (fun i j => (Q i j : ℝ)) *ᵥ x = 0 ↔
      ∃ y, Matrix.of (fun i j => (A i j : ℝ)) *ᵥ y = x
    rw [hQr, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    constructor
    · intro hx
      exact ⟨(fun i j => (S i j : ℝ)) *ᵥ x, (sub_eq_zero.mp hx).symm⟩
    · rintro ⟨y, rfl⟩
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hSr, sub_self]

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {V ι : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι]
  (b : Basis ι ℚ V) (U : Submodule ℚ V) (Q : Matrix ι ι ℚ)
  (hker : LinearMap.ker Q.mulVecLin = U.map b.equivFun.toLinearMap)

noncomputable def quotientProjectionEquiv :
    (V ⧸ U) ≃ₗ[ℚ] LinearMap.range Q.mulVecLin :=
  (Submodule.Quotient.equiv U (U.map b.equivFun.toLinearMap) b.equivFun rfl).trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans Q.mulVecLin.quotKerEquivRange)

theorem quotientProjectionEquiv_mk (x : V) :
    (quotientProjectionEquiv b U Q hker (U.mkQ x) : ι → ℚ) = Q *ᵥ b.equivFun x := by
  change (Q.mulVecLin.quotKerEquivRange (Submodule.Quotient.mk (b.equivFun x)) : ι → ℚ) = _
  rfl

theorem quotientProjectionEquiv_symm (hQ : Q * Q = Q) (y : LinearMap.range Q.mulVecLin) :
    (quotientProjectionEquiv b U Q hker).symm y = U.mkQ (b.equivFun.symm y.val) := by
  apply (quotientProjectionEquiv b U Q hker).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [quotientProjectionEquiv_mk, LinearEquiv.apply_symm_apply]
  obtain ⟨x, hx⟩ := y.property
  change Q *ᵥ x = y.val at hx
  rw [← hx, Matrix.mulVec_mulVec, hQ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealSymbolRepresentativeSplitting
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_smul_real (g : NilpotentLieBCHGroup L s hnil) (r : ℝ) (x : L) :
    dualAdjoint g (r • x) = r • dualAdjoint g x := by
  let T : L →ₗ[ℚ] L := r • LinearMap.id
  have hT : ∀ a b : L, b ∈ (⊤ : LieIdeal ℚ L) →
      T ⁅a, b⁆ = ⁅(LieHom.id : L →ₗ⁅ℚ⁆ L) a, T b⁆ := by
    intro a b _
    change r • ⁅a, b⁆ = ⁅a, r • b⁆
    exact (lie_smul r a b).symm
  exact (dualLinearLift_adjoint_eq hnil ⊤ LieHom.id T hT g x
    (by trivial) g (r • x) rfl rfl).symm

noncomputable def dualAdjointRealLinearEquiv (g : NilpotentLieBCHGroup L s hnil) :
    L ≃ₗ[ℝ] L :=
  { dualAdjointAddEquiv g with map_smul' := dualAdjoint_smul_real g }

@[simp] theorem dualAdjointRealLinearEquiv_apply
    (g : NilpotentLieBCHGroup L s hnil) (x : L) :
    dualAdjointRealLinearEquiv g x = dualAdjoint g x := rfl

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.NilpotentLieBCHGroup

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  [IsScalarTower ℚ ℝ L] {s : ℕ}
  {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem dualAdjoint_real_mem_of_invariant (U : LieSubalgebra ℚ L) (V : Submodule ℝ L)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (x : L) (hx : x ∈ V) :
    dualAdjoint g x ∈ V :=
  dualAdjoint_mem_of_invariant U (V.restrictScalars ℚ) hUV g hg x hx

noncomputable def invariantRealAdjoint (U : LieSubalgebra ℚ L) (W : Submodule ℝ L)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) : W ≃ₗ[ℝ] W where
  toFun x := ⟨dualAdjoint g x.val, dualAdjoint_real_mem_of_invariant U W hUW g hg x.val x.property⟩
  invFun x := ⟨dualAdjoint g⁻¹ x.val,
    dualAdjoint_real_mem_of_invariant U W hUW g⁻¹ (U.neg_mem hg) x.val x.property⟩
  left_inv x := Subtype.ext (dualAdjoint_inv_cancel g x.val)
  right_inv x := Subtype.ext (dualAdjoint_cancel_inv g x.val)
  map_add' x y := Subtype.ext (dualAdjoint_add g x.val y.val)
  map_smul' r x := Subtype.ext (dualAdjoint_smul_real g r x.val)

@[simp] theorem invariantRealAdjoint_coe (U : LieSubalgebra ℚ L) (W : Submodule ℝ L)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (x : W) :
    (invariantRealAdjoint U W hUW g hg x : L) = dualAdjoint g x.val := rfl

theorem invariantRealAdjoint_map_submodule (U : LieSubalgebra ℚ L) (W V : Submodule ℝ L)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) :
    (V.comap W.subtype).map (invariantRealAdjoint U W hUW g hg).toLinearMap = V.comap W.subtype := by
  apply le_antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact dualAdjoint_real_mem_of_invariant U V hUV g hg x.val hx
  · intro y hy
    refine ⟨(invariantRealAdjoint U W hUW g hg).symm y, ?_, ?_⟩
    · exact dualAdjoint_real_mem_of_invariant U V hUV g⁻¹ (U.neg_mem hg) y.val hy
    · exact (invariantRealAdjoint U W hUW g hg).apply_symm_apply y

noncomputable def invariantRealAdjointQuotient (U : LieSubalgebra ℚ L) (W V : Submodule ℝ L)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) :
    (W ⧸ V.comap W.subtype) ≃ₗ[ℝ] (W ⧸ V.comap W.subtype) :=
  Submodule.Quotient.equiv _ _ (invariantRealAdjoint U W hUW g hg)
    (invariantRealAdjoint_map_submodule U W V hUW hUV g hg)

@[simp] theorem invariantRealAdjointQuotient_mk (U : LieSubalgebra ℚ L) (W V : Submodule ℝ L)
    (hUW : ∀ u ∈ U, ∀ w ∈ W, ⁅u, w⁆ ∈ W)
    (hUV : ∀ u ∈ U, ∀ v ∈ V, ⁅u, v⁆ ∈ V)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g.coord ∈ U) (x : W) :
    invariantRealAdjointQuotient U W V hUW hUV g hg ((V.comap W.subtype).mkQ x) =
      (V.comap W.subtype).mkQ (invariantRealAdjoint U W hUW g hg x) := rfl

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3

open scoped TensorProduct
open NilpotentLieBCHGroup

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  (I : LieIdeal ℚ L)

theorem realification_ideal_intertwining (B : L →ₗ⁅ℚ⁆ M) (T : L →ₗ[ℚ] M)
    (hT : ∀ a b, b ∈ I → T ⁅a, b⁆ = ⁅B a, T b⁆)
    (x y : ℝ ⊗[ℚ] L) (hy : y ∈ I.toSubmodule.baseChange ℝ) :
    T.baseChange ℝ ⁅x, y⁆ = ⁅realificationLieHom B x, T.baseChange ℝ y⁆ := by
  obtain ⟨v, rfl⟩ := hy
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    induction v using TensorProduct.inductionOn with
    | tmul q b =>
      change (r * q) ⊗ₜ[ℚ] T ⁅a, b.val⁆ = (r * q) ⊗ₜ[ℚ] ⁅B a, T b.val⁆
      rw [hT a b.val b.property]
    | add v z hv hz => simp only [map_add, lie_add, hv, hz]
  | add x z hx hz => simp only [map_add, add_lie, hx, hz]

variable {s t : ℕ} (hL : LieModule.lowerCentralSeries ℚ L L s = ⊥)
  (hM : LieModule.lowerCentralSeries ℚ M M t = ⊥)

noncomputable def realIdealAdjoint
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL)) :
    (ℝ ⊗[ℚ] I.toSubmodule) ≃ₗ[ℝ] (ℝ ⊗[ℚ] I.toSubmodule) :=
  (realificationSubmoduleEquiv I.toSubmodule).trans
    ((invariantRealAdjoint ⊤ (I.toSubmodule.baseChange ℝ)
      (fun _ _ _ hy => (I.baseChange ℝ).lie_mem hy) g (by trivial)).trans
        (realificationSubmoduleEquiv I.toSubmodule).symm)

theorem realIdealAdjoint_inclusion
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL))
    (x : ℝ ⊗[ℚ] I.toSubmodule) :
    I.toSubmodule.subtype.baseChange ℝ (realIdealAdjoint I hL g x) =
      dualAdjoint g (I.toSubmodule.subtype.baseChange ℝ x) := by
  change (realificationSubmoduleEquiv I.toSubmodule
    ((realificationSubmoduleEquiv I.toSubmodule).symm
      ((invariantRealAdjoint ⊤ (I.toSubmodule.baseChange ℝ)
        (fun _ _ _ hy => (I.baseChange ℝ).lie_mem hy) g (by trivial))
          (realificationSubmoduleEquiv I.toSubmodule x))) : ℝ ⊗[ℚ] L) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem realIdealMap_adjoint (B : L →ₗ⁅ℚ⁆ M) (f : I.toSubmodule →ₗ[ℚ] M)
    (hf : ∀ a (p : I.toSubmodule),
      f ⟨⁅a, p.val⁆, I.lie_mem p.property⟩ = ⁅B a, f p⁆)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hL))
    (x : ℝ ⊗[ℚ] I.toSubmodule) :
    f.baseChange ℝ (realIdealAdjoint I hL g x) =
      dualAdjoint (realificationMap (hnil := hL) (hM := hM) B g) (f.baseChange ℝ x) := by
  obtain ⟨T, hTf⟩ := f.exists_extend
  have he (p : I.toSubmodule) : T p.val = f p := DFunLike.congr_fun hTf p
  have hT (a b : L) (hb : b ∈ I) : T ⁅a, b⁆ = ⁅B a, T b⁆ := by
    rw [he ⟨⁅a, b⁆, I.lie_mem hb⟩, he ⟨b, hb⟩]
    exact hf a ⟨b, hb⟩
  have hr (y : ℝ ⊗[ℚ] I.toSubmodule) :
      T.baseChange ℝ (I.toSubmodule.subtype.baseChange ℝ y) = f.baseChange ℝ y := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hTf]
  have hx : I.toSubmodule.subtype.baseChange ℝ x ∈ I.toSubmodule.baseChange ℝ := ⟨x, rfl⟩
  let J : LieIdeal ℚ (ℝ ⊗[ℚ] L) :=
    { (I.toSubmodule.baseChange ℝ).restrictScalars ℚ with
      lie_mem := fun {a b} hb => (I.baseChange ℝ).lie_mem hb }
  calc
    _ = T.baseChange ℝ (I.toSubmodule.subtype.baseChange ℝ (realIdealAdjoint I hL g x)) := (hr _).symm
    _ = T.baseChange ℝ (dualAdjoint g (I.toSubmodule.subtype.baseChange ℝ x)) := by
      rw [realIdealAdjoint_inclusion]
    _ = dualAdjoint (realificationMap (hnil := hL) (hM := hM) B g)
        (T.baseChange ℝ (I.toSubmodule.subtype.baseChange ℝ x)) := by
      exact dualLinearLift_adjoint_of_steps (realification_lowerCentralSeries_eq_bot hL)
        (realification_lowerCentralSeries_eq_bot hM) J
        (realLieHomToRat (realificationLieHom B)) ((T.baseChange ℝ).restrictScalars ℚ)
        (realification_ideal_intertwining I B T hT) g _ hx
    _ = _ := by rw [hr]

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

noncomputable def realSymbolRepresentative :
    F.RealPolynomialSymbol w →ₗ[ℚ] VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) where
  toFun x := ofSupportedCoordinates (b.baseChange ℝ)
    {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}
      (((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x)
  map_add' x y := by simp only [map_add]
  map_smul' a x := by
    have h := (((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.restrictScalars ℚ).map_smul a x
    change ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr (a • x) =
      a • ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x at h
    rw [h, map_smul]
    rfl

noncomputable def realSymbolOfPolynomial :
    VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L) →ₗ[ℚ] F.RealPolynomialSymbol w :=
  (((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.symm.restrictScalars ℚ).toLinearMap.comp
    (supportedCoordinates (b.baseChange ℝ)
      {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2})

@[simp] theorem realSymbolRepresentative_coefficient
    (x : F.RealPolynomialSymbol w) (z : SymbolBasisIndex w ω) :
    (b.baseChange ℝ).repr
      (coefficients (F.realSymbolRepresentative b ω hlayers w x) z.val.1) z.val.2 =
      ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x z := by
  dsimp only [realSymbolRepresentative, LinearMap.coe_mk, AddHom.coe_mk]
  generalize ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x = c
  have hc := ofSupportedCoordinates_apply (σ := σ) (ι := ι) (R := ℚ) (S := ℝ) (V := ℝ ⊗[ℚ] L) (b.baseChange ℝ)
        {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}
        c z
  convert hc using 2

theorem realSymbolRepresentative_coefficient_of_ne
    (x : F.RealPolynomialSymbol w) (α : σ →₀ ℕ) (i : ι)
    (h : Finsupp.weight w α ≠ ω i) :
    (b.baseChange ℝ).repr (coefficients (F.realSymbolRepresentative b ω hlayers w x) α) i = 0 := by
  dsimp only [realSymbolRepresentative, LinearMap.coe_mk, AddHom.coe_mk]
  generalize ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr x = c
  have hc := ofSupportedCoordinates_apply_of_not_mem (σ := σ) (ι := ι) (R := ℚ) (S := ℝ) (V := ℝ ⊗[ℚ] L) (b.baseChange ℝ)
        {z : (σ →₀ ℕ) × ι | Finsupp.weight w z.1 = ω z.2}
        c α i h
  convert hc using 2

@[simp] theorem realSymbolOfPolynomial_coordinate
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) (z : SymbolBasisIndex w ω) :
    ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
      (F.realSymbolOfPolynomial b ω hlayers w p) z =
      (b.baseChange ℝ).repr (coefficients p z.val.1) z.val.2 := by
  change (((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr
    (((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.symm _)) z = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem realSymbolOfPolynomial_representative (x : F.RealPolynomialSymbol w) :
    F.realSymbolOfPolynomial b ω hlayers w (F.realSymbolRepresentative b ω hlayers w x) = x := by
  apply ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.injective
  ext z
  rw [F.realSymbolOfPolynomial_coordinate, F.realSymbolRepresentative_coefficient]

include hlayers

theorem real_mem_layer_iff_basis_coordinates (j : ℕ) (v : ℝ ⊗[ℚ] L) :
    v ∈ F.realification.layer j ↔ ∀ i, ¬ j ≤ ω i → (b.baseChange ℝ).repr v i = 0 := by
  change v ∈ (F.realLayer j).toSubmodule ↔ _
  rw [F.realLayer_eq_span_basis b j {i | j ≤ ω i} (hlayers j), basis_mem_span_image_iff]
  rfl

theorem realSymbolRepresentative_adapted (x : F.RealPolynomialSymbol w) :
    F.realification.Adapted w (F.realSymbolRepresentative b ω hlayers w x) := by
  rw [F.realification.adapted_iff_coefficients]
  intro α
  apply (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mpr
  intro i hi
  exact F.realSymbolRepresentative_coefficient_of_ne b ω hlayers w x α i
    (fun h => hi h.le)

theorem realSymbolRepresentative_constant (x : F.RealPolynomialSymbol w) :
    coefficients (F.realSymbolRepresentative b ω hlayers w x) 0 = 0 := by
  apply (b.baseChange ℝ).repr.injective
  ext i
  change (b.baseChange ℝ).repr (coefficients (F.realSymbolRepresentative b ω hlayers w x) 0) i = 0
  apply F.realSymbolRepresentative_coefficient_of_ne
  rw [map_zero]
  exact (F.adaptedBasis_weight_pos b ω hlayers i).ne

noncomputable def realAdaptedSymbolRepresentative (x : F.RealPolynomialSymbol w) :
    F.realification.adaptedLieSubalgebra w :=
  ⟨F.realSymbolRepresentative b ω hlayers w x,
    (F.realification.mem_adaptedSubmodule w _).mpr
      (F.realSymbolRepresentative_adapted b ω hlayers w x)⟩

@[simp] theorem realAdaptedSymbolRepresentative_coe (x : F.RealPolynomialSymbol w) :
    (F.realAdaptedSymbolRepresentative b ω hlayers w x : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) =
      F.realSymbolRepresentative b ω hlayers w x := rfl

theorem realSymbolOfPolynomial_eq_zero_iff
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realSymbolOfPolynomial b ω hlayers w p = 0 ↔
      ∀ α, coefficients (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
        F.realification.layer (Finsupp.weight w α + 1) := by
  constructor
  · intro hp α
    apply (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mpr
    intro i hi
    by_cases he : Finsupp.weight w α = ω i
    · have hc := F.realSymbolOfPolynomial_coordinate b ω hlayers w p ⟨(α, i), he⟩
      rw [hp, map_zero, Finsupp.zero_apply] at hc
      exact hc.symm
    · exact (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp
        (p.property α) i (by omega)
  · intro hp
    apply ((F.polynomialSymbolBasis b ω hlayers w).baseChange ℝ).repr.injective
    ext z
    rw [map_zero, Finsupp.zero_apply, F.realSymbolOfPolynomial_coordinate]
    exact (F.real_mem_layer_iff_basis_coordinates b ω hlayers _ _).mp
      (hp z.val.1) z.val.2 (by have hz := z.property; omega)

theorem realSymbolOfPolynomial_eq_iff_symbolMap_eq
    (p q : F.realification.adaptedLieSubalgebra w) :
    F.realSymbolOfPolynomial b ω hlayers w p = F.realSymbolOfPolynomial b ω hlayers w q ↔
      F.realification.polynomialSymbolMap w p = F.realification.polynomialSymbolMap w q := by
  rw [← sub_eq_zero, ← map_sub]
  change F.realSymbolOfPolynomial b ω hlayers w
    ((p - q : F.realification.adaptedLieSubalgebra w) : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) = 0 ↔ _
  rw [F.realSymbolOfPolynomial_eq_zero_iff b ω hlayers w (p - q),
    F.realification.polynomialSymbolMap_eq_iff]
  rfl

theorem realAdaptedSymbolRepresentative_symbolMap
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realification.polynomialSymbolMap w
      (F.realAdaptedSymbolRepresentative b ω hlayers w
        (F.realSymbolOfPolynomial b ω hlayers w p)) = F.realification.polynomialSymbolMap w p := by
  apply (F.realSymbolOfPolynomial_eq_iff_symbolMap_eq b ω hlayers w _ p).mp
  rw [F.realAdaptedSymbolRepresentative_coe]
  exact F.realSymbolOfPolynomial_representative b ω hlayers w _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

include hF

theorem realBasis_mem_layer (i : ι) : (b.baseChange ℝ) i ∈ F.realification.layer (ω i) := by
  apply (F.real_mem_layer_iff_basis_coordinates b ω hF _ _).mpr
  intro k hk
  have hki : k ≠ i := by rintro rfl; exact hk le_rfl
  rw [Basis.repr_self]
  exact Finsupp.single_eq_of_ne hki

theorem dualAdjoint_realBasis_coordinate (g : F.realification.Group) (i k : ι)
    (hki : ω k ≤ ω i) :
    (b.baseChange ℝ).repr (dualAdjoint g ((b.baseChange ℝ) i)) k =
      (b.baseChange ℝ).repr ((b.baseChange ℝ) i) k := by
  have hd := F.realification.dualAdjoint_sub_mem_next_layer (ω i) g ((b.baseChange ℝ) i)
    (F.realBasis_mem_layer b ω hF i)
  have hz := (F.real_mem_layer_iff_basis_coordinates b ω hF (ω i + 1) _).mp hd k
    (by omega)
  simpa only [map_sub, Finsupp.sub_apply, sub_eq_zero] using hz

theorem dualAdjoint_realMatrix_entry [Fintype ι] [DecidableEq ι]
    (g : F.realification.Group) (i k : ι) (hki : ω k ≤ ω i) :
    LinearMap.toMatrix (b.baseChange ℝ) (b.baseChange ℝ)
      (dualAdjointRealLinearEquiv g).toLinearMap k i = if i = k then 1 else 0 := by
  rw [LinearMap.toMatrix_apply]
  change (b.baseChange ℝ).repr (dualAdjoint g ((b.baseChange ℝ) i)) k = _
  rw [F.dualAdjoint_realBasis_coordinate b ω hF g i k hki]
  exact (b.baseChange ℝ).equivFun_self i k

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (w : σ → ℕ)

theorem realSymbolRepresentative_slow_coefficients (T : σ → ℝ)
    (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hlayers w T M g)
    (α : σ →₀ ℕ) (i : ι) :
    |(b.baseChange ℝ).repr (coefficients (F.realSymbolRepresentative b ω hlayers w g.coord) α) i| ≤
      M / monomialScale T α := by
  by_cases h : Finsupp.weight w α = ω i
  · have hc := F.realSymbolRepresentative_coefficient b ω hlayers w g.coord ⟨(α, i), h⟩
    exact (congrArg abs hc).le.trans (hg ⟨(α, i), h⟩)
  · rw [F.realSymbolRepresentative_coefficient_of_ne b ω hlayers w g.coord α i h, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem realSymbolRepresentative_rational_coefficients (l : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hlayers w l g) :
    (fun z : (σ →₀ ℕ) × ι => (b.baseChange ℝ).repr
      (coefficients (F.realSymbolRepresentative b ω hlayers w g.coord) z.1) z.2)
        ∈ realDenominatorGrid l := by
  classical
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => if h : Finsupp.weight w z.1 = ω z.2 then a ⟨z, h⟩ else 0, ?_⟩
  funext z
  change ((if h : Finsupp.weight w z.1 = ω z.2 then a ⟨z, h⟩ else 0 : ℤ) : ℝ) =
    (l : ℝ) * (b.baseChange ℝ).repr
      (coefficients (F.realSymbolRepresentative b ω hlayers w g.coord) z.1) z.2
  by_cases h : Finsupp.weight w z.1 = ω z.2
  · rw [dite_eq_left h]
    have hc := F.realSymbolRepresentative_coefficient b ω hlayers w g.coord ⟨z, h⟩
    change (b.baseChange ℝ).repr
      (coefficients (F.realSymbolRepresentative b ω hlayers w g.coord) z.1) z.2 = _ at hc
    rw [hc]
    exact congrFun ha ⟨z, h⟩
  · rw [dite_eq_right h, Int.cast_zero,
      F.realSymbolRepresentative_coefficient_of_ne b ω hlayers w g.coord z.1 z.2 h, mul_zero]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

noncomputable def gradedBasisSplitting : F.AssociatedGraded ≃ₗ[ℚ] L :=
  (F.associatedGradedBasis b ω hlayers).repr.trans b.repr.symm

@[simp] theorem gradedBasisSplitting_coordinate (x : F.AssociatedGraded) (i : ι) :
    b.repr (F.gradedBasisSplitting b ω hlayers x) i =
      (F.associatedGradedBasis b ω hlayers).repr x i := by
  simp [gradedBasisSplitting]

theorem gradedBasisSplitting_real_coordinate (x : ℝ ⊗[ℚ] F.AssociatedGraded) (i : ι) :
    (b.baseChange ℝ).repr
      ((F.gradedBasisSplitting b ω hlayers).toLinearMap.baseChange ℝ x) i =
      ((F.associatedGradedBasis b ω hlayers).baseChange ℝ).repr x i := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul]
    exact congrArg (fun q : ℚ => q • a) (F.gradedBasisSplitting_coordinate b ω hlayers x i)
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

variable (w : σ → ℕ)

theorem realSymbolRepresentative_coefficient_splitting (x : F.RealPolynomialSymbol w)
    (α : σ →₀ ℕ) :
    coefficients (F.realSymbolRepresentative b ω hlayers w x) α =
      (F.gradedBasisSplitting b ω hlayers).toLinearMap.baseChange ℝ
        (coefficients (F.realGradedSymbolPolynomial b ω hlayers w x) α) := by
  apply (b.baseChange ℝ).repr.injective
  ext i
  rw [F.gradedBasisSplitting_real_coordinate]
  by_cases h : Finsupp.weight w α = ω i
  · exact (F.realSymbolRepresentative_coefficient b ω hlayers w x ⟨(α, i), h⟩).trans
      (F.realGradedSymbolPolynomial_coordinate b ω hlayers w x ⟨(α, i), h⟩).symm
  · rw [F.realSymbolRepresentative_coefficient_of_ne b ω hlayers w x α i h,
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hlayers w x α i h]

theorem realSymbolRepresentative_eq_map (x : F.RealPolynomialSymbol w) :
    F.realSymbolRepresentative b ω hlayers w x =
      VectorPolynomial.map
        (((F.gradedBasisSplitting b ω hlayers).toLinearMap.baseChange ℝ).restrictScalars ℚ)
        (F.realGradedSymbolPolynomial b ω hlayers w x) := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  exact F.realSymbolRepresentative_coefficient_splitting b ω hlayers w x α

theorem realSymbolRepresentative_eval₂ (x : F.RealPolynomialSymbol w) (t : σ → ℝ) :
    eval₂ t (F.realSymbolRepresentative b ω hlayers w x) =
      (F.gradedBasisSplitting b ω hlayers).toLinearMap.baseChange ℝ
        (eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w x)) := by
  rw [F.realSymbolRepresentative_eq_map, VectorPolynomial.eval₂_map]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MultidegreeCoordinateSplit
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

omit [DecidableEq σ] in
theorem adapted_coefficient_zero_of_coordinate (i : σ) (hi : bound i ≤ 1)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) (a : σ →₀ ℕ) (ha : 1 < a i) :
    coefficients p a = 0 := by
  have hn : ¬(fun j => a j) ≤ bound := by
    intro h
    exact (not_le_of_gt (hi.trans_lt ha)) (h i)
  have h := hp a
  simpa only [F.terminal _ hn, Submodule.mem_bot] using h

theorem adapted_coefficient_mem_coordinate (i : σ) {p : VectorPolynomial σ ℚ L}
    (hp : F.Adapted p) (a : σ →₀ ℕ) (ha : 0 < a i) :
    coefficients p a ∈ F.layer (Pi.single i 1) := by
  apply F.antitone (show Pi.single i 1 ≤ fun j => a j from ?_) (hp a)
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Pi.single_eq_same] using (Nat.succ_le_of_lt ha)
  · simp [hj]

theorem split_substitution_add (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) :
    VectorPolynomial.substitute (splitCoordinatePolynomial i (u + v)) p =
      VectorPolynomial.substitute (splitCoordinatePolynomial i u) p +
      VectorPolynomial.substitute (splitCoordinatePolynomial i v) p -
      VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p :=
  substitute_update_add _ i u v p (F.adapted_coefficient_zero_of_coordinate i hi hp)

theorem split_substitution_sub_mem_coordinate (i : σ)
    (u v : MvPolynomial (Option σ) ℚ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p)
    (a : Option σ →₀ ℕ) :
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p -
      VectorPolynomial.substitute (splitCoordinatePolynomial i v) p) a ∈ F.layer (Pi.single i 1) :=
  coefficients_substitute_update_sub_mem (F.layer (Pi.single i 1)) _ i u v p
    (F.adapted_coefficient_mem_coordinate i hp) a

theorem split_substitution_adapted (i : σ) (u : MvPolynomial (Option σ) ℚ)
    (hu : u ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) :
    F.ordinary.Adapted (fun _ : Option σ => 1)
      (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p) :=
  F.ordinary.adapted_substitute (fun _ => 1) (fun _ => 1) _
    (splitCoordinatePolynomial_support i u hu) (F.adapted_ordinary hp)

theorem split_substitution_zero_weighted (i : σ)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) :
    F.WeightedAdapted (omittedCoordinateWeight i) (fun _ : Option σ => 1)
      (VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p) :=
  F.weightedAdapted_substitute _ _ _ (splitCoordinatePolynomial_zero_support i) hp

theorem split_substitution_sub_mem_active (i : σ)
    (u : MvPolynomial (Option σ) ℚ) (hu : u ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) (a : Option σ →₀ ℕ) :
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p -
      VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p) a ∈
        F.coordinateActiveLayer i (Finsupp.weight (fun _ : Option σ => 1) a) := by
  refine ⟨F.split_substitution_sub_mem_coordinate i u 0 hp a, ?_⟩
  rw [map_sub, Finsupp.sub_apply]
  exact (F.ordinary.layer _).sub_mem
    ((F.ordinary.adapted_iff_coefficients _ _).mp (F.split_substitution_adapted i u hu hp) a)
    ((F.ordinary.adapted_iff_coefficients _ _).mp
      (F.split_substitution_adapted i 0 (Submodule.zero_mem _) hp) a)

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AdditiveTriplePolynomialRestriction
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open VectorPolynomial

variable {σ τ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem additiveTriple_coefficients_mem (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (a : τ →₀ ℕ) :
    coefficients q a ∈ F.additiveTripleSubalgebra i hi c hc := by
  by_cases ha : a = 0
  · rw [ha, hq0]
    exact (F.additiveTripleSubalgebra i hi c hc).zero_mem
  · have hpos : 0 < Finsupp.weight w a :=
      NilpotentLieFiltration.positive_weight_of_ne_zero w hw ha
    exact F.additiveTripleLayer_antitone i c (Nat.succ_le_of_lt hpos) (hq a)

noncomputable def restrictAdditiveTriplePolynomial (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    VectorPolynomial τ ℚ (F.additiveTripleSubalgebra i hi c hc) :=
  restrictCoefficients (F.additiveTripleSubalgebra i hi c hc).toSubmodule q
    (F.additiveTriple_coefficients_mem i hi c hc w hw q hq hq0)

theorem restrictAdditiveTriplePolynomial_adapted (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    (F.additiveTripleFiltration i hi c hc).Adapted w
      (F.restrictAdditiveTriplePolynomial i hi c hc w hw q hq hq0) := by
  apply ((F.additiveTripleFiltration i hi c hc).adapted_iff_coefficients w _).mpr
  intro a
  change (coefficients (F.restrictAdditiveTriplePolynomial i hi c hc w hw q hq hq0) a : L × L × L) ∈
    F.additiveTripleLayer i c (Finsupp.weight w a)
  rw [restrictAdditiveTriplePolynomial, coefficients_restrictCoefficients]
  exact hq a

theorem restrictAdditiveTriplePolynomial_eval (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (x : τ → ℚ) :
    (eval (V := F.additiveTripleSubalgebra i hi c hc) x
      (F.restrictAdditiveTriplePolynomial i hi c hc w hw q hq hq0) : L × L × L) = eval x q :=
  eval_restrictCoefficients (F.additiveTripleSubalgebra i hi c hc).toSubmodule q
    (F.additiveTriple_coefficients_mem i hi c hc w hw q hq hq0) x

noncomputable def restrictAdditiveTripleOrbit (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) : (F.additiveTripleFiltration i hi c hc).PolynomialOrbit w :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (F.restrictAdditiveTriplePolynomial i hi c hc w hw q hq hq0)
    (F.restrictAdditiveTriplePolynomial_adapted i hi c hc w hw q hq hq0)

theorem restrictAdditiveTripleOrbit_eval (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) (x : τ → ℤ) :
    (((F.additiveTripleFiltration i hi c hc).polynomialOrbitEval w x
      (F.restrictAdditiveTripleOrbit i hi c hc w hw q hq hq0)).coord : L × L × L) =
      eval (fun j => (x j : ℚ)) q :=
  F.restrictAdditiveTriplePolynomial_eval i hi c hc w hw q hq hq0 _

theorem restrictAdditiveTripleOrbit_zero (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    (F.additiveTripleFiltration i hi c hc).polynomialOrbitEval w 0
      (F.restrictAdditiveTripleOrbit i hi c hc w hw q hq hq0) = 1 := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change (((F.additiveTripleFiltration i hi c hc).polynomialOrbitEval w 0
    (F.restrictAdditiveTripleOrbit i hi c hc w hw q hq hq0)).coord : L × L × L) = 0
  rw [F.restrictAdditiveTripleOrbit_eval]
  simpa only [Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using hq0

theorem exists_additiveTripleOrbit_of_coefficients (i : σ) (hi : bound i ≤ 1)
    (c : σ → ℕ) (hc : ∀ j, c j ≤ 1) (w : τ → ℕ) (hw : ∀ j, 0 < w j)
    (q : VectorPolynomial τ ℚ (L × L × L))
    (hq : ∀ a, coefficients q a ∈ F.additiveTripleLayer i c (Finsupp.weight w a))
    (hq0 : coefficients q 0 = 0) :
    ∃ g : (F.additiveTripleFiltration i hi c hc).PolynomialOrbit w,
      (F.additiveTripleFiltration i hi c hc).polynomialOrbitEval w 0 g = 1 ∧
      ∀ x : τ → ℤ,
        (((F.additiveTripleFiltration i hi c hc).polynomialOrbitEval w x g).coord : L × L × L) =
          eval (fun j => (x j : ℚ)) q :=
  ⟨F.restrictAdditiveTripleOrbit i hi c hc w hw q hq hq0,
    F.restrictAdditiveTripleOrbit_zero i hi c hc w hw q hq hq0,
    F.restrictAdditiveTripleOrbit_eval i hi c hc w hw q hq hq0⟩

end Erdos3.MultidegreeLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DilationPairPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

namespace VectorPolynomial

variable {σ L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def dilationPair (w : σ → ℕ) (q : ℚ) (p : VectorPolynomial σ ℚ L) :
    VectorPolynomial σ ℚ (L × L) := pair (weightedDilation w q p) p

@[simp] theorem coefficients_dilationPair (w : σ → ℕ) (q : ℚ)
    (p : VectorPolynomial σ ℚ L) (a : σ →₀ ℕ) :
    coefficients (dilationPair w q p) a =
      (q ^ Finsupp.weight w a • coefficients p a, coefficients p a) := by
  simp only [dilationPair, coefficients_pair, coefficients_weightedDilation]

theorem eval_dilationPair (w : σ → ℕ) (q : ℚ) (p : VectorPolynomial σ ℚ L) (x : σ → ℚ) :
    eval x (dilationPair w q p) = (eval (fun i => q ^ w i * x i) p, eval x p) := by
  simp only [dilationPair, eval_pair, eval_weightedDilation]

end VectorPolynomial

namespace NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

theorem dilationPair_coefficients (w : σ → ℕ) (q : ℚ)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted w p) (a : σ →₀ ℕ) :
    coefficients (dilationPair w q p) a ∈ F.dilationPairLayer q (Finsupp.weight w a) := by
  rw [coefficients_dilationPair, F.mem_dilationPairLayer]
  have ha := (F.adapted_iff_coefficients w p).mp hp a
  exact ⟨(F.layer _).smul_mem _ ha, ha, by simp⟩

theorem exists_dilationPair_orbit (w : σ → ℕ) (hw : ∀ i, 0 < w i) (q : ℚ)
    (p : VectorPolynomial σ ℚ L) (hp : F.Adapted w p) (hp0 : coefficients p 0 = 0) :
    ∃ g : (F.dilationPairFiltration q).PolynomialOrbit w,
      (F.dilationPairFiltration q).polynomialOrbitEval w 0 g = 1 ∧
      ∀ x : σ → ℤ,
        (((F.dilationPairFiltration q).polynomialOrbitEval w x g).coord : L × L) =
          (eval (fun i => q ^ w i * (x i : ℚ)) p, eval (fun i => (x i : ℚ)) p) := by
  obtain ⟨g, hg0, hg⟩ := F.exists_dilationPairOrbit_of_coefficients q w hw (dilationPair w q p)
    (F.dilationPair_coefficients w q hp) (by simp only [coefficients_dilationPair, hp0, smul_zero]; rfl)
  exact ⟨g, hg0, fun x => (hg x).trans (eval_dilationPair w q p _)⟩

theorem exists_integer_dilationPair_orbit (w : σ → ℕ) (hw : ∀ i, 0 < w i) (q : ℤ)
    (p : F.PolynomialOrbit w) (hp0 : F.polynomialOrbitEval w 0 p = 1) :
    ∃ g : (F.dilationPairFiltration (q : ℚ)).PolynomialOrbit w,
      (F.dilationPairFiltration (q : ℚ)).polynomialOrbitEval w 0 g = 1 ∧
      ∀ x : σ → ℤ,
        (((F.dilationPairFiltration (q : ℚ)).polynomialOrbitEval w x g).coord : L × L) =
          ((F.polynomialOrbitEval w (fun i => q ^ w i * x i) p).coord,
            (F.polynomialOrbitEval w x p).coord) := by
  have hz : coefficients p.log 0 = 0 := by
    have h := congrArg NilpotentLieBCHGroup.coord hp0
    simpa only [F.polynomialOrbitEval_coord, NilpotentLieBCHGroup.coord_one,
      Pi.zero_apply, Int.cast_zero, eval_zero_eq_coefficient] using h
  obtain ⟨g, hg0, hg⟩ := F.exists_dilationPair_orbit w hw (q : ℚ) p.log p.adapted hz
  exact ⟨g, hg0, fun x => by
    simpa only [F.polynomialOrbitEval_coord, Int.cast_mul, Int.cast_pow] using hg x⟩

end NilpotentLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MultiaffineTriplePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

namespace VectorPolynomial

variable {σ V : Type*} [DecidableEq σ] [AddCommGroup V] [Module ℚ V]

noncomputable def splitTriple (i : σ) (u v : MvPolynomial (Option σ) ℚ)
    (p : VectorPolynomial σ ℚ V) : VectorPolynomial (Option σ) ℚ (V × V × V) :=
  pair (substitute (splitCoordinatePolynomial i (u + v)) p)
    (pair (substitute (splitCoordinatePolynomial i u) p)
      (substitute (splitCoordinatePolynomial i v) p))

theorem eval_splitTriple (i : σ) (u v : MvPolynomial (Option σ) ℚ)
    (p : VectorPolynomial σ ℚ V) (x : Option σ → ℚ) :
    eval x (splitTriple i u v p) =
      (eval (Function.update (fun j => x (some j)) i (MvPolynomial.aeval (R := ℚ) x (u + v))) p,
       eval (Function.update (fun j => x (some j)) i (MvPolynomial.aeval (R := ℚ) x u)) p,
       eval (Function.update (fun j => x (some j)) i (MvPolynomial.aeval (R := ℚ) x v)) p) := by
  simp only [splitTriple, eval_pair, eval_substitute, splitCoordinatePolynomial_eval]

theorem splitTriple_zero (i : σ) (u v : MvPolynomial (Option σ) ℚ)
    (p : VectorPolynomial σ ℚ V) (hp : coefficients p 0 = 0)
    (hu : MvPolynomial.aeval (R := ℚ) (fun _ : Option σ => (0 : ℚ)) u = 0)
    (hv : MvPolynomial.aeval (R := ℚ) (fun _ : Option σ => (0 : ℚ)) v = 0) :
    coefficients (splitTriple i u v p) 0 = 0 := by
  rw [← eval_zero_eq_coefficient, eval_splitTriple]
  simp only [map_add, hu, hv, add_zero, Function.update_eq_self, eval_zero_eq_coefficient, hp]
  rfl

end VectorPolynomial

namespace MultidegreeLieFiltration

open VectorPolynomial

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)

theorem splitTriple_neutral (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p)
    (a : Option σ →₀ ℕ) :
    tripleNeutral (coefficients (splitTriple i u v p) a) =
      coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p) a := by
  have h := congrArg (fun q => coefficients q a) (F.split_substitution_add i hi u v hp)
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at h
  simp only [splitTriple, coefficients_pair]
  change coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p) a +
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i v) p) a -
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i (u + v)) p) a = _
  rw [h]
  abel

theorem splitTriple_left (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p)
    (a : Option σ →₀ ℕ) :
    tripleLeft (coefficients (splitTriple i u v p) a) =
      coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p -
        VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p) a := by
  have h := congrArg (fun q => coefficients q a) (F.split_substitution_add i hi u v hp)
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at h
  simp only [splitTriple, coefficients_pair, map_sub, Finsupp.sub_apply]
  change coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i (u + v)) p) a -
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i v) p) a = _
  rw [h]
  abel

theorem splitTriple_right (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ) {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p)
    (a : Option σ →₀ ℕ) :
    tripleRight (coefficients (splitTriple i u v p) a) =
      coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i v) p -
        VectorPolynomial.substitute (splitCoordinatePolynomial i 0) p) a := by
  have h := congrArg (fun q => coefficients q a) (F.split_substitution_add i hi u v hp)
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at h
  simp only [splitTriple, coefficients_pair, map_sub, Finsupp.sub_apply]
  change coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i (u + v)) p) a -
    coefficients (VectorPolynomial.substitute (splitCoordinatePolynomial i u) p) a = _
  rw [h]
  abel

theorem splitTriple_coefficient_mem (i : σ) (hi : bound i ≤ 1)
    (u v : MvPolynomial (Option σ) ℚ)
    (hu : u ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    (hv : v ∈ weightedSupportLE (fun _ : Option σ => 1) 1)
    {p : VectorPolynomial σ ℚ L} (hp : F.Adapted p) (a : Option σ →₀ ℕ) :
    coefficients (splitTriple i u v p) a ∈
      F.additiveTripleLayer i (omittedCoordinateWeight i) (Finsupp.weight (fun _ : Option σ => 1) a) := by
  rw [F.mem_additiveTripleLayer, F.splitTriple_neutral i hi u v hp,
    F.splitTriple_left i hi u v hp, F.splitTriple_right i hi u v hp]
  exact ⟨F.split_substitution_zero_weighted i hp a,
    F.split_substitution_sub_mem_active i u hu hp a,
    F.split_substitution_sub_mem_active i v hv hp a⟩

end MultidegreeLieFiltration

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ImageCoverBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def imageLatticeLogBudget (K : ℕ) (p : ℝ) : ℝ :=
  K + (p + 2) ^ 4 + 2 * p + (p + 2) ^ 9

theorem imageLatticeLogBudget_nonneg (K : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ imageLatticeLogBudget K p := by unfold imageLatticeLogBudget; positivity

theorem imageLatticeBound_le_exp (K d n H l m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp p) :
    ((K * H ^ (n ^ 3) * (m * (l * rationalKernelHeight n H ^ (d * n))) : ℕ) : ℝ) ≤
      Real.exp (imageLatticeLogBudget K p) := by
  have hK : (K : ℝ) ≤ Real.exp K := by linarith [Real.add_one_le_exp (K : ℝ)]
  have hpow : ((H ^ (n ^ 3) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 4) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _).trans
    rw [← Real.exp_nat_mul, Nat.cast_pow]
    apply Real.exp_le_exp.mpr
    calc
      (n : ℝ) ^ 3 * p ≤ (p + 2) ^ 3 * (p + 2) := by gcongr <;> linarith
      _ = _ := by ring
  have hkernel := rationalKernelHeight_le_budget n H hp hn hH
  have hpowK : ((rationalKernelHeight n H ^ (d * n) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hkernel _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul]
    apply Real.exp_le_exp.mpr
    calc
      (d : ℝ) * n * (p + 2) ^ 7 ≤ (p + 2) * (p + 2) * (p + 2) ^ 7 := by gcongr <;> linarith
      _ = _ := by ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ Real.exp K * Real.exp ((p + 2) ^ 4) *
        (Real.exp p * (Real.exp p * Real.exp ((p + 2) ^ 9))) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; unfold imageLatticeLogBudget; congr 1; ring

theorem exists_image_cover_reconstruction_budget (K C : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      let q := 2 * p + imageLatticeLogBudget K p
      q ≤ (p + N) ^ N ∧ p * (p + imageLatticeLogBudget K p) ≤ (p + N) ^ N ∧
        (q + C) ^ C ≤ (p + N) ^ N := by
  let L : Polynomial ℕ := Polynomial.C K + (Polynomial.X + 2) ^ 4 +
    2 * Polynomial.X + (Polynomial.X + 2) ^ 9
  let q : Polynomial ℕ := 2 * Polynomial.X + L
  let P : Polynomial ℕ := q + Polynomial.X * (Polynomial.X + L) + (q + Polynomial.C C) ^ C
  obtain ⟨N, hN, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨N, hN, ?_⟩
  intro p hp
  have hlog := imageLatticeLogBudget_nonneg K hp
  have hq : 0 ≤ 2 * p + imageLatticeLogBudget K p := by positivity
  have hidx : 0 ≤ p * (p + imageLatticeLogBudget K p) := by positivity
  have hcost : 0 ≤ (2 * p + imageLatticeLogBudget K p + C) ^ C := by positivity
  have heq : P.eval₂ (Nat.castRingHom ℝ) p = (2 * p + imageLatticeLogBudget K p) +
      p * (p + imageLatticeLogBudget K p) + (2 * p + imageLatticeLogBudget K p + C) ^ C := by
    simp [P, q, L, imageLatticeLogBudget, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow]
  have hb := hbound p hp
  rw [heq] at hb
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

end Erdos3

end

end OAI
end

