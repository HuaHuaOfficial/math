import Conjectures.Erdos.ProgressionsPort.G0011
import Conjectures.Erdos.ProgressionsPort.G0014

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedAtomEnergy
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

variable {Ω ι : Type*}
  [Fintype Ω] [DecidableEq Ω]

namespace FaceRegularityState

noncomputable def familyEnergy [Fintype ι]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ) : ℝ :=
  ∑ i, S.energy (f i)

def IsFamilyRegularAgainst
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) : Prop :=
  ∀ i, S.IsRegularAgainst (f i) cuts ε

theorem familyEnergy_nonneg [Fintype ι]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ) :
    0 ≤ S.familyEnergy f := by
  unfold familyEnergy
  exact Finset.sum_nonneg fun i _ =>
    partitionEnergy_nonneg S.partition (f i)

theorem familyEnergy_le_card [Fintype ι] [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (hf0 : ∀ i x, 0 ≤ f i x)
    (hf1 : ∀ i x, f i x ≤ 1) :
    S.familyEnergy f ≤ (Fintype.card ι : ℝ) := by
  unfold familyEnergy
  calc
    (∑ i, S.energy (f i)) ≤ ∑ _i : ι, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact partitionEnergy_le_one S.partition
        (hf0 i) (hf1 i)
    _ = (Fintype.card ι : ℝ) := by simp

theorem familyEnergy_mono [Fintype ι]
    (S T : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (hTS : T.partition ≤ S.partition) :
    S.familyEnergy f ≤ T.familyEnergy f := by
  unfold familyEnergy
  apply Finset.sum_le_sum
  intro i _
  exact partitionEnergy_mono T.partition S.partition
    hTS (f i)

theorem familyEnergy_refineBy_increment [Fintype ι]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (i : ι) (A : BooleanCutTest Ω) {ε : ℝ}
    (hgain :
      S.energy (f i) + ε ^ 2 ≤
        (S.refineBy A).energy (f i)) :
    S.familyEnergy f + ε ^ 2 ≤
      (S.refineBy A).familyEnergy f := by
  classical
  let U : Finset ι := Finset.univ
  have hiU : i ∈ U := by simp [U]
  have hother :
      ∑ j ∈ U.erase i, S.energy (f j) ≤
        ∑ j ∈ U.erase i, (S.refineBy A).energy (f j) := by
    apply Finset.sum_le_sum
    intro j _
    exact partitionEnergy_mono
      (S.refineBy A).partition S.partition
      (S.refineBy_le A) (f j)
  unfold familyEnergy
  change
    (∑ j ∈ U, S.energy (f j)) + ε ^ 2 ≤
      ∑ j ∈ U, (S.refineBy A).energy (f j)
  calc
    (∑ j ∈ U, S.energy (f j)) + ε ^ 2 =
        (∑ j ∈ U.erase i, S.energy (f j)) +
          (S.energy (f i) + ε ^ 2) := by
      rw [← Finset.sum_erase_add U
        (fun j => S.energy (f j)) hiU]
      ring
    _ ≤
        (∑ j ∈ U.erase i, (S.refineBy A).energy (f j)) +
          (S.refineBy A).energy (f i) :=
      add_le_add hother hgain
    _ = ∑ j ∈ U, (S.refineBy A).energy (f j) := by
      exact Finset.sum_erase_add U
        (fun j => (S.refineBy A).energy (f j)) hiU

theorem exists_index_booleanCut_of_not_familyRegular
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) {ε : ℝ}
    (h : ¬S.IsFamilyRegularAgainst f cuts ε) :
    ∃ i : ι, ∃ A ∈ cuts,
      ε < |S.booleanCutCorrelation (f i) A| := by
  classical
  unfold IsFamilyRegularAgainst at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨A, hA, hcorr⟩ :=
    S.exists_booleanCut_of_not_regular (f i) cuts hi
  exact ⟨i, A, hA, hcorr⟩

structure FamilyIrregularWitness
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) where
  index : ι
  cut : BooleanCutTest Ω
  mem_cuts : cut ∈ cuts
  correlation :
    ε < |S.booleanCutCorrelation (f index) cut|

noncomputable def chosenFamilyIrregularWitness
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (h : ¬S.IsFamilyRegularAgainst f cuts ε) :
    S.FamilyIrregularWitness f cuts ε := by
  classical
  let hex :=
    S.exists_index_booleanCut_of_not_familyRegular f cuts h
  let i : ι := Classical.choose hex
  let hi := Classical.choose_spec hex
  let A : BooleanCutTest Ω := Classical.choose hi
  have hA :=
    (Classical.choose_spec hi).1
  have hcorr :=
    (Classical.choose_spec hi).2
  exact ⟨i, A, hA, hcorr⟩

noncomputable def chosenFamilyIrregularCut
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    BooleanCutTest Ω := by
  classical
  exact
    if h : S.IsFamilyRegularAgainst f cuts ε then ∅
    else (S.chosenFamilyIrregularWitness f cuts ε h).cut

theorem chosenFamilyIrregularCut_mem
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (h : ¬S.IsFamilyRegularAgainst f cuts ε) :
    S.chosenFamilyIrregularCut f cuts ε ∈ cuts := by
  simp only [chosenFamilyIrregularCut, dite_eq_right h]
  exact
    (S.chosenFamilyIrregularWitness f cuts ε h).mem_cuts

theorem exists_chosenFamilyIrregularCut_correlation
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (h : ¬S.IsFamilyRegularAgainst f cuts ε) :
    ∃ i : ι,
      ε <
        |S.booleanCutCorrelation (f i)
          (S.chosenFamilyIrregularCut f cuts ε)| := by
  let W := S.chosenFamilyIrregularWitness f cuts ε h
  refine ⟨W.index, ?_⟩
  simp only [chosenFamilyIrregularCut, dite_eq_right h]
  exact W.correlation

theorem familyEnergy_increment_chosenFamilyCut [Fintype ι] [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) {ε : ℝ}
    (hε : 0 ≤ ε)
    (h : ¬S.IsFamilyRegularAgainst f cuts ε) :
    S.familyEnergy f + ε ^ 2 ≤
      (S.refineBy
        (S.chosenFamilyIrregularCut f cuts ε)).familyEnergy f := by
  obtain ⟨i, hcorr⟩ :=
    S.exists_chosenFamilyIrregularCut_correlation f cuts ε h
  apply S.familyEnergy_refineBy_increment f i
  exact S.energy_increment_of_booleanCut
    (f i) (S.chosenFamilyIrregularCut f cuts ε)
    hε (le_of_lt hcorr)

noncomputable def familyRegularityRun
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    ℕ → FaceRegularityState Ω
  | 0 => S
  | n + 1 =>
      let T := familyRegularityRun S f cuts ε n
      T.refineBy (T.chosenFamilyIrregularCut f cuts ε)

@[simp]
theorem familyRegularityRun_zero
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    S.familyRegularityRun f cuts ε 0 = S :=
  rfl

@[simp]
theorem familyRegularityRun_succ
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    S.familyRegularityRun f cuts ε (n + 1) =
      (S.familyRegularityRun f cuts ε n).refineBy
        ((S.familyRegularityRun f cuts ε n).chosenFamilyIrregularCut
          f cuts ε) :=
  rfl

theorem familyRegularityRun_partition_le
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    (S.familyRegularityRun f cuts ε n).partition ≤
      S.partition := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
      exact le_trans
        ((S.familyRegularityRun f cuts ε n).refineBy_le
          ((S.familyRegularityRun f cuts ε n).chosenFamilyIrregularCut
            f cuts ε))
        ih

theorem familyRegularityRun_complexity_le
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    FacePartition.complexity
        (S.familyRegularityRun f cuts ε n).partition ≤
      2 ^ n * FacePartition.complexity S.partition := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        FacePartition.complexity
            (S.familyRegularityRun f cuts ε (n + 1)).partition ≤
            2 * FacePartition.complexity
              (S.familyRegularityRun f cuts ε n).partition := by
          rw [familyRegularityRun_succ]
          exact
            (S.familyRegularityRun f cuts ε n).complexity_refineBy_le
              ((S.familyRegularityRun f cuts ε n).chosenFamilyIrregularCut
                f cuts ε)
        _ ≤ 2 * (2 ^ n *
              FacePartition.complexity S.partition) :=
          Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) *
              FacePartition.complexity S.partition := by
          rw [pow_succ]
          ring

noncomputable def familyRegularityRunCuts
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    Finset (BooleanCutTest Ω) := by
  classical
  exact (Finset.range n).image fun i =>
    (S.familyRegularityRun f cuts ε i).chosenFamilyIrregularCut
      f cuts ε

@[simp]
theorem familyRegularityRunCuts_zero
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) :
    S.familyRegularityRunCuts f cuts ε 0 = ∅ := by
  simp [familyRegularityRunCuts]

@[simp]
theorem familyRegularityRunCuts_succ
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    S.familyRegularityRunCuts f cuts ε (n + 1) =
      insert
        ((S.familyRegularityRun f cuts ε n).chosenFamilyIrregularCut
          f cuts ε)
        (S.familyRegularityRunCuts f cuts ε n) := by
  classical
  simp [familyRegularityRunCuts, Finset.range_add_one]

theorem chosenFamilyIrregularCut_mem_of_empty_mem
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (hempty : (∅ : BooleanCutTest Ω) ∈ cuts) :
    S.chosenFamilyIrregularCut f cuts ε ∈ cuts := by
  by_cases hregular :
      S.IsFamilyRegularAgainst f cuts ε
  · simpa [chosenFamilyIrregularCut, hregular] using hempty
  · exact S.chosenFamilyIrregularCut_mem f cuts ε hregular

theorem familyRegularityRunCuts_subset
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ)
    (hempty : (∅ : BooleanCutTest Ω) ∈ cuts) (n : ℕ) :
    S.familyRegularityRunCuts f cuts ε n ⊆ cuts := by
  classical
  intro A hA
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hA
  exact chosenFamilyIrregularCut_mem_of_empty_mem
    (S.familyRegularityRun f cuts ε i) f cuts ε hempty

theorem familyRegularityRun_partition_eq_join_generatedBy
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω)) (ε : ℝ) (n : ℕ) :
    (S.familyRegularityRun f cuts ε n).partition =
      FacePartition.join S.partition
        (FacePartition.generatedBy
          (S.familyRegularityRunCuts f cuts ε n)) := by
  induction n with
  | zero =>
      rw [familyRegularityRun_zero, familyRegularityRunCuts_zero,
        FacePartition.generatedBy_empty]
      change S.partition = S.partition ⊓ ⊤
      exact (inf_top_eq S.partition).symm
  | succ n ih =>
      let A : BooleanCutTest Ω :=
        (S.familyRegularityRun f cuts ε n).chosenFamilyIrregularCut
          f cuts ε
      calc
        (S.familyRegularityRun f cuts ε (n + 1)).partition =
            FacePartition.join
              (S.familyRegularityRun f cuts ε n).partition
              (FacePartition.generatedBy
                ({A} : Finset (Finset Ω))) := by
          rfl
        _ =
            FacePartition.join
              (FacePartition.join S.partition
                (FacePartition.generatedBy
                  (S.familyRegularityRunCuts f cuts ε n)))
              (FacePartition.generatedBy
                ({A} : Finset (Finset Ω))) := by
          rw [ih]
        _ =
            FacePartition.join S.partition
              (FacePartition.join
                (FacePartition.generatedBy
                  (S.familyRegularityRunCuts f cuts ε n))
                (FacePartition.generatedBy
                  ({A} : Finset (Finset Ω)))) := by
          exact inf_assoc _ _ _
        _ =
            FacePartition.join S.partition
              (FacePartition.generatedBy
                (insert A
                  (S.familyRegularityRunCuts f cuts ε n))) := by
          rw [FacePartition.generatedBy_insert]
        _ =
            FacePartition.join S.partition
              (FacePartition.generatedBy
                (S.familyRegularityRunCuts f cuts ε (n + 1))) := by
          rw [familyRegularityRunCuts_succ]

theorem exists_familyRegular_run_index_before [Fintype ι] [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ i x, 0 ≤ f i x)
    (hf1 : ∀ i x, f i x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card ι : ℝ) < (m : ℝ) * ε ^ 2) :
    ∃ n : ℕ, n < m ∧
      (S.familyRegularityRun f cuts ε n).IsFamilyRegularAgainst
        f cuts ε := by
  by_contra hregular
  have hnotregular :
      ∀ n, n < m →
        ¬(S.familyRegularityRun f cuts ε n).IsFamilyRegularAgainst
          f cuts ε := by
    intro n hn hreg
    exact hregular ⟨n, hn, hreg⟩
  have hgain :
      ∀ n, n < m →
        (S.familyRegularityRun f cuts ε n).familyEnergy f +
            ε ^ 2 ≤
          (S.familyRegularityRun f cuts ε (n + 1)).familyEnergy
            f := by
    intro n hn
    rw [familyRegularityRun_succ]
    exact
      familyEnergy_increment_chosenFamilyCut
        (S.familyRegularityRun f cuts ε n)
        f cuts hε (hnotregular n hn)
  have growth :
      ∀ n : ℕ,
        (∀ i, i < n →
          (S.familyRegularityRun f cuts ε i).familyEnergy f +
              ε ^ 2 ≤
            (S.familyRegularityRun f cuts ε (i + 1)).familyEnergy f) →
          (S.familyRegularityRun f cuts ε 0).familyEnergy f +
              (n : ℝ) * ε ^ 2 ≤
            (S.familyRegularityRun f cuts ε n).familyEnergy f := by
    intro n
    induction n with
    | zero =>
        intro _
        simp
    | succ n ih =>
        intro hn
        have hprevious :=
          ih (fun i hi =>
            hn i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hstep := hn n (Nat.lt_succ_self n)
        calc
          (S.familyRegularityRun f cuts ε 0).familyEnergy f +
                (↑(Nat.succ n) : ℝ) * ε ^ 2 =
              ((S.familyRegularityRun f cuts ε 0).familyEnergy f +
                (n : ℝ) * ε ^ 2) + ε ^ 2 := by
            push_cast
            ring
          _ ≤
              (S.familyRegularityRun f cuts ε n).familyEnergy f +
                ε ^ 2 := by linarith
          _ ≤
              (S.familyRegularityRun f cuts ε (n + 1)).familyEnergy
                f := hstep
  have hgrowth := growth m hgain
  have hnonneg :
      0 ≤ (S.familyRegularityRun f cuts ε 0).familyEnergy f :=
    (S.familyRegularityRun f cuts ε 0).familyEnergy_nonneg f
  have hupper :
      (S.familyRegularityRun f cuts ε m).familyEnergy f ≤
        (Fintype.card ι : ℝ) :=
    (S.familyRegularityRun f cuts ε m).familyEnergy_le_card
      f hf0 hf1
  linarith

theorem exists_familyRegular_refinement_with_generators_before [Fintype ι] [Nonempty Ω]
    (S : FaceRegularityState Ω) (f : ι → Ω → ℝ)
    (cuts : Finset (BooleanCutTest Ω))
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ i x, 0 ≤ f i x)
    (hf1 : ∀ i x, f i x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card ι : ℝ) < (m : ℝ) * ε ^ 2)
    (hempty : (∅ : BooleanCutTest Ω) ∈ cuts) :
    ∃ n : ℕ, ∃ T : FaceRegularityState Ω,
      ∃ F : Finset (BooleanCutTest Ω),
        n < m ∧
        T.partition =
          FacePartition.join S.partition
            (FacePartition.generatedBy F) ∧
        F ⊆ cuts ∧
        F.card ≤ n ∧
        T.IsFamilyRegularAgainst f cuts ε ∧
        FacePartition.complexity T.partition ≤
          2 ^ n * FacePartition.complexity S.partition := by
  obtain ⟨n, hn, hregular⟩ :=
    S.exists_familyRegular_run_index_before f cuts
      hf0 hf1 hε hlong
  let T := S.familyRegularityRun f cuts ε n
  let F := S.familyRegularityRunCuts f cuts ε n
  refine ⟨n, T, F, hn, ?_, ?_, ?_, hregular, ?_⟩
  · exact S.familyRegularityRun_partition_eq_join_generatedBy
      f cuts ε n
  · exact S.familyRegularityRunCuts_subset f cuts ε hempty n
  · unfold F familyRegularityRunCuts
    exact Finset.card_image_le.trans_eq (Finset.card_range n)
  · exact S.familyRegularityRun_complexity_le f cuts ε n

def IsFaceCutRegularFamily
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : ι → (Fin r → G) → ℝ) (ε : ℝ) : Prop :=
  ∀ i, S.IsFaceCutRegular (f i) ε

theorem isFaceCutRegularFamily_of_familyRegularAgainst_supports
    {G : Type*} [Fintype G] [DecidableEq G] {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (f : ι → (Fin r → G) → ℝ) {ε : ℝ}
    (hregular :
      S.IsFamilyRegularAgainst f
        (booleanFaceCutSupports G r) ε) :
    S.IsFaceCutRegularFamily f ε := by
  intro i
  exact S.isFaceCutRegular_of_regularAgainst_supports
    (f i) (hregular i)

theorem exists_faceCutRegularFamily_refinement_with_generators_before [Fintype ι]
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {r : ℕ} (hr : 0 < r)
    (S : FaceRegularityState (Fin r → G))
    (f : ι → (Fin r → G) → ℝ)
    {ε : ℝ} {m : ℕ}
    (hf0 : ∀ i x, 0 ≤ f i x)
    (hf1 : ∀ i x, f i x ≤ 1)
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card ι : ℝ) < (m : ℝ) * ε ^ 2) :
    ∃ n : ℕ,
      ∃ T : FaceRegularityState (Fin r → G),
      ∃ F : Finset (BooleanCutTest (Fin r → G)),
        n < m ∧
        T.partition =
          FacePartition.join S.partition
            (FacePartition.generatedBy F) ∧
        F ⊆ booleanFaceCutSupports G r ∧
        F.card ≤ n ∧
        T.IsFaceCutRegularFamily f ε ∧
        FacePartition.complexity T.partition ≤
          2 ^ n * FacePartition.complexity S.partition := by
  obtain ⟨n, T, F, hn, hpart, hsubset, hcard,
      hregular, hcomplexity⟩ :=
    S.exists_familyRegular_refinement_with_generators_before
      f (booleanFaceCutSupports G r)
      hf0 hf1 hε hlong
      (empty_mem_booleanFaceCutSupports hr)
  exact
    ⟨n, T, F, hn, hpart, hsubset, hcard,
      T.isFaceCutRegularFamily_of_familyRegularAgainst_supports
        f hregular,
      hcomplexity⟩

end FaceRegularityState

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def partitionAtomIndicator
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) :
    Ω → ℝ :=
  finsetIndicator a.1

@[simp]
theorem partitionAtomIndicator_of_mem
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) {x : Ω}
    (hx : x ∈ a.1) :
    partitionAtomIndicator Q a x = 1 :=
  finsetIndicator_of_mem hx

@[simp]
theorem partitionAtomIndicator_of_not_mem
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) {x : Ω}
    (hx : x ∉ a.1) :
    partitionAtomIndicator Q a x = 0 :=
  finsetIndicator_of_not_mem hx

theorem partitionAtomIndicator_nonneg
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) (x : Ω) :
    0 ≤ partitionAtomIndicator Q a x := by
  by_cases hx : x ∈ a.1 <;> simp [hx]

theorem partitionAtomIndicator_le_one
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) (x : Ω) :
    partitionAtomIndicator Q a x ≤ 1 := by
  by_cases hx : x ∈ a.1 <;> simp [hx]

theorem partitionAtomIndicator_sq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (a : Q.parts) (x : Ω) :
    partitionAtomIndicator Q a x ^ 2 =
      partitionAtomIndicator Q a x := by
  by_cases hx : x ∈ a.1 <;> simp [hx]

theorem sum_partitionAtomIndicator
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Q : FacePartition Ω) (x : Ω) :
    ∑ a : Q.parts, partitionAtomIndicator Q a x = 1 := by
  classical
  let ax : Q.parts :=
    ⟨Q.part x, Q.part_mem.2 (Finset.mem_univ x)⟩
  rw [Finset.sum_eq_single ax]
  · exact partitionAtomIndicator_of_mem Q ax
      (Q.mem_part (Finset.mem_univ x))
  · intro b _hb hba
    apply partitionAtomIndicator_of_not_mem
    intro hxb
    have heq :
        b = ax := by
      apply Subtype.ext
      exact Q.eq_of_mem_parts b.2 ax.2 hxb
        (Q.mem_part (Finset.mem_univ x))
    exact hba heq
  · intro hax
    exact (hax (Finset.mem_univ ax)).elim

theorem conditionalMean_fintype_sum
    {Ω κ : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype κ]
    (P : FacePartition Ω) (f : κ → Ω → ℝ) (x : Ω) :
    conditionalMean P (fun y => ∑ i : κ, f i y) x =
      ∑ i : κ, conditionalMean P (f i) x := by
  unfold conditionalMean
  exact Finset.expect_sum_comm
    (P.part x) (Finset.univ : Finset κ)
    (fun y i => f i y)

theorem sum_conditionalMean_partitionAtomIndicator
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P Q : FacePartition Ω) (x : Ω) :
    ∑ a : Q.parts,
        conditionalMean P (partitionAtomIndicator Q a) x =
      1 := by
  rw [← conditionalMean_fintype_sum]
  convert conditionalMean_const P 1 x using 2
  funext y
  exact sum_partitionAtomIndicator Q y

noncomputable def partitionAtomEnergy
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P Q : FacePartition Ω) : ℝ :=
  ∑ a : Q.parts,
    Erdos3.FixedDensity.partitionEnergy P
      (partitionAtomIndicator Q a)

theorem partitionAtomEnergy_nonneg
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P Q : FacePartition Ω) :
    0 ≤ partitionAtomEnergy P Q := by
  unfold partitionAtomEnergy
  exact Finset.sum_nonneg fun a _ =>
    Erdos3.FixedDensity.partitionEnergy_nonneg P
      (partitionAtomIndicator Q a)

theorem partitionAtomEnergy_le_one
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P Q : FacePartition Ω) :
    partitionAtomEnergy P Q ≤ 1 := by
  unfold partitionAtomEnergy
  calc
    (∑ a : Q.parts,
        Erdos3.FixedDensity.partitionEnergy P
          (partitionAtomIndicator Q a)) ≤
        ∑ a : Q.parts,
          mean (fun x =>
            partitionAtomIndicator Q a x ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact partitionEnergy_le_mean_sq P
        (partitionAtomIndicator Q a)
    _ =
        ∑ a : Q.parts,
          mean (partitionAtomIndicator Q a) := by
      apply Finset.sum_congr rfl
      intro a _
      apply congrArg mean
      funext x
      exact partitionAtomIndicator_sq Q a x
    _ =
        mean (fun x =>
          ∑ a : Q.parts, partitionAtomIndicator Q a x) := by
      unfold mean
      exact
        (Finset.expect_sum_comm
          (Finset.univ : Finset Ω)
          (Finset.univ : Finset Q.parts)
          (fun x a => partitionAtomIndicator Q a x)).symm
    _ = mean (fun _x : Ω => (1 : ℝ)) := by
      apply congrArg mean
      funext x
      exact sum_partitionAtomIndicator Q x
    _ = 1 := mean_const 1

theorem partitionAtomEnergy_mono
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P R : FacePartition Ω} (hPR : P ≤ R)
    (Q : FacePartition Ω) :
    partitionAtomEnergy R Q ≤ partitionAtomEnergy P Q := by
  unfold partitionAtomEnergy
  apply Finset.sum_le_sum
  intro a _
  exact partitionEnergy_mono P R hPR
    (partitionAtomIndicator Q a)

theorem partitionAtomEnergy_sub_eq_sum_mean_sq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P R : FacePartition Ω} (hPR : P ≤ R)
    (Q : FacePartition Ω) :
    partitionAtomEnergy P Q - partitionAtomEnergy R Q =
      ∑ a : Q.parts,
        mean (fun x =>
          (conditionalMean P (partitionAtomIndicator Q a) x -
            conditionalMean R (partitionAtomIndicator Q a) x) ^ 2) := by
  unfold partitionAtomEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact partitionEnergy_sub_eq_mean_sq P R hPR
    (partitionAtomIndicator Q a)

noncomputable def orderedAtomEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G)) : ℝ :=
  partitionAtomEnergy (orderedBoundaryPartition lower e) upper

theorem orderedAtomEnergy_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G)) :
    0 ≤ orderedAtomEnergy lower e upper :=
  partitionAtomEnergy_nonneg _ _

theorem orderedAtomEnergy_le_one
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G)) :
    orderedAtomEnergy lower e upper ≤ 1 :=
  partitionAtomEnergy_le_one _ _

theorem orderedAtomEnergy_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G)) :
    orderedAtomEnergy coarse e upper ≤
      orderedAtomEnergy fine e upper := by
  exact partitionAtomEnergy_mono
    (orderedBoundaryPartition_mono hfc e) upper

theorem orderedAtomEnergy_sub_eq_sum_mean_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G)) :
    orderedAtomEnergy fine e upper -
        orderedAtomEnergy coarse e upper =
      ∑ a : upper.parts,
        mean (fun x =>
          (orderedBoundaryStructured fine e
                (partitionAtomIndicator upper a) x -
            orderedBoundaryStructured coarse e
                (partitionAtomIndicator upper a) x) ^ 2) := by
  exact partitionAtomEnergy_sub_eq_sum_mean_sq
    (orderedBoundaryPartition_mono hfc e) upper

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.BoundaryBernoulli
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

abbrev BoundaryBooleanCutAssignment
    (G : Type*) (j : ℕ) :=
  (i : Fin (j + 1)) → (Fin j → G) → Bool

noncomputable def boundaryBooleanComponentCut
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1)) :
    BooleanCutTest (Fin j → G) := by
  classical
  exact Finset.univ.filter fun z => b i z = true

@[simp]
theorem mem_boundaryBooleanComponentCut
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1)) (z : Fin j → G) :
    z ∈ boundaryBooleanComponentCut b i ↔
      b i z = true := by
  simp [boundaryBooleanComponentCut]

noncomputable def boundaryBooleanCutSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j) :
    BooleanCutTest (Fin (j + 1) → G) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ i, b i (eraseBoundaryCoordinate i x) = true

@[simp]
theorem mem_boundaryBooleanCutSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j)
    (x : Fin (j + 1) → G) :
    x ∈ boundaryBooleanCutSupport b ↔
      ∀ i, b i (eraseBoundaryCoordinate i x) = true := by
  simp [boundaryBooleanCutSupport]

noncomputable def orderedBoundaryComponentCuts
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (g : OrderedFace k j) :
    Finset (BooleanCutTest (Fin j → G)) := by
  classical
  exact
    ((Finset.univ : Finset (Fin (j + 1))).filter
      (fun i => eraseBoundaryFace e i = g)).image
      (fun i => boundaryBooleanComponentCut b i)

theorem boundaryBooleanComponentCut_mem_orderedBoundaryComponentCuts
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1)) :
    boundaryBooleanComponentCut b i ∈
      orderedBoundaryComponentCuts e b
        (eraseBoundaryFace e i) := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, rfl⟩
  simp

noncomputable def refineOrderedFacePartitionsByBoundaryCut
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j) :
    OrderedFacePartitionSystem G k j :=
  fun g =>
    FacePartition.join (P g)
      (FacePartition.generatedBy
        (orderedBoundaryComponentCuts e b g))

theorem refineOrderedFacePartitionsByBoundaryCut_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j) :
    OrderedFacePartitionRefines
      (refineOrderedFacePartitionsByBoundaryCut P e b) P := by
  intro g
  exact FacePartition.join_le_left _ _

theorem refineOrderedFacePartitionsByBoundaryCut_le_component
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1)) :
    refineOrderedFacePartitionsByBoundaryCut P e b
          (eraseBoundaryFace e i) ≤
      FacePartition.generatedBy
        ({boundaryBooleanComponentCut b i} :
          Finset (Finset (Fin j → G))) := by
  apply le_trans (FacePartition.join_le_right _ _)
  apply FacePartition.generatedBy_antitone
  intro A hA
  have hAeq : A = boundaryBooleanComponentCut b i := by
    simpa using hA
  subst A
  exact
    boundaryBooleanComponentCut_mem_orderedBoundaryComponentCuts
      e b i

theorem boundaryComponentBit_eq_of_mem_refined_part
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1))
    (x y : Fin j → G)
    (hy :
      y ∈
        (refineOrderedFacePartitionsByBoundaryCut P e b
          (eraseBoundaryFace e i)).part x) :
    b i x = b i y := by
  have hpart :
      y ∈
        (FacePartition.generatedBy
          ({boundaryBooleanComponentCut b i} :
            Finset (Finset (Fin j → G)))).part x :=
    FacePartition.part_subset_of_le
      (refineOrderedFacePartitionsByBoundaryCut_le_component
        P e b i) x hy
  have hsignature :=
    (FacePartition.mem_part_generatedBy_iff
      ({boundaryBooleanComponentCut b i} :
        Finset (Finset (Fin j → G))) x y).1 hpart
      (boundaryBooleanComponentCut b i) (by simp)
  cases hbx : b i x <;> cases hby : b i y <;>
    simp [mem_boundaryBooleanComponentCut, hbx, hby] at hsignature ⊢

theorem orderedBoundaryPartition_refined_le_generatedSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j) :
    orderedBoundaryPartition
        (refineOrderedFacePartitionsByBoundaryCut P e b) e ≤
      FacePartition.generatedBy
        ({boundaryBooleanCutSupport b} :
          Finset (Finset (Fin (j + 1) → G))) := by
  rw [FacePartition.le_iff_part_subset]
  intro x y hy
  rw [FacePartition.mem_part_generatedBy_iff]
  intro A hA
  have hAeq : A = boundaryBooleanCutSupport b := by
    simpa using hA
  subst A
  rw [mem_boundaryBooleanCutSupport,
    mem_boundaryBooleanCutSupport]
  have hboundary :=
    (mem_orderedBoundaryPartition_part_iff
      (refineOrderedFacePartitionsByBoundaryCut P e b)
      e x y).1 hy
  constructor
  · intro hx i
    have hbit :=
      boundaryComponentBit_eq_of_mem_refined_part
        P e b i
        (eraseBoundaryCoordinate i x)
        (eraseBoundaryCoordinate i y)
        (hboundary i)
    exact hbit ▸ hx i
  · intro hy' i
    have hbit :=
      boundaryComponentBit_eq_of_mem_refined_part
        P e b i
        (eraseBoundaryCoordinate i x)
        (eraseBoundaryCoordinate i y)
        (hboundary i)
    exact hbit.symm ▸ hy' i

theorem orderedBoundaryPartition_refined_le_refineBy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j) :
      orderedBoundaryPartition
        (refineOrderedFacePartitionsByBoundaryCut P e b) e ≤
      ((⟨orderedBoundaryPartition P e⟩ :
          FaceRegularityState (Fin (j + 1) → G)).refineBy
        (boundaryBooleanCutSupport b)).partition := by
  apply FacePartition.le_join_iff.mpr
  constructor
  · exact orderedBoundaryPartition_mono
      (refineOrderedFacePartitionsByBoundaryCut_refines P e b) e
  · exact orderedBoundaryPartition_refined_le_generatedSupport
      P e b

noncomputable def orderedLayerAtomEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1)) : ℝ :=
  ∑ e : OrderedFace k (j + 1),
    orderedAtomEnergy lower e (upper e)

theorem orderedLayerAtomEnergy_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1)) :
    0 ≤ orderedLayerAtomEnergy lower upper := by
  unfold orderedLayerAtomEnergy
  exact Finset.sum_nonneg fun e _ =>
    orderedAtomEnergy_nonneg lower e (upper e)

theorem orderedLayerAtomEnergy_le_card
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1)) :
    orderedLayerAtomEnergy lower upper ≤
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) := by
  unfold orderedLayerAtomEnergy
  calc
    (∑ e : OrderedFace k (j + 1),
        orderedAtomEnergy lower e (upper e)) ≤
        ∑ _e : OrderedFace k (j + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      exact orderedAtomEnergy_le_one lower e (upper e)
    _ = (Fintype.card (OrderedFace k (j + 1)) : ℝ) := by
      simp

theorem orderedLayerAtomEnergy_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (upper : OrderedFacePartitionSystem G k (j + 1)) :
    orderedLayerAtomEnergy coarse upper ≤
      orderedLayerAtomEnergy fine upper := by
  unfold orderedLayerAtomEnergy
  apply Finset.sum_le_sum
  intro e _
  exact orderedAtomEnergy_mono hfc e (upper e)

theorem orderedLayerAtomEnergy_increment_of_boundaryCut
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (e : OrderedFace k (j + 1))
    (a : (upper e).parts)
    (b : BoundaryBooleanCutAssignment G j)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcorrelation :
      ε ≤
        |FaceRegularityState.booleanCutCorrelation
          (⟨orderedBoundaryPartition lower e⟩ :
            FaceRegularityState (Fin (j + 1) → G))
            (partitionAtomIndicator (upper e) a)
            (boundaryBooleanCutSupport b)|) :
    orderedLayerAtomEnergy lower upper + ε ^ 2 ≤
      orderedLayerAtomEnergy
        (refineOrderedFacePartitionsByBoundaryCut lower e b)
        upper := by
  classical
  let fine :=
    refineOrderedFacePartitionsByBoundaryCut lower e b
  let S : FaceRegularityState (Fin (j + 1) → G) :=
    ⟨orderedBoundaryPartition lower e⟩
  have hincrement :
      S.energy (partitionAtomIndicator (upper e) a) + ε ^ 2 ≤
        (S.refineBy (boundaryBooleanCutSupport b)).energy
          (partitionAtomIndicator (upper e) a) :=
    S.energy_increment_of_booleanCut
      (partitionAtomIndicator (upper e) a)
      (boundaryBooleanCutSupport b) hε hcorrelation
  have hrefined :
      orderedBoundaryPartition fine e ≤
        (S.refineBy (boundaryBooleanCutSupport b)).partition := by
    exact orderedBoundaryPartition_refined_le_refineBy
      lower e b
  have hatom :
      orderedAtomEnergy lower e (upper e) + ε ^ 2 ≤
        orderedAtomEnergy fine e (upper e) := by
    unfold orderedAtomEnergy partitionAtomEnergy
    let U : Finset (upper e).parts := Finset.univ
    have haU : a ∈ U := by simp [U]
    have hother :
        ∑ c ∈ U.erase a,
            partitionEnergy
              (orderedBoundaryPartition lower e)
              (partitionAtomIndicator (upper e) c) ≤
          ∑ c ∈ U.erase a,
            partitionEnergy
              (orderedBoundaryPartition fine e)
              (partitionAtomIndicator (upper e) c) := by
      apply Finset.sum_le_sum
      intro c _
      exact partitionEnergy_mono
        (orderedBoundaryPartition fine e)
        (orderedBoundaryPartition lower e)
        (orderedBoundaryPartition_mono
          (refineOrderedFacePartitionsByBoundaryCut_refines
            lower e b) e)
        (partitionAtomIndicator (upper e) c)
    have hchosen :
        partitionEnergy
              (orderedBoundaryPartition lower e)
              (partitionAtomIndicator (upper e) a) +
            ε ^ 2 ≤
          partitionEnergy
              (orderedBoundaryPartition fine e)
              (partitionAtomIndicator (upper e) a) := by
      exact le_trans hincrement
        (partitionEnergy_mono
          (orderedBoundaryPartition fine e)
          (S.refineBy (boundaryBooleanCutSupport b)).partition
          hrefined
          (partitionAtomIndicator (upper e) a))
    change
      (∑ c ∈ U,
          partitionEnergy
            (orderedBoundaryPartition lower e)
            (partitionAtomIndicator (upper e) c)) +
          ε ^ 2 ≤
        ∑ c ∈ U,
          partitionEnergy
            (orderedBoundaryPartition fine e)
            (partitionAtomIndicator (upper e) c)
    calc
      (∑ c ∈ U,
          partitionEnergy
            (orderedBoundaryPartition lower e)
            (partitionAtomIndicator (upper e) c)) +
            ε ^ 2 =
          (∑ c ∈ U.erase a,
            partitionEnergy
              (orderedBoundaryPartition lower e)
              (partitionAtomIndicator (upper e) c)) +
            (partitionEnergy
              (orderedBoundaryPartition lower e)
              (partitionAtomIndicator (upper e) a) +
              ε ^ 2) := by
        rw [← Finset.sum_erase_add U _ haU]
        ring
      _ ≤
          (∑ c ∈ U.erase a,
            partitionEnergy
              (orderedBoundaryPartition fine e)
              (partitionAtomIndicator (upper e) c)) +
            partitionEnergy
              (orderedBoundaryPartition fine e)
              (partitionAtomIndicator (upper e) a) :=
        add_le_add hother hchosen
      _ =
          ∑ c ∈ U,
            partitionEnergy
              (orderedBoundaryPartition fine e)
              (partitionAtomIndicator (upper e) c) :=
        Finset.sum_erase_add U _ haU
  unfold orderedLayerAtomEnergy
  let E : Finset (OrderedFace k (j + 1)) := Finset.univ
  have heE : e ∈ E := by simp [E]
  have hotherFaces :
      ∑ d ∈ E.erase e,
          orderedAtomEnergy lower d (upper d) ≤
        ∑ d ∈ E.erase e,
          orderedAtomEnergy fine d (upper d) := by
    apply Finset.sum_le_sum
    intro d _
    exact orderedAtomEnergy_mono
      (refineOrderedFacePartitionsByBoundaryCut_refines
        lower e b)
      d (upper d)
  change
    (∑ d ∈ E, orderedAtomEnergy lower d (upper d)) +
        ε ^ 2 ≤
      ∑ d ∈ E, orderedAtomEnergy fine d (upper d)
  calc
    (∑ d ∈ E, orderedAtomEnergy lower d (upper d)) +
          ε ^ 2 =
        (∑ d ∈ E.erase e,
          orderedAtomEnergy lower d (upper d)) +
        (orderedAtomEnergy lower e (upper e) + ε ^ 2) := by
      rw [← Finset.sum_erase_add E _ heE]
      ring
    _ ≤
        (∑ d ∈ E.erase e,
          orderedAtomEnergy fine d (upper d)) +
        orderedAtomEnergy fine e (upper e) :=
      add_le_add hotherFaces hatom
    _ =
        ∑ d ∈ E, orderedAtomEnergy fine d (upper d) :=
      Finset.sum_erase_add E _ heE

def IsPreliminaryOrderedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) : Prop :=
  ∀ (e : OrderedFace k (j + 1))
      (a : (upper e).parts)
      (b : BoundaryBooleanCutAssignment G j),
    |FaceRegularityState.booleanCutCorrelation
        (⟨orderedBoundaryPartition lower e⟩ :
          FaceRegularityState (Fin (j + 1) → G))
        (partitionAtomIndicator (upper e) a)
        (boundaryBooleanCutSupport b)| ≤ ε

theorem exists_boundaryCut_of_not_preliminaryRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ}
    (h : ¬IsPreliminaryOrderedRegular lower upper ε) :
    ∃ (e : OrderedFace k (j + 1))
        (a : (upper e).parts)
        (b : BoundaryBooleanCutAssignment G j),
      ε <
        |FaceRegularityState.booleanCutCorrelation
          (⟨orderedBoundaryPartition lower e⟩ :
            FaceRegularityState (Fin (j + 1) → G))
          (partitionAtomIndicator (upper e) a)
          (boundaryBooleanCutSupport b)| := by
  unfold IsPreliminaryOrderedRegular at h
  obtain ⟨e, he⟩ := not_forall.mp h
  obtain ⟨a, ha⟩ := not_forall.mp he
  obtain ⟨b, hb⟩ := not_forall.mp ha
  exact ⟨e, a, b, lt_of_not_ge hb⟩

structure PreliminaryIrregularWitness
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) where
  face : OrderedFace k (j + 1)
  atom : (upper face).parts
  cut : BoundaryBooleanCutAssignment G j
  correlation :
    ε <
      |FaceRegularityState.booleanCutCorrelation
        (⟨orderedBoundaryPartition lower face⟩ :
          FaceRegularityState (Fin (j + 1) → G))
        (partitionAtomIndicator (upper face) atom)
        (boundaryBooleanCutSupport cut)|

noncomputable def chosenPreliminaryIrregularWitness
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ)
    (h : ¬IsPreliminaryOrderedRegular lower upper ε) :
    PreliminaryIrregularWitness lower upper ε := by
  classical
  let hex :=
    exists_boundaryCut_of_not_preliminaryRegular
      lower upper h
  let e := Classical.choose hex
  let he := Classical.choose_spec hex
  let a := Classical.choose he
  let ha := Classical.choose_spec he
  let b := Classical.choose ha
  have hcorr := Classical.choose_spec ha
  exact ⟨e, a, b, hcorr⟩

noncomputable def preliminaryOrderedRegularityStep
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) :
    OrderedFacePartitionSystem G k j := by
  classical
  exact
    if h : IsPreliminaryOrderedRegular lower upper ε then
      lower
    else
      let W :=
        chosenPreliminaryIrregularWitness lower upper ε h
      refineOrderedFacePartitionsByBoundaryCut
        lower W.face W.cut

theorem preliminaryOrderedRegularityStep_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) :
    OrderedFacePartitionRefines
      (preliminaryOrderedRegularityStep lower upper ε)
      lower := by
  classical
  by_cases h :
      IsPreliminaryOrderedRegular lower upper ε
  · simpa [preliminaryOrderedRegularityStep, h] using
      OrderedFacePartitionRefines.refl lower
  · simp only [preliminaryOrderedRegularityStep, dite_eq_right h]
    let W :=
      chosenPreliminaryIrregularWitness lower upper ε h
    exact refineOrderedFacePartitionsByBoundaryCut_refines
      lower W.face W.cut

theorem preliminaryOrderedRegularityStep_energy_increment
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ¬IsPreliminaryOrderedRegular lower upper ε) :
    orderedLayerAtomEnergy lower upper + ε ^ 2 ≤
      orderedLayerAtomEnergy
        (preliminaryOrderedRegularityStep lower upper ε)
        upper := by
  classical
  simp only [preliminaryOrderedRegularityStep, dite_eq_right h]
  let W :=
    chosenPreliminaryIrregularWitness lower upper ε h
  exact orderedLayerAtomEnergy_increment_of_boundaryCut
    lower upper W.face W.atom W.cut hε
    (le_of_lt W.correlation)

noncomputable def preliminaryOrderedRegularityRun
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) :
    ℕ → OrderedFacePartitionSystem G k j
  | 0 => lower
  | n + 1 =>
      preliminaryOrderedRegularityStep
        (preliminaryOrderedRegularityRun lower upper ε n)
        upper ε

@[simp]
theorem preliminaryOrderedRegularityRun_zero
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) :
    preliminaryOrderedRegularityRun lower upper ε 0 =
      lower :=
  rfl

@[simp]
theorem preliminaryOrderedRegularityRun_succ
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (n : ℕ) :
    preliminaryOrderedRegularityRun lower upper ε (n + 1) =
      preliminaryOrderedRegularityStep
        (preliminaryOrderedRegularityRun lower upper ε n)
        upper ε :=
  rfl

theorem preliminaryOrderedRegularityRun_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (n : ℕ) :
    OrderedFacePartitionRefines
      (preliminaryOrderedRegularityRun lower upper ε n)
      lower := by
  induction n with
  | zero =>
      exact OrderedFacePartitionRefines.refl lower
  | succ n ih =>
      exact OrderedFacePartitionRefines.trans
        (preliminaryOrderedRegularityStep_refines
          (preliminaryOrderedRegularityRun lower upper ε n)
          upper ε)
        ih

theorem exists_preliminaryOrderedRegularityRun_index_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ} {m : ℕ}
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
        (m : ℝ) * ε ^ 2) :
    ∃ n : ℕ, n < m ∧
      IsPreliminaryOrderedRegular
        (preliminaryOrderedRegularityRun
          lower upper ε n)
        upper ε := by
  by_contra hregular
  have hnotregular :
      ∀ n, n < m →
        ¬IsPreliminaryOrderedRegular
          (preliminaryOrderedRegularityRun
            lower upper ε n)
          upper ε := by
    intro n hn hreg
    exact hregular ⟨n, hn, hreg⟩
  have hgain :
      ∀ n, n < m →
        orderedLayerAtomEnergy
            (preliminaryOrderedRegularityRun
              lower upper ε n)
            upper +
            ε ^ 2 ≤
          orderedLayerAtomEnergy
            (preliminaryOrderedRegularityRun
              lower upper ε (n + 1))
            upper := by
    intro n hn
    rw [preliminaryOrderedRegularityRun_succ]
    exact preliminaryOrderedRegularityStep_energy_increment
      (preliminaryOrderedRegularityRun
        lower upper ε n)
      upper hε (hnotregular n hn)
  have growth :
      ∀ n : ℕ,
        (∀ i, i < n →
          orderedLayerAtomEnergy
              (preliminaryOrderedRegularityRun
                lower upper ε i)
              upper +
              ε ^ 2 ≤
            orderedLayerAtomEnergy
              (preliminaryOrderedRegularityRun
                lower upper ε (i + 1))
              upper) →
        orderedLayerAtomEnergy
            (preliminaryOrderedRegularityRun
              lower upper ε 0)
            upper +
            (n : ℝ) * ε ^ 2 ≤
          orderedLayerAtomEnergy
            (preliminaryOrderedRegularityRun
              lower upper ε n)
            upper := by
    intro n
    induction n with
    | zero =>
        intro _
        simp
    | succ n ih =>
        intro hn
        have hprevious :=
          ih (fun i hi =>
            hn i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hstep := hn n (Nat.lt_succ_self n)
        calc
          orderedLayerAtomEnergy
                (preliminaryOrderedRegularityRun
                  lower upper ε 0)
                upper +
                (↑(Nat.succ n) : ℝ) * ε ^ 2 =
              (orderedLayerAtomEnergy
                  (preliminaryOrderedRegularityRun
                    lower upper ε 0)
                  upper +
                (n : ℝ) * ε ^ 2) +
                ε ^ 2 := by
            push_cast
            ring
          _ ≤
              orderedLayerAtomEnergy
                  (preliminaryOrderedRegularityRun
                    lower upper ε n)
                  upper +
                ε ^ 2 := by
            linarith
          _ ≤
              orderedLayerAtomEnergy
                (preliminaryOrderedRegularityRun
                  lower upper ε (n + 1))
                upper :=
            hstep
  have hgrowth := growth m hgain
  have hnonneg :
      0 ≤
        orderedLayerAtomEnergy
          (preliminaryOrderedRegularityRun
            lower upper ε 0)
          upper :=
    orderedLayerAtomEnergy_nonneg _ _
  have hupper :
      orderedLayerAtomEnergy
          (preliminaryOrderedRegularityRun
            lower upper ε m)
          upper ≤
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) :=
    orderedLayerAtomEnergy_le_card _ _
  linarith

theorem exists_preliminaryOrderedRegular_refinement_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ} {m : ℕ}
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
        (m : ℝ) * ε ^ 2) :
    ∃ n : ℕ,
      ∃ fine : OrderedFacePartitionSystem G k j,
        n < m ∧
        OrderedFacePartitionRefines fine lower ∧
        IsPreliminaryOrderedRegular fine upper ε := by
  obtain ⟨n, hn, hregular⟩ :=
    exists_preliminaryOrderedRegularityRun_index_before
      lower upper hε hlong
  exact
    ⟨n,
      preliminaryOrderedRegularityRun lower upper ε n,
      hn,
      preliminaryOrderedRegularityRun_refines
        lower upper ε n,
      hregular⟩

theorem card_orderedBoundaryComponentCuts_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (g : OrderedFace k j) :
    (orderedBoundaryComponentCuts e b g).card ≤
      j + 1 := by
  classical
  let I : Finset (Fin (j + 1)) :=
    (Finset.univ : Finset (Fin (j + 1))).filter
      (fun i => eraseBoundaryFace e i = g)
  calc
    (orderedBoundaryComponentCuts e b g).card ≤
        I.card := by
      exact Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin (j + 1))).card := by
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = j + 1 := by simp

theorem complexity_refineOrderedFacePartitionsByBoundaryCut_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : BoundaryBooleanCutAssignment G j)
    (g : OrderedFace k j) :
    FacePartition.complexity
        (refineOrderedFacePartitionsByBoundaryCut P e b g) ≤
      2 ^ (j + 1) *
        FacePartition.complexity (P g) := by
  have hgenerated :
      FacePartition.complexity
          (FacePartition.generatedBy
            (orderedBoundaryComponentCuts e b g)) ≤
        2 ^ (j + 1) := by
    exact le_trans
      (FacePartition.complexity_generatedBy_le
        (orderedBoundaryComponentCuts e b g))
      (Nat.pow_le_pow_right (by decide)
        (card_orderedBoundaryComponentCuts_le e b g))
  calc
    FacePartition.complexity
        (refineOrderedFacePartitionsByBoundaryCut P e b g) ≤
        FacePartition.complexity (P g) *
          FacePartition.complexity
            (FacePartition.generatedBy
              (orderedBoundaryComponentCuts e b g)) :=
      FacePartition.complexity_join_le _ _
    _ ≤
        FacePartition.complexity (P g) *
          2 ^ (j + 1) :=
      Nat.mul_le_mul_left _ hgenerated
    _ =
        2 ^ (j + 1) *
          FacePartition.complexity (P g) :=
      Nat.mul_comm _ _

theorem complexity_preliminaryOrderedRegularityStep_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (g : OrderedFace k j) :
    FacePartition.complexity
        (preliminaryOrderedRegularityStep
          lower upper ε g) ≤
      2 ^ (j + 1) *
        FacePartition.complexity (lower g) := by
  classical
  by_cases h :
      IsPreliminaryOrderedRegular lower upper ε
  · simp only [preliminaryOrderedRegularityStep, dite_eq_left h]
    exact Nat.le_mul_of_pos_left _
      (by positivity : 0 < 2 ^ (j + 1))
  · simp only [preliminaryOrderedRegularityStep, dite_eq_right h]
    let W :=
      chosenPreliminaryIrregularWitness lower upper ε h
    exact
      complexity_refineOrderedFacePartitionsByBoundaryCut_le
        lower W.face W.cut g

theorem complexity_preliminaryOrderedRegularityRun_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (n : ℕ) (g : OrderedFace k j) :
    FacePartition.complexity
        (preliminaryOrderedRegularityRun
          lower upper ε n g) ≤
      (2 ^ (j + 1)) ^ n *
        FacePartition.complexity (lower g) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        FacePartition.complexity
            (preliminaryOrderedRegularityRun
              lower upper ε (n + 1) g) ≤
            2 ^ (j + 1) *
              FacePartition.complexity
                (preliminaryOrderedRegularityRun
                  lower upper ε n g) := by
          rw [preliminaryOrderedRegularityRun_succ]
          exact complexity_preliminaryOrderedRegularityStep_le
            (preliminaryOrderedRegularityRun
              lower upper ε n)
            upper ε g
        _ ≤
            2 ^ (j + 1) *
              ((2 ^ (j + 1)) ^ n *
                FacePartition.complexity (lower g)) :=
          Nat.mul_le_mul_left _ ih
        _ =
            (2 ^ (j + 1)) ^ (n + 1) *
              FacePartition.complexity (lower g) := by
          rw [pow_succ]
          ring

theorem exists_preliminaryOrderedRegular_refinement_with_complexity_before
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ} {m : ℕ}
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
        (m : ℝ) * ε ^ 2) :
    ∃ n : ℕ,
      ∃ fine : OrderedFacePartitionSystem G k j,
        n < m ∧
        OrderedFacePartitionRefines fine lower ∧
        IsPreliminaryOrderedRegular fine upper ε ∧
        ∀ g,
          FacePartition.complexity (fine g) ≤
            (2 ^ (j + 1)) ^ n *
              FacePartition.complexity (lower g) := by
  obtain ⟨n, hn, hregular⟩ :=
    exists_preliminaryOrderedRegularityRun_index_before
      lower upper hε hlong
  exact
    ⟨n,
      preliminaryOrderedRegularityRun lower upper ε n,
      hn,
      preliminaryOrderedRegularityRun_refines
        lower upper ε n,
      hregular,
      complexity_preliminaryOrderedRegularityRun_le
        lower upper ε n⟩

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def boundaryBooleanAssignmentOfBoolean
    {G : Type*} {j : ℕ}
    (b : BooleanCutAssignment G (j + 1)) :
    BoundaryBooleanCutAssignment G j :=
  fun i z => b ⟨i, z⟩

def booleanAssignmentOfBoundary
    {G : Type*} {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j) :
    BooleanCutAssignment G (j + 1) :=
  fun q => b q.1 q.2

@[simp]
theorem booleanAssignmentOfBoundary_ofBoolean
    {G : Type*} {j : ℕ}
    (b : BooleanCutAssignment G (j + 1)) :
    booleanAssignmentOfBoundary
        (boundaryBooleanAssignmentOfBoolean b) = b := by
  funext q
  cases q
  rfl

@[simp]
theorem boundaryBooleanAssignmentOfBoolean_ofBoundary
    {G : Type*} {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j) :
    boundaryBooleanAssignmentOfBoolean
        (booleanAssignmentOfBoundary b) = b := by
  funext i z
  rfl

def booleanBoundaryAssignmentEquiv
    (G : Type*) (j : ℕ) :
    BooleanCutAssignment G (j + 1) ≃
      BoundaryBooleanCutAssignment G j where
  toFun := boundaryBooleanAssignmentOfBoolean
  invFun := booleanAssignmentOfBoundary
  left_inv := booleanAssignmentOfBoundary_ofBoolean
  right_inv := boundaryBooleanAssignmentOfBoolean_ofBoundary

@[simp]
theorem booleanAssignmentOfBoundary_equiv_apply
    {G : Type*} {j : ℕ}
    (b : BooleanCutAssignment G (j + 1)) :
    booleanAssignmentOfBoundary
        ((booleanBoundaryAssignmentEquiv G j) b) = b :=
  booleanAssignmentOfBoundary_ofBoolean b

def boundaryBernoulliWeight
    {G : Type*} [Fintype G] {j : ℕ}
    (u : CutTestFamily G (j + 1))
    (b : BoundaryBooleanCutAssignment G j) : ℝ :=
  bernoulliAssignmentWeight
    (cutTestCoordinateValue u)
    (booleanAssignmentOfBoundary b)

theorem sum_boundaryBernoulliWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (u : CutTestFamily G (j + 1)) :
    ∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b = 1 := by
  classical
  calc
    (∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b) =
        ∑ b : BooleanCutAssignment G (j + 1),
          bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b := by
      symm
      exact
        Fintype.sum_equiv
          (booleanBoundaryAssignmentEquiv G j)
          (fun b : BooleanCutAssignment G (j + 1) =>
            bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b)
          (fun b : BoundaryBooleanCutAssignment G j =>
            boundaryBernoulliWeight u b)
          (fun b => by simp [boundaryBernoulliWeight])
    _ = 1 :=
      sum_bernoulliAssignmentWeight
        (cutTestCoordinateValue u)

theorem boundaryBernoulliWeight_nonneg
    {G : Type*} [Fintype G]
    {j : ℕ}
    (u : CutTestFamily G (j + 1))
    (hu : IsBoundedCutTest u)
    (b : BoundaryBooleanCutAssignment G j) :
    0 ≤ boundaryBernoulliWeight u b := by
  exact
    bernoulliAssignmentWeight_nonneg
      (p := cutTestCoordinateValue u)
      (fun q => hu.nonneg q.1 q.2)
      (fun q => hu.le_one q.1 q.2)
      (booleanAssignmentOfBoundary b)

theorem boundaryBooleanComponentCut_eval
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j)
    (i : Fin (j + 1)) (z : Fin j → G) :
    (boundaryBooleanComponentCut b i).eval z =
      booleanValue (booleanAssignmentOfBoundary b) ⟨i, z⟩ := by
  classical
  by_cases h : b i z = true
  · have hz : z ∈ boundaryBooleanComponentCut b i := by
      rw [mem_boundaryBooleanComponentCut]
      exact h
    rw [BooleanCutTest.eval_of_mem _ hz]
    simp [booleanValue, booleanAssignmentOfBoundary, h]
  · have hz : z ∉ boundaryBooleanComponentCut b i := by
      rw [mem_boundaryBooleanComponentCut]
      exact h
    rw [BooleanCutTest.eval_of_not_mem _ hz]
    simp [booleanValue, booleanAssignmentOfBoundary, h]

theorem eraseBoundaryCoordinate_eq_eraseCoordinate
    {G : Type*} {j : ℕ}
    (i : Fin (j + 1)) (x : Fin (j + 1) → G) :
    eraseBoundaryCoordinate i x = eraseCoordinate i x :=
  rfl

theorem boundaryBooleanCutSupport_eq_booleanFaceCutSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j) :
    boundaryBooleanCutSupport b =
      booleanFaceCutSupport (booleanAssignmentOfBoundary b) := by
  classical
  ext x
  rw [mem_boundaryBooleanCutSupport,
    mem_booleanFaceCutSupport]
  simp only [booleanAssignmentOfBoundary,
    eraseBoundaryCoordinate_eq_eraseCoordinate]

theorem boundaryBooleanCutSupport_eval
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (b : BoundaryBooleanCutAssignment G j)
    (x : Fin (j + 1) → G) :
    (boundaryBooleanCutSupport b).eval x =
      cutTestProduct
        (cutTestFamilyOfBooleanAssignment
          (booleanAssignmentOfBoundary b)) x := by
  rw [boundaryBooleanCutSupport_eq_booleanFaceCutSupport,
    booleanFaceCutSupport_eval]

theorem boundaryFactor_eq_sum_boolean
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (u : CutTestFamily G (j + 1))
    (i : Fin (j + 1)) (z : Fin j → G) :
    u i z =
      ∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b *
          (boundaryBooleanComponentCut b i).eval z := by
  classical
  have hmoment :
      (∑ b : BooleanCutAssignment G (j + 1),
          bernoulliAssignmentWeight
              (cutTestCoordinateValue u) b *
            booleanValue b ⟨i, z⟩) =
        u i z := by
    simpa [cutTestCoordinateValue] using
      (sum_bernoulliAssignmentWeight_mul_selected
        (cutTestCoordinateValue u)
        ({⟨i, z⟩} :
          Finset (CutTestCoordinate G (j + 1))))
  rw [← hmoment]
  exact
    Fintype.sum_equiv
      (booleanBoundaryAssignmentEquiv G j)
      (fun b : BooleanCutAssignment G (j + 1) =>
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          booleanValue b ⟨i, z⟩)
      (fun b : BoundaryBooleanCutAssignment G j =>
        boundaryBernoulliWeight u b *
          (boundaryBooleanComponentCut b i).eval z)
      (fun b => by
        simp [boundaryBernoulliWeight,
          boundaryBooleanComponentCut_eval])

theorem boundaryCutProduct_eq_sum_boolean
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (u : CutTestFamily G (j + 1))
    (x : Fin (j + 1) → G) :
    cutTestProduct u x =
      ∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b *
          (boundaryBooleanCutSupport b).eval x := by
  classical
  rw [cutTestProduct_eq_sum_boolean]
  exact
    Fintype.sum_equiv
      (booleanBoundaryAssignmentEquiv G j)
      (fun b : BooleanCutAssignment G (j + 1) =>
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          cutTestProduct
            (cutTestFamilyOfBooleanAssignment b) x)
      (fun b : BoundaryBooleanCutAssignment G j =>
        boundaryBernoulliWeight u b *
          (boundaryBooleanCutSupport b).eval x)
      (fun b => by
        simp [boundaryBernoulliWeight,
          boundaryBooleanCutSupport_eval])

namespace FaceRegularityState

theorem faceCutCorrelation_eq_sum_boundaryBoolean
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (S : FaceRegularityState (Fin (j + 1) → G))
    (f : (Fin (j + 1) → G) → ℝ)
    (u : CutTestFamily G (j + 1)) :
    S.faceCutCorrelation f u =
      ∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b *
          S.booleanCutCorrelation f
            (boundaryBooleanCutSupport b) := by
  classical
  rw [S.faceCutCorrelation_eq_sum_boolean]
  exact
    Fintype.sum_equiv
      (booleanBoundaryAssignmentEquiv G j)
      (fun b : BooleanCutAssignment G (j + 1) =>
        bernoulliAssignmentWeight
            (cutTestCoordinateValue u) b *
          S.faceCutCorrelation f
            (cutTestFamilyOfBooleanAssignment b))
      (fun b : BoundaryBooleanCutAssignment G j =>
        boundaryBernoulliWeight u b *
          S.booleanCutCorrelation f
            (boundaryBooleanCutSupport b))
      (fun b => by
        rw [S.faceCutCorrelation_boolean]
        simp [boundaryBernoulliWeight,
          boundaryBooleanCutSupport_eq_booleanFaceCutSupport])

theorem abs_faceCutCorrelation_le_of_boundaryBoolean
    {G : Type*} [Fintype G] [DecidableEq G]
    {j : ℕ}
    (S : FaceRegularityState (Fin (j + 1) → G))
    (f : (Fin (j + 1) → G) → ℝ)
    {ε : ℝ}
    (u : CutTestFamily G (j + 1))
    (hu : IsBoundedCutTest u)
    (hboolean :
      ∀ b : BoundaryBooleanCutAssignment G j,
        |S.booleanCutCorrelation f
          (boundaryBooleanCutSupport b)| ≤ ε) :
    |S.faceCutCorrelation f u| ≤ ε := by
  rw [S.faceCutCorrelation_eq_sum_boundaryBoolean]
  calc
    |∑ b : BoundaryBooleanCutAssignment G j,
        boundaryBernoulliWeight u b *
          S.booleanCutCorrelation f
            (boundaryBooleanCutSupport b)| ≤
        ∑ b : BoundaryBooleanCutAssignment G j,
          |boundaryBernoulliWeight u b *
            S.booleanCutCorrelation f
              (boundaryBooleanCutSupport b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤
        ∑ b : BoundaryBooleanCutAssignment G j,
          boundaryBernoulliWeight u b * ε := by
      apply Finset.sum_le_sum
      intro b _
      have hw : 0 ≤ boundaryBernoulliWeight u b :=
        boundaryBernoulliWeight_nonneg u hu b
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hboolean b) hw
    _ = ε := by
      rw [← Finset.sum_mul,
        sum_boundaryBernoulliWeight, one_mul]

end FaceRegularityState

def IsPreliminaryOrderedBoundedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) : Prop :=
  ∀ (e : OrderedFace k (j + 1))
      (a : (upper e).parts),
    (⟨orderedBoundaryPartition lower e⟩ :
      FaceRegularityState (Fin (j + 1) → G)).IsFaceCutRegular
        (partitionAtomIndicator (upper e) a) ε

theorem IsPreliminaryOrderedRegular.toBounded
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {lower : OrderedFacePartitionSystem G k j}
    {upper : OrderedFacePartitionSystem G k (j + 1)}
    {ε : ℝ}
    (hregular :
      IsPreliminaryOrderedRegular lower upper ε) :
    IsPreliminaryOrderedBoundedRegular
      lower upper ε := by
  intro e a u hu
  exact
    FaceRegularityState.abs_faceCutCorrelation_le_of_boundaryBoolean
      (⟨orderedBoundaryPartition lower e⟩ :
        FaceRegularityState (Fin (j + 1) → G))
      (partitionAtomIndicator (upper e) a)
      u hu (fun b => hregular e a b)

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedGoodAtoms
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def partitionAtomAt
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (x : Ω) :
    P.parts :=
  ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩

@[simp]
theorem partitionAtomAt_val
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (x : Ω) :
    (partitionAtomAt P x).1 = P.part x :=
  rfl

@[simp]
theorem partitionAtomAt_eq_iff_mem
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (x : Ω) (a : P.parts) :
    partitionAtomAt P x = a ↔ x ∈ a.1 := by
  constructor
  · intro h
    rw [← h]
    exact P.mem_part (Finset.mem_univ x)
  · intro hx
    apply Subtype.ext
    exact P.part_eq_of_mem a.2 hx

theorem partitionAtomAt_eq_iff_mem_part
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (x y : Ω) :
    partitionAtomAt P y = partitionAtomAt P x ↔
      y ∈ P.part x := by
  rw [partitionAtomAt_eq_iff_mem]
  rfl

theorem partitionAtomIndicator_measurable
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (a : P.parts) :
    IsPartitionMeasurable P (partitionAtomIndicator P a) := by
  intro x y hy
  have hxy :
      partitionAtomAt P y = partitionAtomAt P x :=
    (partitionAtomAt_eq_iff_mem_part P x y).2 hy
  by_cases hx : x ∈ a.1
  · have hax : partitionAtomAt P x = a :=
      (partitionAtomAt_eq_iff_mem P x a).2 hx
    have hay : partitionAtomAt P y = a := hxy.trans hax
    have hy' : y ∈ a.1 :=
      (partitionAtomAt_eq_iff_mem P y a).1 hay
    simp [partitionAtomIndicator_of_mem P a hx,
      partitionAtomIndicator_of_mem P a hy']
  · have hy' : y ∉ a.1 := by
      intro hya
      have hay : partitionAtomAt P y = a :=
        (partitionAtomAt_eq_iff_mem P y a).2 hya
      have hax : partitionAtomAt P x = a :=
        hxy.symm.trans hay
      exact hx ((partitionAtomAt_eq_iff_mem P x a).1 hax)
    simp [partitionAtomIndicator_of_not_mem P a hx,
      partitionAtomIndicator_of_not_mem P a hy']

def partitionAtomUnion
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) :
    Finset Ω :=
  s.biUnion fun a => a.1

@[simp]
theorem mem_partitionAtomUnion
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) (x : Ω) :
    x ∈ partitionAtomUnion P s ↔
      ∃ a ∈ s, x ∈ a.1 := by
  simp [partitionAtomUnion]

theorem mem_partitionAtomUnion_iff_atomAt_mem
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) (x : Ω) :
    x ∈ partitionAtomUnion P s ↔
      partitionAtomAt P x ∈ s := by
  constructor
  · intro hx
    obtain ⟨a, ha, hxa⟩ :=
      (mem_partitionAtomUnion P s x).1 hx
    have hcanonical :
        partitionAtomAt P x = a :=
      (partitionAtomAt_eq_iff_mem P x a).2 hxa
    simpa [hcanonical] using ha
  · intro hx
    exact
      (mem_partitionAtomUnion P s x).2
        ⟨partitionAtomAt P x, hx,
          P.mem_part (Finset.mem_univ x)⟩

theorem selectedPartitionAtoms_pairwiseDisjoint
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) :
    (↑s : Set P.parts).PairwiseDisjoint
      (fun a => a.1) := by
  intro a _ha b _hb hab
  exact
    P.disjoint a.2 b.2
      (fun hv => hab (Subtype.ext hv))

theorem card_partitionAtomUnion
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) :
    (partitionAtomUnion P s).card =
      ∑ a ∈ s, a.1.card := by
  exact Finset.card_biUnion
    (selectedPartitionAtoms_pairwiseDisjoint P s)

theorem finsetIndicator_partitionAtomUnion
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) (x : Ω) :
    finsetIndicator (partitionAtomUnion P s) x =
      ∑ a ∈ s, partitionAtomIndicator P a x := by
  classical
  by_cases hx : x ∈ partitionAtomUnion P s
  · obtain ⟨a, ha, hxa⟩ :=
      (mem_partitionAtomUnion P s x).1 hx
    rw [finsetIndicator_of_mem hx,
      Finset.sum_eq_single a]
    · exact (partitionAtomIndicator_of_mem P a hxa).symm
    · intro b hb hba
      apply partitionAtomIndicator_of_not_mem
      intro hxb
      have hab : b = a := by
        apply Subtype.ext
        exact P.eq_of_mem_parts b.2 a.2 hxb hxa
      exact hba hab
    · intro hnot
      exact (hnot ha).elim
  · rw [finsetIndicator_of_not_mem hx]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    apply partitionAtomIndicator_of_not_mem
    intro hxa
    exact hx
      ((mem_partitionAtomUnion P s x).2 ⟨a, ha, hxa⟩)

theorem mean_finsetIndicator_partitionAtomUnion
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) :
    mean (finsetIndicator (partitionAtomUnion P s)) =
      ∑ a ∈ s, mean (partitionAtomIndicator P a) := by
  rw [show
      finsetIndicator (partitionAtomUnion P s) =
        fun x => ∑ a ∈ s, partitionAtomIndicator P a x by
    funext x
    exact finsetIndicator_partitionAtomUnion P s x]
  unfold mean
  exact
    Finset.expect_sum_comm
      (Finset.univ : Finset Ω) s
      (fun x a => partitionAtomIndicator P a x)

theorem partitionAtomUnion_indicator_measurable
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset P.parts) :
    IsPartitionMeasurable P
      (finsetIndicator (partitionAtomUnion P s)) := by
  intro x y hy
  have hxy :
      partitionAtomAt P y = partitionAtomAt P x :=
    (partitionAtomAt_eq_iff_mem_part P x y).2 hy
  have hmem :
      y ∈ partitionAtomUnion P s ↔
        x ∈ partitionAtomUnion P s := by
    rw [mem_partitionAtomUnion_iff_atomAt_mem,
      mem_partitionAtomUnion_iff_atomAt_mem, hxy]
  by_cases hx : x ∈ partitionAtomUnion P s
  · have hy' : y ∈ partitionAtomUnion P s := hmem.mpr hx
    simp [finsetIndicator_of_mem hx,
      finsetIndicator_of_mem hy']
  · have hy' : y ∉ partitionAtomUnion P s :=
      fun h => hx (hmem.mp h)
    simp [finsetIndicator_of_not_mem hx,
      finsetIndicator_of_not_mem hy']

theorem mean_mul_partitionAtomIndicator
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (a : P.parts) :
    mean (fun x => f x * partitionAtomIndicator P a x) =
      conditionalMean P f (P.representative a) *
        mean (partitionAtomIndicator P a) := by
  rw [FaceRegularityState.mean_mul_eq_mean_conditionalMean_mul
    P f (partitionAtomIndicator P a)
    (partitionAtomIndicator_measurable P a)]
  rw [← mean_smul]
  apply congrArg mean
  funext x
  by_cases hx : x ∈ a.1
  · rw [partitionAtomIndicator_of_mem P a hx,
      mul_one, mul_one]
    have hrep :
        P.representative a ∈ P.part x := by
      rw [P.part_eq_of_mem a.2 hx]
      exact P.representative_mem a
    exact
      (conditionalMean_eq_of_mem_part P f hrep).symm
  · rw [partitionAtomIndicator_of_not_mem P a hx,
      mul_zero, mul_zero]

theorem mean_mul_partitionAtomIndicator_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (a : P.parts)
    {β : ℝ}
    (hβ : conditionalMean P f (P.representative a) ≤ β) :
    mean (fun x => f x * partitionAtomIndicator P a x) ≤
      β * mean (partitionAtomIndicator P a) := by
  rw [mean_mul_partitionAtomIndicator P f a]
  apply mul_le_mul_of_nonneg_right hβ
  exact mean_nonneg fun x =>
    partitionAtomIndicator_nonneg P a x

noncomputable def smallAverageBaseAtoms
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (α : ℝ) :
    Finset P.parts := by
  classical
  exact (Finset.univ : Finset P.parts).filter fun b =>
    conditionalMean P f (P.representative b) < α

noncomputable def smallAverageBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (α : ℝ) :
    Finset Ω :=
  partitionAtomUnion P (smallAverageBaseAtoms P f α)

@[simp]
theorem mem_smallAverageBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (α : ℝ)
    (x : Ω) :
    x ∈ smallAverageBaseSupport P f α ↔
      conditionalMean P f x < α := by
  rw [smallAverageBaseSupport,
    mem_partitionAtomUnion_iff_atomAt_mem]
  simp only [smallAverageBaseAtoms, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hrep :
      P.representative (partitionAtomAt P x) ∈
        P.part x := by
    exact P.representative_mem (partitionAtomAt P x)
  have heq :=
    conditionalMean_eq_of_mem_part P f hrep
  rw [heq]

theorem mean_indicator_inter_smallAverageBaseSupport_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P : FacePartition Ω) (A : Finset Ω)
    {α : ℝ} (hα : 0 ≤ α) :
    mean (finsetIndicator
      (A ∩ smallAverageBaseSupport P (finsetIndicator A) α)) ≤
      α := by
  rw [show
      finsetIndicator
          (A ∩ smallAverageBaseSupport P (finsetIndicator A) α) =
        fun x =>
          finsetIndicator A x *
            finsetIndicator
              (smallAverageBaseSupport
                P (finsetIndicator A) α) x by
    funext x
    by_cases hxA : x ∈ A <;>
      by_cases hxB :
        x ∈ smallAverageBaseSupport P (finsetIndicator A) α <;>
      simp [hxA, hxB]]
  rw [FaceRegularityState.mean_mul_eq_mean_conditionalMean_mul
    P (finsetIndicator A)
      (finsetIndicator
        (smallAverageBaseSupport P (finsetIndicator A) α))
      (partitionAtomUnion_indicator_measurable P
        (smallAverageBaseAtoms P (finsetIndicator A) α))]
  calc
    mean (fun x =>
        conditionalMean P (finsetIndicator A) x *
          finsetIndicator
            (smallAverageBaseSupport P
              (finsetIndicator A) α) x) ≤
        mean (fun _x : Ω => α) := by
      apply mean_mono
      intro x
      by_cases hx :
          x ∈ smallAverageBaseSupport P (finsetIndicator A) α
      · rw [finsetIndicator_of_mem hx, mul_one]
        exact
          (mem_smallAverageBaseSupport
            P (finsetIndicator A) α x).1 hx |>.le
      · rw [finsetIndicator_of_not_mem hx, mul_zero]
        exact hα
    _ = α := mean_const α

noncomputable def largeAverageBaseAtoms
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (β : ℝ) :
    Finset P.parts := by
  classical
  exact (Finset.univ : Finset P.parts).filter fun b =>
    β < conditionalMean P f (P.representative b)

noncomputable def largeAverageBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (β : ℝ) :
    Finset Ω :=
  partitionAtomUnion P (largeAverageBaseAtoms P f β)

@[simp]
theorem mem_largeAverageBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ) (β : ℝ)
    (x : Ω) :
    x ∈ largeAverageBaseSupport P f β ↔
      β < conditionalMean P f x := by
  rw [largeAverageBaseSupport,
    mem_partitionAtomUnion_iff_atomAt_mem]
  simp only [largeAverageBaseAtoms, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hrep :
      P.representative (partitionAtomAt P x) ∈
        P.part x := by
    exact P.representative_mem (partitionAtomAt P x)
  have heq :=
    conditionalMean_eq_of_mem_part P f hrep
  rw [heq]

theorem mul_mean_indicator_largeAverageBaseSupport_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    {β : ℝ} (_hβ : 0 ≤ β) :
    β * mean (finsetIndicator
        (largeAverageBaseSupport P f β)) ≤
      mean f := by
  rw [← mean_smul]
  calc
    mean (fun x =>
        β * finsetIndicator
          (largeAverageBaseSupport P f β) x) ≤
        mean (conditionalMean P f) := by
      apply mean_mono
      intro x
      by_cases hx : x ∈ largeAverageBaseSupport P f β
      · rw [finsetIndicator_of_mem hx, mul_one]
        exact
          (mem_largeAverageBaseSupport P f β x).1 hx |>.le
      · rw [finsetIndicator_of_not_mem hx, mul_zero]
        exact conditionalMean_nonneg P hf x
    _ = mean f := mean_conditionalMean P f

theorem mean_indicator_largeAverageBaseSupport_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (f : Ω → ℝ)
    (hf : ∀ x, 0 ≤ f x)
    {β : ℝ} (hβ : 0 < β) :
    mean (finsetIndicator
        (largeAverageBaseSupport P f β)) ≤
      mean f / β := by
  apply (le_div_iff₀ hβ).2
  simpa [mul_comm] using
    mul_mean_indicator_largeAverageBaseSupport_le
      P f hf hβ.le

noncomputable def atomBoundaryDefect
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (x : Ω) : ℝ :=
  conditionalMean fine (partitionAtomIndicator upper a) x -
    conditionalMean coarse (partitionAtomIndicator upper a) x

noncomputable def atomBoundaryDefectSq
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (x : Ω) : ℝ :=
  atomBoundaryDefect fine coarse upper a x ^ 2

theorem atomBoundaryDefectSq_nonneg
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (x : Ω) :
    0 ≤ atomBoundaryDefectSq fine coarse upper a x :=
  sq_nonneg _

noncomputable def largeDefectBaseAtoms
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (β : ℝ) :
    Finset coarse.parts :=
  largeAverageBaseAtoms coarse
    (atomBoundaryDefectSq fine coarse upper a) β

noncomputable def largeDefectBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (β : ℝ) :
    Finset Ω :=
  partitionAtomUnion coarse
    (largeDefectBaseAtoms fine coarse upper a β)

@[simp]
theorem mem_largeDefectBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (β : ℝ) (x : Ω) :
    x ∈ largeDefectBaseSupport fine coarse upper a β ↔
      β <
        conditionalMean coarse
          (atomBoundaryDefectSq fine coarse upper a) x := by
  exact
    mem_largeAverageBaseSupport coarse
      (atomBoundaryDefectSq fine coarse upper a) β x

theorem mean_atomBoundaryDefectSq_le_atomEnergy_sub
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fine coarse : FacePartition Ω}
    (hfc : fine ≤ coarse)
    (upper : FacePartition Ω) (a : upper.parts) :
    mean (atomBoundaryDefectSq fine coarse upper a) ≤
      partitionAtomEnergy fine upper -
        partitionAtomEnergy coarse upper := by
  rw [partitionAtomEnergy_sub_eq_sum_mean_sq hfc upper]
  exact
    Finset.single_le_sum
      (s := (Finset.univ : Finset upper.parts))
      (f := fun b =>
        mean (fun x =>
          (conditionalMean fine
                (partitionAtomIndicator upper b) x -
            conditionalMean coarse
                (partitionAtomIndicator upper b) x) ^ 2))
      (fun b _ => mean_nonneg fun x => sq_nonneg _)
      (Finset.mem_univ a)

theorem mul_mean_indicator_largeDefectBaseSupport_le_atomEnergy_sub
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fine coarse : FacePartition Ω}
    (hfc : fine ≤ coarse)
    (upper : FacePartition Ω) (a : upper.parts)
    {β : ℝ} (hβ : 0 ≤ β) :
    β * mean (finsetIndicator
        (largeDefectBaseSupport fine coarse upper a β)) ≤
      partitionAtomEnergy fine upper -
        partitionAtomEnergy coarse upper := by
  exact
    (mul_mean_indicator_largeAverageBaseSupport_le
      coarse (atomBoundaryDefectSq fine coarse upper a)
      (atomBoundaryDefectSq_nonneg fine coarse upper a)
      hβ).trans
      (mean_atomBoundaryDefectSq_le_atomEnergy_sub
        hfc upper a)

theorem mean_indicator_largeDefectBaseSupport_le_atomEnergy_sub_div
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fine coarse : FacePartition Ω}
    (hfc : fine ≤ coarse)
    (upper : FacePartition Ω) (a : upper.parts)
    {β : ℝ} (hβ : 0 < β) :
    mean (finsetIndicator
        (largeDefectBaseSupport fine coarse upper a β)) ≤
      (partitionAtomEnergy fine upper -
        partitionAtomEnergy coarse upper) / β := by
  apply (le_div_iff₀ hβ).2
  simpa [mul_comm] using
    mul_mean_indicator_largeDefectBaseSupport_le_atomEnergy_sub
      hfc upper a hβ.le

noncomputable def atomBadBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts) (α β : ℝ) :
    Finset Ω :=
  smallAverageBaseSupport coarse
      (partitionAtomIndicator upper a) α ∪
    largeDefectBaseSupport fine coarse upper a β

theorem mean_indicator_inter_union_le_add
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A B C : Finset Ω) :
    mean (finsetIndicator (A ∩ (B ∪ C))) ≤
      mean (finsetIndicator (A ∩ B)) +
        mean (finsetIndicator C) := by
  rw [← mean_add]
  apply mean_mono
  intro x
  by_cases hx : x ∈ A ∩ (B ∪ C)
  · rw [finsetIndicator_of_mem hx]
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hxB | hxC
    · have hxAB : x ∈ A ∩ B :=
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxB⟩
      rw [finsetIndicator_of_mem hxAB]
      exact le_add_of_nonneg_right
        (by
          by_cases hxc : x ∈ C <;> simp [hxc])
    · rw [finsetIndicator_of_mem hxC]
      exact le_add_of_nonneg_left
        (by
          by_cases hxab : x ∈ A ∩ B <;> simp [hxab])
  · rw [finsetIndicator_of_not_mem hx]
    exact add_nonneg
      (by
        by_cases hxab : x ∈ A ∩ B <;> simp [hxab])
      (by
        by_cases hxc : x ∈ C <;> simp [hxc])

theorem mean_indicator_atom_inter_badBaseSupport_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {fine coarse : FacePartition Ω}
    (hfc : fine ≤ coarse)
    (upper : FacePartition Ω) (a : upper.parts)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (a.1 ∩ atomBadBaseSupport fine coarse upper a α β)) ≤
      α +
        (partitionAtomEnergy fine upper -
          partitionAtomEnergy coarse upper) / β := by
  calc
    mean (finsetIndicator
        (a.1 ∩ atomBadBaseSupport fine coarse upper a α β)) ≤
        mean (finsetIndicator
          (a.1 ∩ smallAverageBaseSupport coarse
            (partitionAtomIndicator upper a) α)) +
        mean (finsetIndicator
          (largeDefectBaseSupport fine coarse upper a β)) := by
      exact
        mean_indicator_inter_union_le_add
          a.1
          (smallAverageBaseSupport coarse
            (partitionAtomIndicator upper a) α)
          (largeDefectBaseSupport fine coarse upper a β)
    _ ≤
        α +
          (partitionAtomEnergy fine upper -
            partitionAtomEnergy coarse upper) / β :=
      add_le_add
        (mean_indicator_inter_smallAverageBaseSupport_le
          coarse a.1 hα)
        (mean_indicator_largeDefectBaseSupport_le_atomEnergy_sub_div
          hfc upper a hβ)

def orderedFaceAtomAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k j) (x : Fin j → G) :
    (P e).parts :=
  partitionAtomAt (P e) x

@[simp]
theorem orderedFaceAtomAt_val
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k j) (x : Fin j → G) :
    (orderedFaceAtomAt P e x).1 = (P e).part x :=
  rfl

theorem orderedBoundaryAtomAt_eq_iff
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (P : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (x y : Fin (j + 1) → G) :
    orderedBoundaryAtomAt P e y =
        orderedBoundaryAtomAt P e x ↔
      ∀ i : Fin (j + 1),
        orderedFaceAtomAt P (eraseBoundaryFace e i)
            (eraseBoundaryCoordinate i y) =
          orderedFaceAtomAt P (eraseBoundaryFace e i)
            (eraseBoundaryCoordinate i x) := by
  rw [Subtype.ext_iff,
    orderedBoundaryAtomAt_val,
    orderedBoundaryAtomAt_val]
  constructor
  · intro h i
    apply Subtype.ext
    rw [orderedFaceAtomAt_val, orderedFaceAtomAt_val]
    have hmem :
        y ∈ (orderedBoundaryPartition P e).part x := by
      rw [← h]
      exact
        (orderedBoundaryPartition P e).mem_part
          (Finset.mem_univ y)
    exact
      (mem_orderedBoundaryPartition_part_iff_part_eq
        P e x y).1 hmem i
  · intro h
    apply
      (orderedBoundaryPartition P e).part_eq_of_mem
        ((orderedBoundaryPartition P e).part_mem.2
          (Finset.mem_univ x))
    apply
      (mem_orderedBoundaryPartition_part_iff_part_eq
        P e x y).2
    intro i
    exact congrArg Subtype.val (h i)

noncomputable def orderedAtomBoundaryDefect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (x : Fin (j + 1) → G) : ℝ :=
  atomBoundaryDefect
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    upper a x

noncomputable def orderedBoundaryAtomMass
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : (orderedBoundaryPartition coarse e).parts) : ℝ :=
  mean
    (partitionAtomIndicator
      (orderedBoundaryPartition coarse e) b)

noncomputable def orderedLocalizedAtomDefectSq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts)
    (b : (orderedBoundaryPartition coarse e).parts) : ℝ :=
  mean fun x =>
    orderedAtomBoundaryDefect fine coarse e upper a x ^ 2 *
      partitionAtomIndicator
        (orderedBoundaryPartition coarse e) b x

theorem orderedLocalizedAtomDefectSq_eq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts)
    (b : (orderedBoundaryPartition coarse e).parts) :
    orderedLocalizedAtomDefectSq fine coarse e upper a b =
      conditionalMean (orderedBoundaryPartition coarse e)
          (fun x =>
            orderedAtomBoundaryDefect
              fine coarse e upper a x ^ 2)
          ((orderedBoundaryPartition coarse e).representative b) *
        orderedBoundaryAtomMass coarse e b := by
  exact
    mean_mul_partitionAtomIndicator
      (orderedBoundaryPartition coarse e)
      (fun x =>
        orderedAtomBoundaryDefect fine coarse e upper a x ^ 2)
      b

theorem orderedLocalizedAtomDefectSq_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts)
    (b : (orderedBoundaryPartition coarse e).parts)
    {β : ℝ}
    (hβ :
      conditionalMean (orderedBoundaryPartition coarse e)
          (fun x =>
            orderedAtomBoundaryDefect
              fine coarse e upper a x ^ 2)
          ((orderedBoundaryPartition coarse e).representative b) ≤
        β) :
    orderedLocalizedAtomDefectSq fine coarse e upper a b ≤
      β * orderedBoundaryAtomMass coarse e b := by
  exact
    mean_mul_partitionAtomIndicator_le
      (orderedBoundaryPartition coarse e)
      (fun x =>
        orderedAtomBoundaryDefect fine coarse e upper a x ^ 2)
      b hβ

noncomputable def orderedLargeDefectBaseAtoms
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (β : ℝ) :
    Finset (orderedBoundaryPartition coarse e).parts :=
  largeDefectBaseAtoms
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    upper a β

noncomputable def orderedLargeDefectBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (β : ℝ) :
    Finset (Fin (j + 1) → G) :=
  largeDefectBaseSupport
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    upper a β

noncomputable def orderedAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (α β : ℝ) :
    Finset (Fin (j + 1) → G) :=
  atomBadBaseSupport
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    upper a α β

theorem mul_mean_indicator_orderedLargeDefectBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts)
    {β : ℝ} (hβ : 0 ≤ β) :
    β * mean (finsetIndicator
        (orderedLargeDefectBaseSupport
          fine coarse e upper a β)) ≤
      orderedAtomEnergy fine e upper -
        orderedAtomEnergy coarse e upper := by
  exact
    mul_mean_indicator_largeDefectBaseSupport_le_atomEnergy_sub
      (orderedBoundaryPartition_mono hfc e)
      upper a hβ

theorem mean_indicator_orderedAtom_inter_badBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (a.1 ∩ orderedAtomBadBaseSupport
          fine coarse e upper a α β)) ≤
      α +
        (orderedAtomEnergy fine e upper -
          orderedAtomEnergy coarse e upper) / β := by
  exact
    mean_indicator_atom_inter_badBaseSupport_le
      (orderedBoundaryPartition_mono hfc e)
      upper a hα hβ

def OrderedAtomIsGoodAtBoundary
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (x : Fin (j + 1) → G)
    (α β : ℝ) : Prop :=
  α ≤
      orderedBoundaryStructured coarse e
        (partitionAtomIndicator upper a) x ∧
    conditionalMean (orderedBoundaryPartition coarse e)
        (fun y => orderedAtomBoundaryDefect
          fine coarse e upper a y ^ 2) x ≤
      β

theorem orderedAtomIsGoodAtBoundary_of_not_mem_badBase
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (x : Fin (j + 1) → G)
    (α β : ℝ)
    (hx : x ∉ orderedAtomBadBaseSupport
      fine coarse e upper a α β) :
    OrderedAtomIsGoodAtBoundary
      fine coarse e upper a x α β := by
  have hlow :
      x ∉ smallAverageBaseSupport
        (orderedBoundaryPartition coarse e)
        (partitionAtomIndicator upper a) α := by
    intro h
    exact hx (Finset.mem_union_left _ h)
  have hdefect :
      x ∉ orderedLargeDefectBaseSupport
        fine coarse e upper a β := by
    intro h
    exact hx (Finset.mem_union_right _ h)
  constructor
  · exact not_lt.mp
      (fun h =>
        hlow
          ((mem_smallAverageBaseSupport
            (orderedBoundaryPartition coarse e)
            (partitionAtomIndicator upper a) α x).2 h))
  · exact not_lt.mp
      (fun h =>
        hdefect
          ((mem_largeDefectBaseSupport
            (orderedBoundaryPartition fine e)
            (orderedBoundaryPartition coarse e)
            upper a β x).2 h))

theorem OrderedAtomIsGoodAtBoundary.localized_defect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (a : upper.parts) (x : Fin (j + 1) → G)
    (α β : ℝ)
    (hgood :
      OrderedAtomIsGoodAtBoundary
        fine coarse e upper a x α β) :
    orderedLocalizedAtomDefectSq
        fine coarse e upper a
        (orderedBoundaryAtomAt coarse e x) ≤
      β *
        orderedBoundaryAtomMass coarse e
          (orderedBoundaryAtomAt coarse e x) := by
  apply orderedLocalizedAtomDefectSq_le
  have hrep :
      (orderedBoundaryPartition coarse e).representative
          (orderedBoundaryAtomAt coarse e x) ∈
        (orderedBoundaryPartition coarse e).part x := by
    exact
      (orderedBoundaryPartition coarse e).representative_mem
        (orderedBoundaryAtomAt coarse e x)
  have heq :=
    conditionalMean_eq_of_mem_part
      (orderedBoundaryPartition coarse e)
      (fun y =>
        orderedAtomBoundaryDefect
          fine coarse e upper a y ^ 2)
      hrep
  rw [heq]
  exact hgood.2

structure ClosedOrderedAtomConfiguration
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) (C : OrderedPartitionComplex G k r) where
  witness : Fin k → G
  atom :
    (j : Fin (r + 1)) →
      (e : OrderedFace k j.1) →
        (C.partition j e).parts
  mem_atom :
    ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
      orderedFaceTuple e witness ∈ (atom j e).1

namespace ClosedOrderedAtomConfiguration

def ofTuple
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (C : OrderedPartitionComplex G k r)
    (x : Fin k → G) :
    ClosedOrderedAtomConfiguration G k r C where
  witness := x
  atom j e :=
    partitionAtomAt (C.partition j e)
      (orderedFaceTuple e x)
  mem_atom j e :=
    (C.partition j e).mem_part
      (Finset.mem_univ (orderedFaceTuple e x))

theorem atom_eq_partitionAtomAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (j : Fin (r + 1)) (e : OrderedFace k j.1) :
    A.atom j e =
      partitionAtomAt (C.partition j e)
        (orderedFaceTuple e A.witness) := by
  apply Subtype.ext
  exact
    ((C.partition j e).part_eq_of_mem
      (A.atom j e).2 (A.mem_atom j e)).symm

def IsGoodAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r fine)
    (j : ℕ) (hj : j < r)
    (e : OrderedFace k (j + 1))
    (α β : ℝ) : Prop :=
  OrderedAtomIsGoodAtBoundary
    (fine.layer j (Nat.le_of_lt hj))
    (coarse.layer j (Nat.le_of_lt hj))
    e
    (fine.partition
      ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
    (A.atom ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
    (orderedFaceTuple e A.witness)
    α β

def IsGood
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r fine)
    (α β : ℕ → ℝ) : Prop :=
  ∀ (j : ℕ) (hj : j < r) (e : OrderedFace k (j + 1)),
    A.IsGoodAt fine coarse j hj e (α (j + 1)) (β (j + 1))

theorem isGoodAt_of_not_mem_badBase
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r fine)
    (j : ℕ) (hj : j < r)
    (e : OrderedFace k (j + 1))
    (α β : ℝ)
    (havoid :
      orderedFaceTuple e A.witness ∉
        orderedAtomBadBaseSupport
          (fine.layer j (Nat.le_of_lt hj))
          (coarse.layer j (Nat.le_of_lt hj))
          e
          (fine.partition
            ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
          (A.atom ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
          α β) :
    A.IsGoodAt fine coarse j hj e α β :=
  orderedAtomIsGoodAtBoundary_of_not_mem_badBase
    (fine.layer j (Nat.le_of_lt hj))
    (coarse.layer j (Nat.le_of_lt hj))
    e
    (fine.partition
      ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
    (A.atom ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
    (orderedFaceTuple e A.witness)
    α β havoid

theorem isGood_of_avoids_badBases
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r fine)
    (α β : ℕ → ℝ)
    (havoid :
      ∀ (j : ℕ) (hj : j < r)
        (e : OrderedFace k (j + 1)),
        orderedFaceTuple e A.witness ∉
          orderedAtomBadBaseSupport
            (fine.layer j (Nat.le_of_lt hj))
            (coarse.layer j (Nat.le_of_lt hj))
            e
            (fine.partition
              ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
            (A.atom ⟨j + 1, Nat.succ_lt_succ hj⟩ e)
            (α (j + 1)) (β (j + 1))) :
    A.IsGood fine coarse α β := by
  intro j hj e
  exact
    A.isGoodAt_of_not_mem_badBase
      fine coarse j hj e
      (α (j + 1)) (β (j + 1))
      (havoid j hj e)

end ClosedOrderedAtomConfiguration

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedPatternPartition
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace OrderedPartitionComplex

def topLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r) :
    OrderedFacePartitionSystem G k r :=
  C.partition (Fin.last r)

def dropTop
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k (r + 1)) :
    OrderedPartitionComplex G k r where
  partition j := C.partition j.castSucc

def appendTop
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k (r + 1)) :
    OrderedPartitionComplex G k (r + 1) where
  partition j :=
    Fin.lastCases top (fun i => C.partition i) j

def withTopLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k r) :
    OrderedPartitionComplex G k r where
  partition j :=
    Fin.lastCases top (fun i => C.partition i.castSucc) j

@[simp]
theorem topLayer_appendTop
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k (r + 1)) :
    (appendTop C top).topLayer = top := by
  simp [topLayer, appendTop]

@[simp]
theorem dropTop_appendTop
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k (r + 1)) :
    (appendTop C top).dropTop = C := by
  cases C with
  | mk partition =>
      simp [dropTop, appendTop]

@[simp]
theorem topLayer_withTopLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k r) :
    (withTopLayer C top).topLayer = top := by
  simp [topLayer, withTopLayer]

@[simp]
theorem withTopLayer_partition_castSucc
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k (r + 1))
    (top : OrderedFacePartitionSystem G k (r + 1))
    (j : Fin (r + 1)) :
    (withTopLayer C top).partition j.castSucc =
      C.partition j.castSucc := by
  simp [withTopLayer]

@[simp]
theorem appendTop_partition_castSucc
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k (r + 1))
    (j : Fin (r + 1)) :
    (appendTop C top).partition j.castSucc =
      C.partition j := by
  simp [appendTop]

@[simp]
theorem appendTop_partition_last
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k (r + 1)) :
    (appendTop C top).partition (Fin.last (r + 1)) =
      top := by
  simp [appendTop]

@[simp]
theorem withTopLayer_partition_castSucc_general
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k r)
    (i : Fin r) :
    (withTopLayer C top).partition i.castSucc =
      C.partition i.castSucc := by
  simp [withTopLayer]

@[simp]
theorem appendTop_dropTop_topLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k (r + 1)) :
    appendTop C.dropTop C.topLayer = C := by
  cases C with
  | mk partition =>
      simp only [dropTop, topLayer, appendTop]
      congr 1
      funext j e
      cases j using Fin.lastCases <;>
        simp only [Fin.lastCases_last,
          Fin.lastCases_castSucc]

theorem dropTop_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k (r + 1)}
    (hfc : fine.Refines coarse) :
    fine.dropTop.Refines coarse.dropTop := by
  intro j e
  exact hfc j.castSucc e

theorem appendTop_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    {fineTop coarseTop :
      OrderedFacePartitionSystem G k (r + 1)}
    (hfc : fine.Refines coarse)
    (htop : OrderedFacePartitionRefines fineTop coarseTop) :
    (appendTop fine fineTop).Refines
      (appendTop coarse coarseTop) := by
  intro j e
  cases j using Fin.lastCases with
  | last =>
      simp only [appendTop, Fin.lastCases_last]
      change OrderedFace k (r + 1) at e
      change fineTop e ≤ coarseTop e
      exact htop e
  | cast i =>
      simp only [appendTop, Fin.lastCases_castSucc]
      change OrderedFace k i.1 at e
      change fine.partition i e ≤ coarse.partition i e
      exact hfc i e

theorem withTopLayer_refines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (top : OrderedFacePartitionSystem G k r)
    (htop : OrderedFacePartitionRefines top C.topLayer) :
    (withTopLayer C top).Refines C := by
  intro j e
  cases j using Fin.lastCases with
  | last =>
      simp only [withTopLayer, Fin.lastCases_last]
      change OrderedFace k r at e
      change top e ≤ C.partition (Fin.last r) e
      exact htop e
  | cast i =>
      simp only [withTopLayer, Fin.lastCases_castSucc]
      exact le_rfl

end OrderedPartitionComplex

structure OrderedCoarseFineComplex
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) where
  coarse : OrderedPartitionComplex G k r
  fine : OrderedPartitionComplex G k r
  refines : fine.Refines coarse

namespace OrderedCoarseFineComplex

theorem boundaryRefines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r j : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (hj : j < r)
    (e : OrderedFace k (j + 1)) :
    P.fine.boundary hj e ≤ P.coarse.boundary hj e :=
  OrderedPartitionComplex.boundary_mono P.refines hj e

noncomputable def faceAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) : ℝ :=
  orderedAtomEnergy
      (P.fine.partition j.castSucc) e
      (P.fine.partition j.succ e) -
    orderedAtomEnergy
      (P.coarse.partition j.castSucc) e
      (P.fine.partition j.succ e)

theorem faceAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    0 ≤ P.faceAtomEnergyGap j e := by
  apply sub_nonneg.mpr
  exact orderedAtomEnergy_mono
    (fun f => P.refines j.castSucc f)
    e (P.fine.partition j.succ e)

noncomputable def layerAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) : ℝ :=
  orderedLayerAtomEnergy
      (P.fine.partition j.castSucc)
      (P.fine.partition j.succ) -
    orderedLayerAtomEnergy
      (P.coarse.partition j.castSucc)
      (P.fine.partition j.succ)

theorem layerAtomEnergyGap_eq_sum_face
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    P.layerAtomEnergyGap j =
      ∑ e : OrderedFace k (j.1 + 1),
        P.faceAtomEnergyGap j e := by
  unfold layerAtomEnergyGap faceAtomEnergyGap
    orderedLayerAtomEnergy
  rw [Finset.sum_sub_distrib]
  rfl

theorem layerAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    0 ≤ P.layerAtomEnergyGap j := by
  apply sub_nonneg.mpr
  exact orderedLayerAtomEnergy_mono
    (fun e => P.refines j.castSucc e)
    (P.fine.partition j.succ)

theorem layerAtomEnergyGap_le_card
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    P.layerAtomEnergyGap j ≤
      (Fintype.card (OrderedFace k (j.1 + 1)) : ℝ) := by
  have hfine :=
    orderedLayerAtomEnergy_le_card
      (P.fine.partition j.castSucc)
      (P.fine.partition j.succ)
  have hcoarse :=
    orderedLayerAtomEnergy_nonneg
      (P.coarse.partition j.castSucc)
      (P.fine.partition j.succ)
  have hfine' :
      orderedLayerAtomEnergy
          (P.fine.partition j.castSucc)
          (P.fine.partition j.succ) ≤
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) := by
    convert hfine using 1
    rfl
  unfold layerAtomEnergyGap
  linarith

noncomputable def totalAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) : ℝ :=
  ∑ j : Fin r, P.layerAtomEnergyGap j

theorem totalAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    0 ≤ P.totalAtomEnergyGap := by
  exact Finset.sum_nonneg fun j _ =>
    P.layerAtomEnergyGap_nonneg j

theorem faceAtomEnergyGap_le_layer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    P.faceAtomEnergyGap j e ≤
      P.layerAtomEnergyGap j := by
  rw [P.layerAtomEnergyGap_eq_sum_face j]
  exact Finset.single_le_sum
    (fun f _ => P.faceAtomEnergyGap_nonneg j f)
    (Finset.mem_univ e)

theorem layerAtomEnergyGap_le_total
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    P.layerAtomEnergyGap j ≤
      P.totalAtomEnergyGap := by
  unfold totalAtomEnergyGap
  exact Finset.single_le_sum
    (fun i _ => P.layerAtomEnergyGap_nonneg i)
    (Finset.mem_univ j)

theorem faceAtomEnergyGap_le_total
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    P.faceAtomEnergyGap j e ≤
      P.totalAtomEnergyGap :=
  (P.faceAtomEnergyGap_le_layer j e).trans
    (P.layerAtomEnergyGap_le_total j)

theorem totalAtomEnergyGap_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    P.totalAtomEnergyGap ≤
      ∑ j : Fin r,
        (Fintype.card (OrderedFace k (j.1 + 1)) : ℝ) := by
  exact Finset.sum_le_sum fun j _ =>
    P.layerAtomEnergyGap_le_card j

end OrderedCoarseFineComplex

abbrev OrderedRegularityTolerance (r : ℕ) := Fin r → ℝ

abbrev OrderedRegularityBudget (r : ℕ) := Fin r → ℕ

abbrev OrderedRegularityStepSchedule (r : ℕ) := Fin r → ℕ

def IsFullyPreliminaryOrderedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r) : Prop :=
  ∀ j : Fin r,
    IsPreliminaryOrderedRegular
      (C.partition j.castSucc)
      (C.partition j.succ)
      (ε j)

def IsOrderedRegularityBudget
    (k r : ℕ)
    (ε : OrderedRegularityTolerance r)
    (m : OrderedRegularityBudget r) : Prop :=
  ∀ j : Fin r,
    (Fintype.card (OrderedFace k (j.1 + 1)) : ℝ) <
      (m j : ℝ) * (ε j) ^ 2

def HasOrderedRegularityComplexityBound
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (steps : OrderedRegularityStepSchedule r) : Prop :=
  ∀ (j : Fin r) (e : OrderedFace k j.1),
    FacePartition.complexity
        (fine.partition j.castSucc e) ≤
      (2 ^ (j.1 + 1)) ^ (steps j) *
        FacePartition.complexity
          (coarse.partition j.castSucc e)

structure FullOrderedRegularityCertificate
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (coarse : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (m : OrderedRegularityBudget r) where
  steps : OrderedRegularityStepSchedule r
  fine : OrderedPartitionComplex G k r
  refines : fine.Refines coarse
  topLayer_eq :
    fine.topLayer = coarse.topLayer
  steps_lt : ∀ j, steps j < m j
  regular :
    IsFullyPreliminaryOrderedRegular fine ε
  complexity :
    HasOrderedRegularityComplexityBound
      fine coarse steps

theorem exists_fullOrderedRegularityCertificate
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (m : OrderedRegularityBudget r)
    (hε : ∀ j, 0 ≤ ε j)
    (hbudget : IsOrderedRegularityBudget k r ε m) :
    Nonempty (FullOrderedRegularityCertificate C ε m) := by
  induction r with
  | zero =>
      let steps : OrderedRegularityStepSchedule 0 :=
        fun j => Fin.elim0 j
      refine ⟨{
        steps := steps
        fine := C
        refines := OrderedPartitionComplex.Refines.refl C
        topLayer_eq := rfl
        steps_lt := ?_
        regular := ?_
        complexity := ?_ }⟩
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
  | succ r ih =>
      let lowerComplex : OrderedPartitionComplex G k r :=
        C.dropTop
      let upper : OrderedFacePartitionSystem G k (r + 1) :=
        C.topLayer
      have hεtop : 0 ≤ ε (Fin.last r) :=
        hε (Fin.last r)
      have hbudgetTop :
          (Fintype.card (OrderedFace k (r + 1)) : ℝ) <
            (m (Fin.last r) : ℝ) *
              (ε (Fin.last r)) ^ 2 := by
        have hb := hbudget (Fin.last r)
        change
          (Fintype.card (OrderedFace k (r + 1)) : ℝ) <
            (m (Fin.last r) : ℝ) *
              (ε (Fin.last r)) ^ 2 at hb
        exact hb
      obtain ⟨n, lower, hn, hlowerRefines,
          hlowerRegular, hlowerComplexity⟩ :=
        exists_preliminaryOrderedRegular_refinement_with_complexity_before
          lowerComplex.topLayer upper hεtop hbudgetTop
      let prepared : OrderedPartitionComplex G k r :=
        lowerComplex.withTopLayer lower
      have hpreparedRefines :
          prepared.Refines lowerComplex := by
        exact OrderedPartitionComplex.withTopLayer_refines
          lowerComplex lower hlowerRefines
      let εlower : OrderedRegularityTolerance r :=
        fun j => ε j.castSucc
      let mlower : OrderedRegularityBudget r :=
        fun j => m j.castSucc
      have hεlower : ∀ j, 0 ≤ εlower j := by
        intro j
        exact hε j.castSucc
      have hbudgetLower :
          IsOrderedRegularityBudget k r εlower mlower := by
        intro j
        exact hbudget j.castSucc
      obtain ⟨lowerCertificate⟩ :=
        ih prepared εlower mlower hεlower hbudgetLower
      let fine : OrderedPartitionComplex G k (r + 1) :=
        lowerCertificate.fine.appendTop upper
      let steps : OrderedRegularityStepSchedule (r + 1) :=
        fun j =>
          Fin.lastCases n lowerCertificate.steps j
      have hlowerCertificateTop :
          lowerCertificate.fine.topLayer = lower := by
        calc
          lowerCertificate.fine.topLayer =
              prepared.topLayer :=
            lowerCertificate.topLayer_eq
          _ = lower :=
            OrderedPartitionComplex.topLayer_withTopLayer
              lowerComplex lower
      refine ⟨{
        steps := steps
        fine := fine
        refines := ?_
        topLayer_eq := ?_
        steps_lt := ?_
        regular := ?_
        complexity := ?_ }⟩
      · have hprefixFinal :
            lowerCertificate.fine.Refines lowerComplex :=
          OrderedPartitionComplex.Refines.trans
            lowerCertificate.refines hpreparedRefines
        have happended :
            fine.Refines
              (lowerComplex.appendTop upper) := by
          exact OrderedPartitionComplex.appendTop_refines
            hprefixFinal
            (OrderedFacePartitionRefines.refl upper)
        simpa [fine, lowerComplex, upper] using happended
      · simp [fine, upper]
      · intro j
        cases j using Fin.lastCases with
        | last =>
            simpa [steps] using hn
        | cast i =>
            simpa [steps] using
              lowerCertificate.steps_lt i
      · intro j
        cases j using Fin.lastCases with
        | last =>
            have htop :
                IsPreliminaryOrderedRegular
                  lowerCertificate.fine.topLayer
                  upper (ε (Fin.last r)) := by
              rw [hlowerCertificateTop]
              exact hlowerRegular
            simp only [fine,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              Fin.succ_last]
            change
              @IsPreliminaryOrderedRegular
                G _ _ k r
                (lowerCertificate.fine.partition
                  (Fin.last r))
                upper (ε (Fin.last r))
            exact htop
        | cast i =>
            have hi := lowerCertificate.regular i
            simp only [fine, εlower,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              Fin.succ_castSucc]
            change
              @IsPreliminaryOrderedRegular
                G _ _ k i.1
                (lowerCertificate.fine.partition i.castSucc)
                (lowerCertificate.fine.partition i.succ)
                (ε i.castSucc)
            exact hi
      · intro j
        cases j using Fin.lastCases with
        | last =>
            intro e
            have htop :
                FacePartition.complexity
                    (lowerCertificate.fine.topLayer e) ≤
                  (2 ^ (r + 1)) ^ n *
                    FacePartition.complexity
                      (lowerComplex.topLayer e) := by
              rw [hlowerCertificateTop]
              exact hlowerComplexity e
            simp only [fine, steps,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              Fin.lastCases_last]
            change OrderedFace k r at e
            change
              FacePartition.complexity
                  (lowerCertificate.fine.partition
                    (Fin.last r) e) ≤
                (2 ^ (r + 1)) ^ n *
                  FacePartition.complexity
                    (C.partition
                      (Fin.last r).castSucc e)
            exact htop
        | cast i =>
            intro e
            change OrderedFace k i.1 at e
            have hi := lowerCertificate.complexity i e
            simp only [prepared, lowerComplex,
              OrderedPartitionComplex.withTopLayer,
              OrderedPartitionComplex.dropTop,
              Fin.lastCases_castSucc] at hi
            simp only [fine, steps, εlower, mlower,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              Fin.lastCases_castSucc]
            change
              FacePartition.complexity
                  (lowerCertificate.fine.partition
                    i.castSucc e) ≤
                (2 ^ (i.1 + 1)) ^
                    lowerCertificate.steps i *
                  FacePartition.complexity
                    (C.partition
                      i.castSucc.castSucc e)
            exact hi

theorem exists_fullyPreliminaryOrderedRegular_refinement
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (m : OrderedRegularityBudget r)
    (hε : ∀ j, 0 ≤ ε j)
    (hbudget : IsOrderedRegularityBudget k r ε m) :
    ∃ (steps : OrderedRegularityStepSchedule r)
        (fine : OrderedPartitionComplex G k r),
      fine.Refines C ∧
      fine.topLayer = C.topLayer ∧
      (∀ j, steps j < m j) ∧
      IsFullyPreliminaryOrderedRegular fine ε ∧
      HasOrderedRegularityComplexityBound
        fine C steps := by
  obtain ⟨certificate⟩ :=
    exists_fullOrderedRegularityCertificate
      C ε m hε hbudget
  exact ⟨certificate.steps, certificate.fine,
    certificate.refines, certificate.topLayer_eq,
    certificate.steps_lt, certificate.regular,
    certificate.complexity⟩

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

noncomputable def OrderedPattern.edgeFinset
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    (e : OrderedFace k r) : Finset (Fin r → G) := by
  classical
  exact Finset.univ.filter (H.edge e)

@[simp]
theorem OrderedPattern.mem_edgeFinset
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    (e : OrderedFace k r) (y : Fin r → G) :
    y ∈ H.edgeFinset e ↔ H.edge e y := by
  simp [OrderedPattern.edgeFinset]

noncomputable def orderedPatternTopPartition
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r) :
    OrderedFacePartitionSystem G k r := by
  classical
  exact fun e =>
    FacePartition.generatedBy ({H.edgeFinset e} :
      Finset (Finset (Fin r → G)))

theorem complexity_orderedPatternTopPartition_le_two
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    (e : OrderedFace k r) :
    FacePartition.complexity
        (orderedPatternTopPartition H e) ≤ 2 := by
  simpa [orderedPatternTopPartition] using
    FacePartition.complexity_generatedBy_le
      ({H.edgeFinset e} :
        Finset (Finset (Fin r → G)))

theorem mem_of_mem_part_of_le_generatedBy_singleton
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : FacePartition Ω} {S : Finset Ω}
    (hP : P ≤ FacePartition.generatedBy
      ({S} : Finset (Finset Ω)))
    {x y : Ω} (hx : x ∈ S) (hy : y ∈ P.part x) :
    y ∈ S := by
  have hyGenerated :
      y ∈
        (FacePartition.generatedBy
          ({S} : Finset (Finset Ω))).part x :=
    FacePartition.part_subset_of_le hP x hy
  have hsignature :=
    (FacePartition.mem_part_generatedBy_iff
      ({S} : Finset (Finset Ω)) x y).1 hyGenerated
  exact (hsignature S (by simp)).1 hx

theorem orderedPattern_edge_of_mem_refinedTopAtom
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    {P : OrderedFacePartitionSystem G k r}
    (hP : OrderedFacePartitionRefines P
      (orderedPatternTopPartition H))
    (e : OrderedFace k r) {x y : Fin r → G}
    (hx : H.edge e x) (hy : y ∈ (P e).part x) :
    H.edge e y := by
  rw [← H.mem_edgeFinset e y]
  exact
    mem_of_mem_part_of_le_generatedBy_singleton
      (hP e)
      ((H.mem_edgeFinset e x).2 hx) hy

def indiscreteOrderedPartitionComplex
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ) : OrderedPartitionComplex G k r where
  partition _ _ := FacePartition.indiscrete

noncomputable def orderedPatternInitialComplex
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r) :
    OrderedPartitionComplex G k r :=
  (indiscreteOrderedPartitionComplex G k r).withTopLayer
    (orderedPatternTopPartition H)

@[simp]
theorem orderedPatternInitialComplex_topLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r) :
    (orderedPatternInitialComplex H).topLayer =
      orderedPatternTopPartition H := by
  exact OrderedPartitionComplex.topLayer_withTopLayer _ _

theorem orderedPatternTopPartition_refines_of_complex_refines_initial
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    {C : OrderedPartitionComplex G k r}
    (hC : C.Refines (orderedPatternInitialComplex H)) :
    OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H) := by
  intro e
  change
    C.partition (Fin.last r) e ≤
      orderedPatternTopPartition H e
  rw [← orderedPatternInitialComplex_topLayer H]
  exact hC (Fin.last r) e

theorem ClosedOrderedAtomConfiguration.edge_of_mem_topAtom
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    {C : OrderedPartitionComplex G k r}
    (hC : OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H))
    (A : ClosedOrderedAtomConfiguration G k r C)
    (hA : H.IsOccurrence A.witness)
    (e : OrderedFace k r) (y : Fin r → G)
    (hy : y ∈ (A.atom (Fin.last r) e).1) :
    H.edge e y := by
  apply
    orderedPattern_edge_of_mem_refinedTopAtom
      H hC e (hA e)
  have hw :
      orderedFaceTuple e A.witness ∈
        (A.atom (Fin.last r) e).1 :=
    A.mem_atom (Fin.last r) e
  have hpart :
      (C.topLayer e).part
          (orderedFaceTuple e A.witness) =
        (A.atom (Fin.last r) e).1 := by
    exact
      (C.topLayer e).part_eq_of_mem
        (A.atom (Fin.last r) e).2 hw
  rwa [hpart]

theorem ClosedOrderedAtomConfiguration.isOccurrence_of_mem_topAtoms
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (H : OrderedPattern G k r)
    {C : OrderedPartitionComplex G k r}
    (hC : OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H))
    (A : ClosedOrderedAtomConfiguration G k r C)
    (hA : H.IsOccurrence A.witness)
    (x : Fin k → G)
    (hx :
      ∀ e : OrderedFace k r,
        orderedFaceTuple e x ∈
          (A.atom (Fin.last r) e).1) :
    H.IsOccurrence x := by
  intro e
  exact A.edge_of_mem_topAtom H hC hA e
    (orderedFaceTuple e x) (hx e)

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.CoarseAtomBridge
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def coarseAtomOfFineAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineUpper coarseUpper : FacePartition Ω)
    (b : fineUpper.parts) :
    coarseUpper.parts :=
  partitionAtomAt coarseUpper
    (fineUpper.representative b)

noncomputable def fineAtomsInCoarseAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineUpper coarseUpper : FacePartition Ω)
    (a : coarseUpper.parts) :
    Finset fineUpper.parts := by
  classical
  exact
    (Finset.univ : Finset fineUpper.parts).filter fun b =>
      coarseAtomOfFineAtom fineUpper coarseUpper b = a

@[simp]
theorem mem_fineAtomsInCoarseAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineUpper coarseUpper : FacePartition Ω)
    (a : coarseUpper.parts) (b : fineUpper.parts) :
    b ∈ fineAtomsInCoarseAtom fineUpper coarseUpper a ↔
      coarseAtomOfFineAtom fineUpper coarseUpper b = a := by
  classical
  simp [fineAtomsInCoarseAtom]

theorem fineAtom_subset_coarseAtomOfFineAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (b : fineUpper.parts) :
    b.1 ⊆
      (coarseAtomOfFineAtom fineUpper coarseUpper b).1 := by
  have hsubset :=
    FacePartition.part_subset_of_le hupper
      (fineUpper.representative b)
  rw [fineUpper.part_representative b] at hsubset
  exact hsubset

theorem coarseAtomOfFineAtom_partitionAtomAt
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (x : Ω) :
    coarseAtomOfFineAtom fineUpper coarseUpper
        (partitionAtomAt fineUpper x) =
      partitionAtomAt coarseUpper x := by
  apply Subtype.ext
  have hrepresentative :
      fineUpper.representative
          (partitionAtomAt fineUpper x) ∈
        coarseUpper.part x := by
    apply FacePartition.part_subset_of_le hupper x
    exact fineUpper.representative_mem
      (partitionAtomAt fineUpper x)
  exact coarseUpper.part_eq_of_mem
    (coarseUpper.part_mem.2 (Finset.mem_univ x))
    hrepresentative

theorem partitionAtomUnion_fineAtomsInCoarseAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) :
    partitionAtomUnion fineUpper
        (fineAtomsInCoarseAtom fineUpper coarseUpper a) =
      a.1 := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, hxb⟩ :=
      (mem_partitionAtomUnion fineUpper
        (fineAtomsInCoarseAtom fineUpper coarseUpper a) x).1 hx
    have hba :
        coarseAtomOfFineAtom fineUpper coarseUpper b = a :=
      (mem_fineAtomsInCoarseAtom
        fineUpper coarseUpper a b).1 hb
    rw [← hba]
    exact fineAtom_subset_coarseAtomOfFineAtom
      hupper b hxb
  · intro hx
    apply
      (mem_partitionAtomUnion fineUpper
        (fineAtomsInCoarseAtom fineUpper coarseUpper a) x).2
    refine ⟨partitionAtomAt fineUpper x, ?_, ?_⟩
    · apply
        (mem_fineAtomsInCoarseAtom
          fineUpper coarseUpper a
          (partitionAtomAt fineUpper x)).2
      rw [coarseAtomOfFineAtom_partitionAtomAt
        hupper x]
      exact
        (partitionAtomAt_eq_iff_mem
          coarseUpper x a).2 hx
    · exact fineUpper.mem_part (Finset.mem_univ x)

theorem partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) (x : Ω) :
    partitionAtomIndicator coarseUpper a x =
      ∑ b ∈ fineAtomsInCoarseAtom
          fineUpper coarseUpper a,
        partitionAtomIndicator fineUpper b x := by
  rw [← finsetIndicator_partitionAtomUnion
    fineUpper
    (fineAtomsInCoarseAtom fineUpper coarseUpper a) x]
  unfold partitionAtomIndicator
  rw [partitionAtomUnion_fineAtomsInCoarseAtom
    hupper a]

theorem partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom_fun
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) :
    partitionAtomIndicator coarseUpper a =
      fun x =>
        ∑ b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a,
          partitionAtomIndicator fineUpper b x := by
  funext x
  exact partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom
    hupper a x

theorem card_fineAtomsInCoarseAtom_le_complexity
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineUpper coarseUpper : FacePartition Ω)
    (a : coarseUpper.parts) :
    (fineAtomsInCoarseAtom fineUpper coarseUpper a).card ≤
      FacePartition.complexity fineUpper := by
  classical
  calc
    (fineAtomsInCoarseAtom
        fineUpper coarseUpper a).card ≤
        (Finset.univ : Finset fineUpper.parts).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = FacePartition.complexity fineUpper := by
      simp [FacePartition.complexity]

theorem conditionalMean_finset_sum
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : FacePartition Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) (x : Ω) :
    conditionalMean P
        (fun y => ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, conditionalMean P (f i) x := by
  unfold conditionalMean
  exact Finset.expect_sum_comm (P.part x) s
    (fun y i => f i y)

theorem FaceRegularityState.faceCutCorrelation_finset_sum
    {G ι : Type*} [Fintype G] [DecidableEq G]
    {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    (s : Finset ι)
    (f : ι → (Fin r → G) → ℝ)
    (u : CutTestFamily G r) :
    S.faceCutCorrelation
        (fun x => ∑ i ∈ s, f i x) u =
      ∑ i ∈ s, S.faceCutCorrelation (f i) u := by
  unfold FaceRegularityState.faceCutCorrelation
  calc
    mean (fun x =>
        S.residual (fun y => ∑ i ∈ s, f i y) x *
          cutTestProduct u x) =
        mean (fun x =>
          ∑ i ∈ s,
            S.residual (f i) x *
              cutTestProduct u x) := by
      apply congrArg mean
      funext x
      unfold FaceRegularityState.residual
        FaceRegularityState.structured
      rw [conditionalMean_finset_sum]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    _ =
        ∑ i ∈ s,
          mean (fun x =>
            S.residual (f i) x *
              cutTestProduct u x) :=
      mean_finset_sum s
        (fun i x =>
          S.residual (f i) x *
            cutTestProduct u x)
    _ = ∑ i ∈ s, S.faceCutCorrelation (f i) u := by
      rfl

theorem FaceRegularityState.booleanCutCorrelation_finset_sum
    {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω)
    (s : Finset ι) (f : ι → Ω → ℝ)
    (A : BooleanCutTest Ω) :
    S.booleanCutCorrelation
        (fun x => ∑ i ∈ s, f i x) A =
      ∑ i ∈ s, S.booleanCutCorrelation (f i) A := by
  unfold FaceRegularityState.booleanCutCorrelation
  calc
    mean (fun x =>
        S.residual (fun y => ∑ i ∈ s, f i y) x *
          A.eval x) =
        mean (fun x =>
          ∑ i ∈ s,
            S.residual (f i) x * A.eval x) := by
      apply congrArg mean
      funext x
      unfold FaceRegularityState.residual
        FaceRegularityState.structured
      rw [conditionalMean_finset_sum]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    _ =
        ∑ i ∈ s,
          mean (fun x =>
            S.residual (f i) x * A.eval x) :=
      mean_finset_sum s
        (fun i x => S.residual (f i) x * A.eval x)
    _ =
        ∑ i ∈ s,
          S.booleanCutCorrelation (f i) A := by
      rfl

theorem FaceRegularityState.abs_coarseAtom_faceCutCorrelation_le_card_mul
    {G : Type*} [Fintype G] [DecidableEq G]
    {r : ℕ}
    (S : FaceRegularityState (Fin r → G))
    {fineUpper coarseUpper :
      FacePartition (Fin r → G)}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts)
    {ε : ℝ}
    (hregular :
      ∀ b : fineUpper.parts,
        S.IsFaceCutRegular
          (partitionAtomIndicator fineUpper b) ε)
    (u : CutTestFamily G r)
    (hu : IsBoundedCutTest u) :
    |S.faceCutCorrelation
        (partitionAtomIndicator coarseUpper a) u| ≤
      ((fineAtomsInCoarseAtom
        fineUpper coarseUpper a).card : ℝ) * ε := by
  rw [partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom_fun
    hupper a,
    S.faceCutCorrelation_finset_sum]
  calc
    |∑ b ∈ fineAtomsInCoarseAtom fineUpper coarseUpper a,
        S.faceCutCorrelation
          (partitionAtomIndicator fineUpper b) u| ≤
        ∑ b ∈ fineAtomsInCoarseAtom fineUpper coarseUpper a,
          |S.faceCutCorrelation
            (partitionAtomIndicator fineUpper b) u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤
        ∑ _b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a, ε := by
      apply Finset.sum_le_sum
      intro b _
      exact hregular b u hu
    _ =
        ((fineAtomsInCoarseAtom
          fineUpper coarseUpper a).card : ℝ) * ε := by
      simp

theorem FaceRegularityState.abs_coarseAtom_booleanCutCorrelation_le_card_mul
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : FaceRegularityState Ω)
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts)
    (A : BooleanCutTest Ω)
    {ε : ℝ}
    (hregular :
      ∀ b : fineUpper.parts,
        |S.booleanCutCorrelation
          (partitionAtomIndicator fineUpper b) A| ≤ ε)
    :
    |S.booleanCutCorrelation
        (partitionAtomIndicator coarseUpper a) A| ≤
      ((fineAtomsInCoarseAtom
        fineUpper coarseUpper a).card : ℝ) * ε := by
  rw [partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom_fun
    hupper a,
    S.booleanCutCorrelation_finset_sum]
  calc
    |∑ b ∈ fineAtomsInCoarseAtom fineUpper coarseUpper a,
        S.booleanCutCorrelation
          (partitionAtomIndicator fineUpper b) A| ≤
        ∑ b ∈ fineAtomsInCoarseAtom fineUpper coarseUpper a,
          |S.booleanCutCorrelation
            (partitionAtomIndicator fineUpper b) A| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤
        ∑ _b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a, ε := by
      apply Finset.sum_le_sum
      intro b _
      exact hregular b
    _ =
        ((fineAtomsInCoarseAtom
          fineUpper coarseUpper a).card : ℝ) * ε := by
      simp

theorem abs_orderedCoarseUpperAtom_faceCutCorrelation_le_card_mul
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (fineUpper coarseUpper :
      OrderedFacePartitionSystem G k (j + 1))
    (hupper :
      OrderedFacePartitionRefines fineUpper coarseUpper)
    {ε : ℝ}
    (hregular :
      IsPreliminaryOrderedRegular lower fineUpper ε)
    (e : OrderedFace k (j + 1))
    (a : (coarseUpper e).parts)
    (u : CutTestFamily G (j + 1))
    (hu : IsBoundedCutTest u) :
    |(⟨orderedBoundaryPartition lower e⟩ :
        FaceRegularityState (Fin (j + 1) → G)).faceCutCorrelation
        (partitionAtomIndicator (coarseUpper e) a) u| ≤
      ((fineAtomsInCoarseAtom
        (fineUpper e) (coarseUpper e) a).card : ℝ) * ε := by
  apply
    FaceRegularityState.abs_coarseAtom_faceCutCorrelation_le_card_mul
      (⟨orderedBoundaryPartition lower e⟩ :
        FaceRegularityState (Fin (j + 1) → G))
      (hupper e) a
  · intro b
    exact (hregular.toBounded) e b
  · exact hu

theorem abs_orderedCoarseUpperAtom_faceCutCorrelation_le_complexity_mul
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (fineUpper coarseUpper :
      OrderedFacePartitionSystem G k (j + 1))
    (hupper :
      OrderedFacePartitionRefines fineUpper coarseUpper)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hregular :
      IsPreliminaryOrderedRegular lower fineUpper ε)
    (e : OrderedFace k (j + 1))
    (a : (coarseUpper e).parts)
    (u : CutTestFamily G (j + 1))
    (hu : IsBoundedCutTest u) :
    |(⟨orderedBoundaryPartition lower e⟩ :
        FaceRegularityState (Fin (j + 1) → G)).faceCutCorrelation
        (partitionAtomIndicator (coarseUpper e) a) u| ≤
      (FacePartition.complexity (fineUpper e) : ℝ) * ε := by
  exact le_trans
    (abs_orderedCoarseUpperAtom_faceCutCorrelation_le_card_mul
      lower fineUpper coarseUpper hupper hregular e a u hu)
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr
        (card_fineAtomsInCoarseAtom_le_complexity
          (fineUpper e) (coarseUpper e) a))
      hε)

theorem IsPreliminaryOrderedRegular.coarseUpper
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (fineUpper coarseUpper :
      OrderedFacePartitionSystem G k (j + 1))
    (hupper :
      OrderedFacePartitionRefines fineUpper coarseUpper)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hregular :
      IsPreliminaryOrderedRegular lower fineUpper ε)
    (M : ℕ)
    (hcomplexity :
      ∀ e, FacePartition.complexity (fineUpper e) ≤ M) :
    IsPreliminaryOrderedRegular
      lower coarseUpper ((M : ℝ) * ε) := by
  intro e a b
  have hcard :=
    FaceRegularityState.abs_coarseAtom_booleanCutCorrelation_le_card_mul
      (⟨orderedBoundaryPartition lower e⟩ :
        FaceRegularityState (Fin (j + 1) → G))
      (hupper e) a
      (boundaryBooleanCutSupport b)
      (fun c => hregular e c b)
  exact le_trans hcard
    (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr
        ((card_fineAtomsInCoarseAtom_le_complexity
          (fineUpper e) (coarseUpper e) a).trans
          (hcomplexity e)))
      hε)

theorem atomBoundaryDefect_coarseAtom_eq_sum_fineAtoms
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineBoundary coarseBoundary :
      FacePartition Ω)
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) (x : Ω) :
    atomBoundaryDefect
        fineBoundary coarseBoundary coarseUpper a x =
      ∑ b ∈ fineAtomsInCoarseAtom
          fineUpper coarseUpper a,
        atomBoundaryDefect
          fineBoundary coarseBoundary fineUpper b x := by
  unfold atomBoundaryDefect
  rw [partitionAtomIndicator_eq_sum_fineAtomsInCoarseAtom_fun
    hupper a]
  rw [conditionalMean_finset_sum,
    conditionalMean_finset_sum,
    ← Finset.sum_sub_distrib]

theorem atomBoundaryDefect_coarseAtom_sq_le_card_mul_sum
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineBoundary coarseBoundary :
      FacePartition Ω)
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) (x : Ω) :
    atomBoundaryDefect
          fineBoundary coarseBoundary coarseUpper a x ^ 2 ≤
      ((fineAtomsInCoarseAtom
          fineUpper coarseUpper a).card : ℝ) *
        ∑ b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a,
          atomBoundaryDefect
            fineBoundary coarseBoundary fineUpper b x ^ 2 := by
  rw [atomBoundaryDefect_coarseAtom_eq_sum_fineAtoms
    fineBoundary coarseBoundary hupper a x]
  simpa using
    (sq_sum_le_card_mul_sum_sq
      (s := fineAtomsInCoarseAtom
        fineUpper coarseUpper a)
      (f := fun b =>
        atomBoundaryDefect
          fineBoundary coarseBoundary fineUpper b x))

theorem mean_atomBoundaryDefect_coarseAtom_sq_le_card_mul_sum
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineBoundary coarseBoundary :
      FacePartition Ω)
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper)
    (a : coarseUpper.parts) :
    mean (fun x =>
        atomBoundaryDefect
          fineBoundary coarseBoundary coarseUpper a x ^ 2) ≤
      ((fineAtomsInCoarseAtom
          fineUpper coarseUpper a).card : ℝ) *
        ∑ b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a,
          mean (fun x =>
            atomBoundaryDefect
              fineBoundary coarseBoundary fineUpper b x ^ 2) := by
  calc
    mean (fun x =>
        atomBoundaryDefect
          fineBoundary coarseBoundary coarseUpper a x ^ 2) ≤
        mean (fun x =>
          ((fineAtomsInCoarseAtom
              fineUpper coarseUpper a).card : ℝ) *
            ∑ b ∈ fineAtomsInCoarseAtom
                fineUpper coarseUpper a,
              atomBoundaryDefect
                fineBoundary coarseBoundary fineUpper b x ^ 2) :=
      mean_mono fun x =>
        atomBoundaryDefect_coarseAtom_sq_le_card_mul_sum
          fineBoundary coarseBoundary hupper a x
    _ =
        ((fineAtomsInCoarseAtom
            fineUpper coarseUpper a).card : ℝ) *
          mean (fun x =>
            ∑ b ∈ fineAtomsInCoarseAtom
                fineUpper coarseUpper a,
              atomBoundaryDefect
                fineBoundary coarseBoundary fineUpper b x ^ 2) :=
      mean_smul _ _
    _ =
        ((fineAtomsInCoarseAtom
            fineUpper coarseUpper a).card : ℝ) *
          ∑ b ∈ fineAtomsInCoarseAtom
              fineUpper coarseUpper a,
            mean (fun x =>
              atomBoundaryDefect
                fineBoundary coarseBoundary fineUpper b x ^ 2) := by
      rw [mean_finset_sum]

theorem sum_fineAtomsInCoarseAtom
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fineUpper coarseUpper : FacePartition Ω)
    (F : fineUpper.parts → ℝ) :
    ∑ a : coarseUpper.parts,
        ∑ b ∈ fineAtomsInCoarseAtom
            fineUpper coarseUpper a, F b =
      ∑ b : fineUpper.parts, F b := by
  classical
  simpa [fineAtomsInCoarseAtom] using
    (Finset.sum_fiberwise
      (Finset.univ : Finset fineUpper.parts)
      (coarseAtomOfFineAtom fineUpper coarseUpper) F)

theorem partitionAtomEnergy_sub_coarseUpper_le_complexity_mul_fineUpper
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {fineBoundary coarseBoundary :
      FacePartition Ω}
    (hboundary : fineBoundary ≤ coarseBoundary)
    {fineUpper coarseUpper : FacePartition Ω}
    (hupper : fineUpper ≤ coarseUpper) :
    partitionAtomEnergy fineBoundary coarseUpper -
        partitionAtomEnergy coarseBoundary coarseUpper ≤
      (FacePartition.complexity fineUpper : ℝ) *
        (partitionAtomEnergy fineBoundary fineUpper -
          partitionAtomEnergy coarseBoundary fineUpper) := by
  rw [partitionAtomEnergy_sub_eq_sum_mean_sq
    hboundary coarseUpper,
    partitionAtomEnergy_sub_eq_sum_mean_sq
      hboundary fineUpper]
  change
    (∑ a : coarseUpper.parts,
      mean (fun x =>
        atomBoundaryDefect
          fineBoundary coarseBoundary coarseUpper a x ^ 2)) ≤
      (FacePartition.complexity fineUpper : ℝ) *
        ∑ b : fineUpper.parts,
          mean (fun x =>
            atomBoundaryDefect
              fineBoundary coarseBoundary fineUpper b x ^ 2)
  calc
    (∑ a : coarseUpper.parts,
        mean (fun x =>
          atomBoundaryDefect
            fineBoundary coarseBoundary coarseUpper a x ^ 2)) ≤
        ∑ a : coarseUpper.parts,
          (FacePartition.complexity fineUpper : ℝ) *
            ∑ b ∈ fineAtomsInCoarseAtom
                fineUpper coarseUpper a,
              mean (fun x =>
                atomBoundaryDefect
                  fineBoundary coarseBoundary fineUpper b x ^ 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact le_trans
        (mean_atomBoundaryDefect_coarseAtom_sq_le_card_mul_sum
          fineBoundary coarseBoundary hupper a)
        (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr
            (card_fineAtomsInCoarseAtom_le_complexity
              fineUpper coarseUpper a))
          (Finset.sum_nonneg fun b _ =>
            mean_nonneg fun x => sq_nonneg _))
    _ =
        (FacePartition.complexity fineUpper : ℝ) *
          ∑ a : coarseUpper.parts,
            ∑ b ∈ fineAtomsInCoarseAtom
                fineUpper coarseUpper a,
              mean (fun x =>
                atomBoundaryDefect
                  fineBoundary coarseBoundary fineUpper b x ^ 2) := by
      rw [Finset.mul_sum]
    _ =
        (FacePartition.complexity fineUpper : ℝ) *
          ∑ b : fineUpper.parts,
            mean (fun x =>
              atomBoundaryDefect
                fineBoundary coarseBoundary fineUpper b x ^ 2) := by
      rw [sum_fineAtomsInCoarseAtom]

theorem orderedAtomEnergy_sub_coarseUpper_le_complexity_mul_fineUpper
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    {fineLower coarseLower :
      OrderedFacePartitionSystem G k j}
    (hlower :
      OrderedFacePartitionRefines fineLower coarseLower)
    (e : OrderedFace k (j + 1))
    {fineUpper coarseUpper :
      FacePartition (Fin (j + 1) → G)}
    (hupper : fineUpper ≤ coarseUpper) :
    orderedAtomEnergy fineLower e coarseUpper -
        orderedAtomEnergy coarseLower e coarseUpper ≤
      (FacePartition.complexity fineUpper : ℝ) *
        (orderedAtomEnergy fineLower e fineUpper -
          orderedAtomEnergy coarseLower e fineUpper) := by
  exact
    partitionAtomEnergy_sub_coarseUpper_le_complexity_mul_fineUpper
      (orderedBoundaryPartition_mono hlower e) hupper

namespace OrderedCoarseFineComplex

noncomputable def coarseUpperFaceAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) : ℝ :=
  orderedAtomEnergy
      (P.fine.partition j.castSucc) e
      (P.coarse.partition j.succ e) -
    orderedAtomEnergy
      (P.coarse.partition j.castSucc) e
      (P.coarse.partition j.succ e)

theorem coarseUpperFaceAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    0 ≤ P.coarseUpperFaceAtomEnergyGap j e := by
  apply sub_nonneg.mpr
  exact orderedAtomEnergy_mono
    (fun f => P.refines j.castSucc f)
    e (P.coarse.partition j.succ e)

theorem coarseUpperFaceAtomEnergyGap_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    P.coarseUpperFaceAtomEnergyGap j e ≤
      (FacePartition.complexity
          (P.fine.partition j.succ e) : ℝ) *
        P.faceAtomEnergyGap j e := by
  exact
    orderedAtomEnergy_sub_coarseUpper_le_complexity_mul_fineUpper
      (fun f => P.refines j.castSucc f) e
      (P.refines j.succ e)

noncomputable def coarseUpperLayerAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) : ℝ :=
  orderedLayerAtomEnergy
      (P.fine.partition j.castSucc)
      (P.coarse.partition j.succ) -
    orderedLayerAtomEnergy
      (P.coarse.partition j.castSucc)
      (P.coarse.partition j.succ)

theorem coarseUpperLayerAtomEnergyGap_eq_sum_face
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    P.coarseUpperLayerAtomEnergyGap j =
      ∑ e : OrderedFace k (j.1 + 1),
        P.coarseUpperFaceAtomEnergyGap j e := by
  unfold coarseUpperLayerAtomEnergyGap
    coarseUpperFaceAtomEnergyGap
    orderedLayerAtomEnergy
  rw [Finset.sum_sub_distrib]
  rfl

theorem coarseUpperLayerAtomEnergyGap_le_sum_complexity_mul
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) :
    P.coarseUpperLayerAtomEnergyGap j ≤
      ∑ e : OrderedFace k (j.1 + 1),
        (FacePartition.complexity
            (P.fine.partition j.succ e) : ℝ) *
          P.faceAtomEnergyGap j e := by
  rw [P.coarseUpperLayerAtomEnergyGap_eq_sum_face j]
  exact Finset.sum_le_sum fun e _ =>
    P.coarseUpperFaceAtomEnergyGap_le j e

theorem coarseUpperLayerAtomEnergyGap_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r) (M : ℕ)
    (hcomplexity :
      ∀ e : OrderedFace k (j.1 + 1),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M) :
    P.coarseUpperLayerAtomEnergyGap j ≤
      (M : ℝ) * P.layerAtomEnergyGap j := by
  rw [P.layerAtomEnergyGap_eq_sum_face j]
  calc
    P.coarseUpperLayerAtomEnergyGap j ≤
        ∑ e : OrderedFace k (j.1 + 1),
          (FacePartition.complexity
              (P.fine.partition j.succ e) : ℝ) *
            P.faceAtomEnergyGap j e :=
      P.coarseUpperLayerAtomEnergyGap_le_sum_complexity_mul j
    _ ≤
        ∑ e : OrderedFace k (j.1 + 1),
          (M : ℝ) * P.faceAtomEnergyGap j e := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (hcomplexity e))
        (P.faceAtomEnergyGap_nonneg j e)
    _ =
        (M : ℝ) *
          ∑ e : OrderedFace k (j.1 + 1),
            P.faceAtomEnergyGap j e := by
      rw [Finset.mul_sum]

theorem preliminaryRegular_coarseUpper
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (j : Fin r) (M : ℕ)
    (hε : 0 ≤ ε j)
    (hcomplexity :
      ∀ e : OrderedFace k (j.1 + 1),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M) :
    IsPreliminaryOrderedRegular
      (P.fine.partition j.castSucc)
      (P.coarse.partition j.succ)
      ((M : ℝ) * ε j) := by
  exact (hregular j).coarseUpper
    (P.fine.partition j.castSucc)
    (P.fine.partition j.succ)
    (P.coarse.partition j.succ)
    (fun e => P.refines j.succ e)
    hε M hcomplexity

end OrderedCoarseFineComplex

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.CoarseOrderedRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable local instance orderedEnergyFaceLinearOrder
    (k r : ℕ) : LinearOrder (OrderedFace k r) :=
  (Fintype.equivFin (OrderedFace k r)).linearOrder

namespace FaceRegularityState

theorem energy_sub_eq_mean_sq_of_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T S : FaceRegularityState Ω)
    (hTS : T.partition ≤ S.partition)
    (f : Ω → ℝ) :
    T.energy f - S.energy f =
      mean (fun x =>
        (T.structured f x - S.structured f x) ^ 2) := by
  simpa [energy, structured] using
    partitionEnergy_sub_eq_mean_sq
      T.partition S.partition hTS f

theorem energy_mono_of_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T S : FaceRegularityState Ω)
    (hTS : T.partition ≤ S.partition)
    (f : Ω → ℝ) :
    S.energy f ≤ T.energy f := by
  simpa [energy] using
    partitionEnergy_mono
      T.partition S.partition hTS f

end FaceRegularityState

def OrderedRefines
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (T S : OrderedRegularitySystem G k r) : Prop :=
  ∀ e, (T e).partition ≤ (S e).partition

theorem OrderedRefines.refl
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (S : OrderedRegularitySystem G k r) :
    OrderedRefines S S :=
  fun _ => le_rfl

theorem OrderedRefines.trans
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {U T S : OrderedRegularitySystem G k r}
    (hUT : OrderedRefines U T)
    (hTS : OrderedRefines T S) :
    OrderedRefines U S :=
  fun e => (hUT e).trans (hTS e)

noncomputable def orderedTotalEnergy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r) : ℝ :=
  ∑ e : OrderedFace k r,
    (S e).energy (H.edgeWeight e)

theorem orderedTotalEnergy_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    (S : OrderedRegularitySystem G k r) :
    0 ≤ orderedTotalEnergy H S := by
  unfold orderedTotalEnergy
  apply Finset.sum_nonneg
  intro e _he
  exact partitionEnergy_nonneg
    (S e).partition (H.edgeWeight e)

theorem orderedTotalEnergy_le_card
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {H : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (S : OrderedRegularitySystem G k r) :
    orderedTotalEnergy H S ≤
      Fintype.card (OrderedFace k r) := by
  unfold orderedTotalEnergy
  calc
    (∑ e : OrderedFace k r,
        (S e).energy (H.edgeWeight e)) ≤
        ∑ _e : OrderedFace k r, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _he
      exact partitionEnergy_le_one
        (S e).partition
        (fun y => (hH e y).1)
        (fun y => (hH e y).2)
    _ = Fintype.card (OrderedFace k r) := by
      simp

theorem orderedTotalEnergy_mono
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    {T S : OrderedRegularitySystem G k r}
    (hTS : OrderedRefines T S) :
    orderedTotalEnergy H S ≤ orderedTotalEnergy H T := by
  unfold orderedTotalEnergy
  apply Finset.sum_le_sum
  intro e _he
  exact (T e).energy_mono_of_le
    (S e) (hTS e) (H.edgeWeight e)

theorem orderedTotalEnergy_sub_eq_sum_mean_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    {T S : OrderedRegularitySystem G k r}
    (hTS : OrderedRefines T S) :
    orderedTotalEnergy H T - orderedTotalEnergy H S =
      ∑ e : OrderedFace k r,
        mean (fun y =>
          ((T e).structured (H.edgeWeight e) y -
            (S e).structured (H.edgeWeight e) y) ^ 2) := by
  unfold orderedTotalEnergy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _he
  exact
    (T e).energy_sub_eq_mean_sq_of_le
      (S e) (hTS e) (H.edgeWeight e)

theorem orderedTotalEnergy_sub_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (H : WeightedOrderedPattern G k r)
    {T S : OrderedRegularitySystem G k r}
    (hTS : OrderedRefines T S) :
    0 ≤ orderedTotalEnergy H T -
      orderedTotalEnergy H S :=
  sub_nonneg.mpr (orderedTotalEnergy_mono H hTS)

theorem mean_comp_orderedFaceTuple
    {G : Type*} [Fintype G] [Nonempty G]
    {k r : ℕ}
    (e : OrderedFace k r)
    (f : (Fin r → G) → ℝ) :
    mean (fun x : Fin k → G =>
      f (orderedFaceTuple e x)) = mean f := by
  rw [mean_splitOrderedFace e]
  unfold mean₂
  simp

theorem mixedOrderedPatternTerm_sq_le_edgeDiff_sq
    {G : Type*}
    {k r : ℕ}
    {H K : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (hK : K.EdgeWeightsInUnitInterval)
    (e : OrderedFace k r) (x : Fin k → G) :
    mixedOrderedPatternTerm H K e x ^ 2 ≤
      (H.edgeWeight e (orderedFaceTuple e x) -
        K.edgeWeight e (orderedFaceTuple e x)) ^ 2 := by
  let A : ℝ :=
    ∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
        with f < e,
      H.edgeWeight f (orderedFaceTuple f x)
  let B : ℝ :=
    ∏ f ∈ (Finset.univ : Finset (OrderedFace k r))
        with e < f,
      K.edgeWeight f (orderedFaceTuple f x)
  have hA0 : 0 ≤ A := by
    unfold A
    apply Finset.prod_nonneg
    intro f hf
    exact (hH f (orderedFaceTuple f x)).1
  have hA1 : A ≤ 1 := by
    unfold A
    apply Finset.prod_le_one₀
    · intro f hf
      exact (hH f (orderedFaceTuple f x)).1
    · intro f hf
      exact (hH f (orderedFaceTuple f x)).2
  have hB0 : 0 ≤ B := by
    unfold B
    apply Finset.prod_nonneg
    intro f hf
    exact (hK f (orderedFaceTuple f x)).1
  have hB1 : B ≤ 1 := by
    unfold B
    apply Finset.prod_le_one₀
    · intro f hf
      exact (hK f (orderedFaceTuple f x)).1
    · intro f hf
      exact (hK f (orderedFaceTuple f x)).2
  have hAB0 : 0 ≤ A * B :=
    mul_nonneg hA0 hB0
  have hAB1 : A * B ≤ 1 := by
    calc
      A * B ≤ 1 * B :=
        mul_le_mul_of_nonneg_right hA1 hB0
      _ ≤ 1 * 1 :=
        mul_le_mul_of_nonneg_left hB1 zero_le_one
      _ = 1 := one_mul 1
  have hABsq : (A * B) ^ 2 ≤ 1 := by
    simpa using
      (sq_le_sq₀ hAB0 zero_le_one).2 hAB1
  unfold mixedOrderedPatternTerm
  change
    ((H.edgeWeight e (orderedFaceTuple e x) -
        K.edgeWeight e (orderedFaceTuple e x)) *
      A * B) ^ 2 ≤
      (H.edgeWeight e (orderedFaceTuple e x) -
        K.edgeWeight e (orderedFaceTuple e x)) ^ 2
  calc
    ((H.edgeWeight e (orderedFaceTuple e x) -
          K.edgeWeight e (orderedFaceTuple e x)) *
        A * B) ^ 2 =
        (H.edgeWeight e (orderedFaceTuple e x) -
          K.edgeWeight e (orderedFaceTuple e x)) ^ 2 *
            (A * B) ^ 2 := by ring
    _ ≤
        (H.edgeWeight e (orderedFaceTuple e x) -
          K.edgeWeight e (orderedFaceTuple e x)) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hABsq (sq_nonneg _)
    _ = _ := mul_one _

theorem mixedOrderedPatternCorrelation_sq_le_mean_edgeDiff_sq
    {G : Type*} [Fintype G] [Nonempty G]
    {k r : ℕ}
    {H K : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    (hK : K.EdgeWeightsInUnitInterval)
    (e : OrderedFace k r) :
    |mixedOrderedPatternCorrelation H K e| ^ 2 ≤
      mean (fun y =>
        (H.edgeWeight e y - K.edgeWeight e y) ^ 2) := by
  calc
    |mixedOrderedPatternCorrelation H K e| ^ 2 =
        mixedOrderedPatternCorrelation H K e ^ 2 := by
      rw [sq_abs]
    _ ≤
        mean (fun x =>
          mixedOrderedPatternTerm H K e x ^ 2) := by
      exact mean_square_le_mean_square _
    _ ≤
        mean (fun x =>
          (H.edgeWeight e (orderedFaceTuple e x) -
            K.edgeWeight e (orderedFaceTuple e x)) ^ 2) := by
      exact mean_mono fun x =>
        mixedOrderedPatternTerm_sq_le_edgeDiff_sq
          hH hK e x
    _ =
        mean (fun y =>
          (H.edgeWeight e y - K.edgeWeight e y) ^ 2) :=
      mean_comp_orderedFaceTuple
        (G := G) (k := k) (r := r) e
        (fun y =>
          (H.edgeWeight e y - K.edgeWeight e y) ^ 2)

theorem regularizedOrderedPattern_count_sub_sq_le_totalEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {H : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    {fine coarse : OrderedRegularitySystem G k r}
    (hrefines : OrderedRefines fine coarse) :
    |(regularizedOrderedPattern H fine).patternCount -
        (regularizedOrderedPattern H coarse).patternCount| ^ 2 ≤
      (Fintype.card (OrderedFace k r) : ℝ) *
        (orderedTotalEnergy H fine -
          orderedTotalEnergy H coarse) := by
  let F := regularizedOrderedPattern H fine
  let C := regularizedOrderedPattern H coarse
  have hF : F.EdgeWeightsInUnitInterval :=
    regularizedOrderedPattern_unitInterval hH fine
  have hC : C.EdgeWeightsInUnitInterval :=
    regularizedOrderedPattern_unitInterval hH coarse
  have habs :
      |F.patternCount - C.patternCount| ≤
        ∑ e : OrderedFace k r,
          |mixedOrderedPatternCorrelation F C e| :=
    abs_patternCount_sub_le_sum_mixedOrderedPatternCorrelation F C
  have hsum0 :
      0 ≤ ∑ e : OrderedFace k r,
        |mixedOrderedPatternCorrelation F C e| :=
    Finset.sum_nonneg fun e _ => abs_nonneg _
  have hsquare :
      |F.patternCount - C.patternCount| ^ 2 ≤
        (∑ e : OrderedFace k r,
          |mixedOrderedPatternCorrelation F C e|) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) hsum0).2 habs
  calc
    |F.patternCount - C.patternCount| ^ 2 ≤
        (∑ e : OrderedFace k r,
          |mixedOrderedPatternCorrelation F C e|) ^ 2 :=
      hsquare
    _ ≤
        (Fintype.card (OrderedFace k r) : ℝ) *
          ∑ e : OrderedFace k r,
            |mixedOrderedPatternCorrelation F C e| ^ 2 := by
      simpa using
        sq_sum_le_card_mul_sum_sq
          (s := (Finset.univ :
            Finset (OrderedFace k r)))
          (f := fun e =>
            |mixedOrderedPatternCorrelation F C e|)
    _ ≤
        (Fintype.card (OrderedFace k r) : ℝ) *
          ∑ e : OrderedFace k r,
            mean (fun y =>
              ((fine e).structured (H.edgeWeight e) y -
                (coarse e).structured
                  (H.edgeWeight e) y) ^ 2) := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro e _he
        exact
          mixedOrderedPatternCorrelation_sq_le_mean_edgeDiff_sq
            hF hC e
      · positivity
    _ =
        (Fintype.card (OrderedFace k r) : ℝ) *
          (orderedTotalEnergy H fine -
            orderedTotalEnergy H coarse) := by
      rw [orderedTotalEnergy_sub_eq_sum_mean_sq H hrefines]

theorem regularizedOrderedPattern_count_abs_sub_lt_of_energyGap
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {H : WeightedOrderedPattern G k r}
    (hH : H.EdgeWeightsInUnitInterval)
    {fine coarse : OrderedRegularitySystem G k r}
    (hrefines : OrderedRefines fine coarse)
    {γ : ℝ} (hγ : 0 < γ)
    (hgap :
      (Fintype.card (OrderedFace k r) : ℝ) *
          (orderedTotalEnergy H fine -
            orderedTotalEnergy H coarse) <
        γ ^ 2) :
    |(regularizedOrderedPattern H fine).patternCount -
        (regularizedOrderedPattern H coarse).patternCount| <
      γ := by
  have hsquare :
      |(regularizedOrderedPattern H fine).patternCount -
          (regularizedOrderedPattern H coarse).patternCount| ^ 2 <
        γ ^ 2 :=
    (regularizedOrderedPattern_count_sub_sq_le_totalEnergyGap
      hH hrefines).trans_lt hgap
  exact
    (sq_lt_sq₀ (abs_nonneg _) hγ.le).mp hsquare

theorem exists_adjacent_sub_le_div
    (E : ℕ → ℝ) {m : ℕ} (hm : 0 < m)
    {B : ℝ}
    (hE0 : 0 ≤ E 0)
    (hEm : E m ≤ B) :
    ∃ i : ℕ, i < m ∧
      E (i + 1) - E i ≤ B / m := by
  have htel :
      ∑ i ∈ Finset.range m,
          (E (i + 1) - E i) =
        E m - E 0 := by
    exact Finset.sum_range_sub E m
  have hsum :
      ∑ i ∈ Finset.range m,
          (E (i + 1) - E i) ≤
        ∑ _i ∈ Finset.range m, B / (m : ℝ) := by
    rw [htel]
    calc
      E m - E 0 ≤ B := by linarith
      _ = ∑ _i ∈ Finset.range m,
          B / (m : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
  obtain ⟨i, hi, hsmall⟩ :=
    Finset.exists_le_of_sum_le
      ⟨0, Finset.mem_range.mpr hm⟩ hsum
  exact ⟨i, Finset.mem_range.mp hi, hsmall⟩

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem finsetIndicator_biUnion_le_sum
    {ι Ω : Type*} [DecidableEq Ω]
    (s : Finset ι) (F : ι → Finset Ω) (x : Ω) :
    finsetIndicator (s.biUnion F) x ≤
      ∑ i ∈ s, finsetIndicator (F i) x := by
  by_cases hx : x ∈ s.biUnion F
  · obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    rw [finsetIndicator_of_mem hx]
    calc
      1 = finsetIndicator (F i) x :=
        (finsetIndicator_of_mem hxi).symm
      _ ≤ ∑ j ∈ s, finsetIndicator (F j) x := by
        apply Finset.single_le_sum
          (s := s)
          (f := fun j => finsetIndicator (F j) x)
        · intro j hj
          by_cases hxj : x ∈ F j <;> simp [hxj]
        · exact hi
  · rw [finsetIndicator_of_not_mem hx]
    exact Finset.sum_nonneg fun i _ => by
      by_cases hxi : x ∈ F i <;> simp [hxi]

theorem mean_finsetIndicator_biUnion_le_sum
    {ι Ω : Type*} [DecidableEq Ω]
    [Fintype Ω]
    (s : Finset ι) (F : ι → Finset Ω) :
    mean (finsetIndicator (s.biUnion F)) ≤
      ∑ i ∈ s, mean (finsetIndicator (F i)) := by
  calc
    mean (finsetIndicator (s.biUnion F)) ≤
        mean (fun x => ∑ i ∈ s,
          finsetIndicator (F i) x) :=
      mean_mono (finsetIndicator_biUnion_le_sum s F)
    _ = ∑ i ∈ s, mean (finsetIndicator (F i)) :=
      mean_finset_sum s (fun i => finsetIndicator (F i))

noncomputable def ownAtomBadBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (α β : ℝ) : Finset Ω := by
  classical
  exact
    (Finset.univ : Finset upper.parts).biUnion fun a =>
      a.1 ∩ atomBadBaseSupport fine coarse upper a α β

@[simp]
theorem mem_ownAtomBadBaseSupport
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (fine coarse upper : FacePartition Ω)
    (α β : ℝ) (x : Ω) :
    x ∈ ownAtomBadBaseSupport fine coarse upper α β ↔
      x ∈ atomBadBaseSupport fine coarse upper
        (partitionAtomAt upper x) α β := by
  classical
  constructor
  · intro hx
    rw [ownAtomBadBaseSupport] at hx
    obtain ⟨a, _ha, hxpart⟩ :=
      Finset.mem_biUnion.mp hx
    have hxa : x ∈ a.1 :=
      (Finset.mem_inter.mp hxpart).1
    have hbad :
        x ∈ atomBadBaseSupport
          fine coarse upper a α β :=
      (Finset.mem_inter.mp hxpart).2
    have hcanonical :
        partitionAtomAt upper x = a :=
      (partitionAtomAt_eq_iff_mem upper x a).2 hxa
    simpa [hcanonical] using hbad
  · intro hbad
    rw [ownAtomBadBaseSupport]
    apply Finset.mem_biUnion.mpr
    refine
      ⟨partitionAtomAt upper x, Finset.mem_univ _, ?_⟩
    apply Finset.mem_inter.mpr
    exact
      ⟨upper.mem_part (Finset.mem_univ x), hbad⟩

theorem mean_indicator_atom_inter_badBaseSupport_le_local
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (fine coarse upper : FacePartition Ω)
    (a : upper.parts)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (a.1 ∩ atomBadBaseSupport
          fine coarse upper a α β)) ≤
      α + mean
        (atomBoundaryDefectSq fine coarse upper a) / β := by
  calc
    mean (finsetIndicator
        (a.1 ∩ atomBadBaseSupport
          fine coarse upper a α β)) ≤
        mean (finsetIndicator
          (a.1 ∩ smallAverageBaseSupport coarse
            (partitionAtomIndicator upper a) α)) +
        mean (finsetIndicator
          (largeDefectBaseSupport
            fine coarse upper a β)) := by
      exact
        mean_indicator_inter_union_le_add
          a.1
          (smallAverageBaseSupport coarse
            (partitionAtomIndicator upper a) α)
          (largeDefectBaseSupport fine coarse upper a β)
    _ ≤
        α + mean
          (atomBoundaryDefectSq fine coarse upper a) / β :=
      add_le_add
        (mean_indicator_inter_smallAverageBaseSupport_le
          coarse a.1 hα)
        (mean_indicator_largeAverageBaseSupport_le
          coarse
          (atomBoundaryDefectSq fine coarse upper a)
          (atomBoundaryDefectSq_nonneg
            fine coarse upper a) hβ)

theorem mean_indicator_ownAtomBadBaseSupport_le
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    {fine coarse : FacePartition Ω}
    (hfc : fine ≤ coarse)
    (upper : FacePartition Ω)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (ownAtomBadBaseSupport fine coarse upper α β)) ≤
      (FacePartition.complexity upper : ℝ) * α +
        (partitionAtomEnergy fine upper -
          partitionAtomEnergy coarse upper) / β := by
  calc
    mean (finsetIndicator
        (ownAtomBadBaseSupport fine coarse upper α β)) ≤
        ∑ a : upper.parts,
          mean (finsetIndicator
            (a.1 ∩ atomBadBaseSupport
              fine coarse upper a α β)) := by
      exact
        mean_finsetIndicator_biUnion_le_sum
          (Finset.univ : Finset upper.parts)
          (fun a =>
            a.1 ∩ atomBadBaseSupport
              fine coarse upper a α β)
    _ ≤
        ∑ a : upper.parts,
          (α +
            mean (atomBoundaryDefectSq
              fine coarse upper a) / β) := by
      apply Finset.sum_le_sum
      intro a _ha
      exact
        mean_indicator_atom_inter_badBaseSupport_le_local
          fine coarse upper a hα hβ
    _ =
        (FacePartition.complexity upper : ℝ) * α +
          (partitionAtomEnergy fine upper -
            partitionAtomEnergy coarse upper) / β := by
      rw [partitionAtomEnergy_sub_eq_sum_mean_sq hfc upper]
      unfold atomBoundaryDefectSq atomBoundaryDefect
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Finset.sum_div]
      rw [Fintype.card_coe]
      rfl

noncomputable def orderedOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (α β : ℝ) :
    Finset (Fin (j + 1) → G) :=
  ownAtomBadBaseSupport
    (orderedBoundaryPartition fine e)
    (orderedBoundaryPartition coarse e)
    upper α β

@[simp]
theorem mem_orderedOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k j : ℕ}
    (fine coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    (α β : ℝ) (x : Fin (j + 1) → G) :
    x ∈ orderedOwnAtomBadBaseSupport
        fine coarse e upper α β ↔
      x ∈ orderedAtomBadBaseSupport
        fine coarse e upper
          (partitionAtomAt upper x) α β := by
  exact
    mem_ownAtomBadBaseSupport
      (orderedBoundaryPartition fine e)
      (orderedBoundaryPartition coarse e)
      upper α β x

theorem mean_indicator_orderedOwnAtomBadBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    {fine coarse : OrderedFacePartitionSystem G k j}
    (hfc : OrderedFacePartitionRefines fine coarse)
    (e : OrderedFace k (j + 1))
    (upper : FacePartition (Fin (j + 1) → G))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (orderedOwnAtomBadBaseSupport
          fine coarse e upper α β)) ≤
      (FacePartition.complexity upper : ℝ) * α +
        (orderedAtomEnergy fine e upper -
          orderedAtomEnergy coarse e upper) / β := by
  exact
    mean_indicator_ownAtomBadBaseSupport_le
      (orderedBoundaryPartition_mono hfc e)
      upper hα hβ

abbrev OrderedPositiveSubface (r : ℕ) :=
  (j : Fin r) ×' OrderedFace r (j.1 + 1)

theorem exists_orderedFace_factor_through
    {k s r : ℕ} (hsr : s ≤ r) (hrk : r ≤ k)
    (f : OrderedFace k s) :
    ∃ e : OrderedFace k r, ∃ d : OrderedFace r s,
      d.trans e = f := by
  classical
  let sf : Finset (Fin k) :=
    Finset.univ.map f.toEmbedding
  have hsf_card : sf.card = s := by
    rw [show sf.card =
        (Finset.univ : Finset (Fin s)).card by
      exact Finset.card_map f.toEmbedding]
    simp
  have hsf_univ : sf ⊆ Finset.univ :=
    Finset.subset_univ sf
  obtain ⟨t, hsf_t, _ht_univ, ht⟩ :=
    Finset.exists_subsuperset_card_eq
      hsf_univ
      (by simpa [hsf_card] using hsr)
      (by simpa using hrk)
  let e : OrderedFace k r :=
    t.orderEmbOfFin ht
  have hf_mem (i : Fin s) : f i ∈ t := by
    apply hsf_t
    exact Finset.mem_map.mpr
      ⟨i, Finset.mem_univ i, rfl⟩
  let ft : Fin s ↪o t :=
    OrderEmbedding.ofStrictMono
      (fun i => ⟨f i, hf_mem i⟩)
      (fun _ _ hij => f.strictMono hij)
  let d : OrderedFace r s :=
    ft.trans (t.orderIsoOfFin ht).symm.toOrderEmbedding
  refine ⟨e, d, ?_⟩
  apply RelEmbedding.ext
  intro i
  change
    t.orderEmbOfFin ht
        ((t.orderIsoOfFin ht).symm
          ⟨f i, hf_mem i⟩) =
      f i
  rw [← Finset.coe_orderIsoOfFin_apply]
  simp

noncomputable def orderedFacePullbackFinset
    {G : Type*} [Fintype G] [DecidableEq G]
    {r j : ℕ}
    (d : OrderedFace r j)
    (S : Finset (Fin j → G)) :
    Finset (Fin r → G) := by
  classical
  exact Finset.univ.filter fun y =>
    orderedFaceTuple d y ∈ S

@[simp]
theorem mem_orderedFacePullbackFinset
    {G : Type*} [Fintype G] [DecidableEq G]
    {r j : ℕ}
    (d : OrderedFace r j)
    (S : Finset (Fin j → G))
    (y : Fin r → G) :
    y ∈ orderedFacePullbackFinset d S ↔
      orderedFaceTuple d y ∈ S := by
  simp [orderedFacePullbackFinset]

theorem mean_indicator_orderedFacePullbackFinset
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {r j : ℕ}
    (d : OrderedFace r j)
    (S : Finset (Fin j → G)) :
    mean (finsetIndicator
        (orderedFacePullbackFinset d S)) =
      mean (finsetIndicator S) := by
  rw [show
      finsetIndicator (orderedFacePullbackFinset d S) =
        fun y => finsetIndicator S
          (orderedFaceTuple d y) by
    funext y
    by_cases hy : orderedFaceTuple d y ∈ S
    · rw [finsetIndicator_of_mem hy,
        finsetIndicator_of_mem]
      exact
        (mem_orderedFacePullbackFinset d S y).2 hy
    · rw [finsetIndicator_of_not_mem hy,
        finsetIndicator_of_not_mem]
      exact fun h =>
        hy ((mem_orderedFacePullbackFinset d S y).1 h)]
  exact mean_comp_orderedFaceTuple d
    (finsetIndicator S)

noncomputable def orderedTopBadBaseDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (e : OrderedFace k r)
    (α β : ℕ → ℝ) :
    Finset (Fin r → G) := by
  classical
  exact
    (Finset.univ :
      Finset (OrderedPositiveSubface r)).biUnion fun q =>
      orderedFacePullbackFinset q.2
        (orderedOwnAtomBadBaseSupport
          (fine.layer q.1.1
            (Nat.le_of_lt q.1.2))
          (coarse.layer q.1.1
            (Nat.le_of_lt q.1.2))
          (q.2.trans e)
          (fine.partition q.1.succ
            (q.2.trans e))
          (α (q.1.1 + 1))
          (β (q.1.1 + 1)))

theorem mean_indicator_orderedTopBadBaseDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse)
    (e : OrderedFace k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1)) :
    mean (finsetIndicator
        (orderedTopBadBaseDeletion fine coarse e α β)) ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (fine.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          (orderedAtomEnergy
              (fine.layer q.1.1
                (Nat.le_of_lt q.1.2))
              (q.2.trans e)
              (fine.partition q.1.succ
                (q.2.trans e)) -
            orderedAtomEnergy
              (coarse.layer q.1.1
                (Nat.le_of_lt q.1.2))
              (q.2.trans e)
              (fine.partition q.1.succ
                (q.2.trans e))) /
            β (q.1.1 + 1)) := by
  calc
    mean (finsetIndicator
        (orderedTopBadBaseDeletion fine coarse e α β)) ≤
        ∑ q : OrderedPositiveSubface r,
          mean (finsetIndicator
            (orderedFacePullbackFinset q.2
              (orderedOwnAtomBadBaseSupport
                (fine.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (coarse.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (fine.partition q.1.succ
                  (q.2.trans e))
                (α (q.1.1 + 1))
                (β (q.1.1 + 1))))) := by
      exact
        mean_finsetIndicator_biUnion_le_sum
          (Finset.univ :
            Finset (OrderedPositiveSubface r))
          (fun q =>
            orderedFacePullbackFinset q.2
              (orderedOwnAtomBadBaseSupport
                (fine.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (coarse.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (fine.partition q.1.succ
                  (q.2.trans e))
                (α (q.1.1 + 1))
                (β (q.1.1 + 1))))
    _ ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (fine.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            (orderedAtomEnergy
                (fine.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (fine.partition q.1.succ
                  (q.2.trans e)) -
              orderedAtomEnergy
                (coarse.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (fine.partition q.1.succ
                  (q.2.trans e))) /
              β (q.1.1 + 1)) := by
      apply Finset.sum_le_sum
      intro q _hq
      rw [mean_indicator_orderedFacePullbackFinset]
      have hlayer :
          OrderedFacePartitionRefines
            (fine.layer q.1.1
              (Nat.le_of_lt q.1.2))
            (coarse.layer q.1.1
              (Nat.le_of_lt q.1.2)) := by
        intro g
        exact hfc
          ⟨q.1.1,
            Nat.lt_succ_iff.mpr
              (Nat.le_of_lt q.1.2)⟩ g
      exact
        mean_indicator_orderedOwnAtomBadBaseSupport_le
          hlayer
          (q.2.trans e)
          (fine.partition q.1.succ
            (q.2.trans e))
          (hα q.1.1) (hβ q.1.1)

noncomputable def orderedBadBaseDeletionFamily
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (fine coarse : OrderedPartitionComplex G k r)
    (α β : ℕ → ℝ) :
    OrderedPattern.DeletionFamily (G := G) k r :=
  fun e => orderedTopBadBaseDeletion fine coarse e α β

theorem faceDeletionDensity_orderedBadBaseDeletionFamily_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {fine coarse : OrderedPartitionComplex G k r}
    (hfc : fine.Refines coarse)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1))
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          fine coarse α β) e ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (fine.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          (orderedAtomEnergy
              (fine.layer q.1.1
                (Nat.le_of_lt q.1.2))
              (q.2.trans e)
              (fine.partition q.1.succ
                (q.2.trans e)) -
            orderedAtomEnergy
              (coarse.layer q.1.1
                (Nat.le_of_lt q.1.2))
              (q.2.trans e)
              (fine.partition q.1.succ
                (q.2.trans e))) /
            β (q.1.1 + 1)) := by
  rw [show
      OrderedPattern.faceDeletionDensity
          (orderedBadBaseDeletionFamily
            fine coarse α β) e =
        mean (finsetIndicator
          (orderedTopBadBaseDeletion
            fine coarse e α β)) by
    unfold OrderedPattern.faceDeletionDensity
      orderedBadBaseDeletionFamily
    rw [mean_finsetIndicator]]
  exact
    mean_indicator_orderedTopBadBaseDeletion_le
      hfc e α β hα hβ

theorem faceDeletionDensity_orderedBadBaseDeletionFamily_constant_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r M : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (hcomplex :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (P.fine.partition j e) ≤ M)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          P.fine P.coarse (fun _ => α) (fun _ => β)) e ≤
      (Fintype.card (OrderedPositiveSubface r) : ℝ) *
        ((M : ℝ) * α + P.totalAtomEnergyGap / β) := by
  calc
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          P.fine P.coarse (fun _ => α) (fun _ => β)) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.fine.partition q.1.succ
                (q.2.trans e)) : ℝ) * α +
            (orderedAtomEnergy
                (P.fine.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (P.fine.partition q.1.succ
                  (q.2.trans e)) -
              orderedAtomEnergy
                (P.coarse.layer q.1.1
                  (Nat.le_of_lt q.1.2))
                (q.2.trans e)
                (P.fine.partition q.1.succ
                  (q.2.trans e))) / β) := by
      exact
        faceDeletionDensity_orderedBadBaseDeletionFamily_le
          P.refines (fun _ => α) (fun _ => β)
          (fun _ => hα) (fun _ => hβ) e
    _ ≤
        ∑ _q : OrderedPositiveSubface r,
          ((M : ℝ) * α +
            P.totalAtomEnergyGap / β) := by
      apply Finset.sum_le_sum
      intro q _hq
      apply add_le_add
      · apply mul_le_mul_of_nonneg_right _ hα
        exact_mod_cast
          hcomplex q.1.succ (q.2.trans e)
      · apply div_le_div_of_nonneg_right _ hβ.le
        have hfineLayer :
            P.fine.layer q.1.1
                (Nat.le_of_lt q.1.2) =
              P.fine.partition q.1.castSucc := by
          rfl
        have hcoarseLayer :
            P.coarse.layer q.1.1
                (Nat.le_of_lt q.1.2) =
              P.coarse.partition q.1.castSucc := by
          rfl
        rw [hfineLayer, hcoarseLayer]
        change
          P.faceAtomEnergyGap q.1 (q.2.trans e) ≤
            P.totalAtomEnergyGap
        exact
          P.faceAtomEnergyGap_le_total
            q.1 (q.2.trans e)
    _ =
        (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          ((M : ℝ) * α +
            P.totalAtomEnergyGap / β) := by
      simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]

theorem faceDeletionDensity_orderedBadBaseDeletionFamily_constant_le_of_bound
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r M : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (hcomplex :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (P.fine.partition j e) ≤ M)
    {α β ε : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hparameters :
      (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          ((M : ℝ) * α + P.totalAtomEnergyGap / β) ≤
        ε)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          P.fine P.coarse (fun _ => α) (fun _ => β)) e ≤
      ε :=
  (faceDeletionDensity_orderedBadBaseDeletionFamily_constant_le
    P hcomplex hα hβ e).trans hparameters

theorem ClosedOrderedAtomConfiguration.isGood_of_avoids_topBadBaseDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (hrk : r ≤ k)
    (fine coarse : OrderedPartitionComplex G k r)
    (x : Fin k → G) (α β : ℕ → ℝ)
    (havoid :
      ∀ e : OrderedFace k r,
        orderedFaceTuple e x ∉
          orderedTopBadBaseDeletion
            fine coarse e α β) :
    (ClosedOrderedAtomConfiguration.ofTuple fine x).IsGood
      fine coarse α β := by
  apply
    (ClosedOrderedAtomConfiguration.ofTuple fine x).isGood_of_avoids_badBases
      fine coarse α β
  intro j hj f hbad
  obtain ⟨e, d, hde⟩ :=
    exists_orderedFace_factor_through
      (Nat.succ_le_iff.mpr hj) hrk f
  apply havoid e
  rw [orderedTopBadBaseDeletion]
  apply Finset.mem_biUnion.mpr
  refine
    ⟨⟨⟨j, hj⟩, d⟩, Finset.mem_univ _, ?_⟩
  rw [mem_orderedFacePullbackFinset]
  have htuple :
      orderedFaceTuple d (orderedFaceTuple e x) =
        orderedFaceTuple f x := by
    rw [show
        orderedFaceTuple d (orderedFaceTuple e x) =
          orderedFaceTuple (d.trans e) x by rfl,
      hde]
  rw [htuple, hde]
  exact
    (mem_orderedOwnAtomBadBaseSupport
      (fine.layer j (Nat.le_of_lt hj))
      (coarse.layer j (Nat.le_of_lt hj))
      f
      (fine.partition
        ⟨j + 1, Nat.succ_lt_succ hj⟩ f)
      (α (j + 1)) (β (j + 1))
      (orderedFaceTuple f x)).2 hbad

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace OrderedCoarseFineComplex

noncomputable def orderedCoarseOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r)
    (e : OrderedFace k (j.1 + 1))
    (α β : ℝ) :
    Finset (Fin (j.1 + 1) → G) :=
  orderedOwnAtomBadBaseSupport
    (P.fine.partition j.castSucc)
    (P.coarse.partition j.castSucc)
    e
    (P.coarse.partition j.succ e)
    α β

@[simp]
theorem mem_orderedCoarseOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r)
    (e : OrderedFace k (j.1 + 1))
    (α β : ℝ) (x : Fin (j.1 + 1) → G) :
    x ∈ P.orderedCoarseOwnAtomBadBaseSupport j e α β ↔
      x ∈ orderedAtomBadBaseSupport
        (P.fine.partition j.castSucc)
        (P.coarse.partition j.castSucc)
        e
        (P.coarse.partition j.succ e)
        (partitionAtomAt
          (P.coarse.partition j.succ e) x)
        α β := by
  exact
    mem_orderedOwnAtomBadBaseSupport
      (P.fine.partition j.castSucc)
      (P.coarse.partition j.castSucc)
      e (P.coarse.partition j.succ e) α β x

theorem mean_indicator_orderedCoarseOwnAtomBadBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (j : Fin r)
    (e : OrderedFace k (j.1 + 1))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (P.orderedCoarseOwnAtomBadBaseSupport
          j e α β)) ≤
      (FacePartition.complexity
          (P.coarse.partition j.succ e) : ℝ) * α +
        P.coarseUpperFaceAtomEnergyGap j e / β := by
  unfold orderedCoarseOwnAtomBadBaseSupport
    coarseUpperFaceAtomEnergyGap
  apply
    mean_indicator_orderedOwnAtomBadBaseSupport_le
      (fun f => P.refines j.castSucc f)
      e (P.coarse.partition j.succ e) hα hβ

end OrderedCoarseFineComplex

namespace ClosedOrderedAtomConfiguration

def IsMixedGoodAt
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (j : ℕ) (hj : j < r)
    (e : OrderedFace k (j + 1))
    (α β : ℝ) : Prop :=
  OrderedAtomIsGoodAtBoundary
    (P.fine.partition
      (⟨j, hj⟩ : Fin r).castSucc)
    (P.coarse.partition
      (⟨j, hj⟩ : Fin r).castSucc)
    e
    (P.coarse.partition
      (⟨j, hj⟩ : Fin r).succ e)
    (A.atom (⟨j, hj⟩ : Fin r).succ e)
    (orderedFaceTuple e A.witness)
    α β

def IsMixedGood
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ) : Prop :=
  ∀ (j : ℕ) (hj : j < r) (e : OrderedFace k (j + 1)),
    A.IsMixedGoodAt P j hj e
      (α (j + 1)) (β (j + 1))

theorem isMixedGoodAt_of_not_mem_coarseBadBase
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (j : ℕ) (hj : j < r)
    (e : OrderedFace k (j + 1))
    (α β : ℝ)
    (havoid :
      orderedFaceTuple e A.witness ∉
        P.orderedCoarseOwnAtomBadBaseSupport
          ⟨j, hj⟩ e α β) :
    A.IsMixedGoodAt P j hj e α β := by
  apply
    orderedAtomIsGoodAtBoundary_of_not_mem_badBase
      (P.fine.partition
        (⟨j, hj⟩ : Fin r).castSucc)
      (P.coarse.partition
        (⟨j, hj⟩ : Fin r).castSucc)
      e
      (P.coarse.partition
        (⟨j, hj⟩ : Fin r).succ e)
      (A.atom (⟨j, hj⟩ : Fin r).succ e)
      (orderedFaceTuple e A.witness)
      α β
  intro hbad
  apply havoid
  unfold
    OrderedCoarseFineComplex.orderedCoarseOwnAtomBadBaseSupport
    orderedOwnAtomBadBaseSupport
    ownAtomBadBaseSupport
  apply Finset.mem_biUnion.mpr
  refine
    ⟨A.atom (⟨j, hj⟩ : Fin r).succ e,
      Finset.mem_univ _, ?_⟩
  exact Finset.mem_inter.mpr
    ⟨A.mem_atom (⟨j, hj⟩ : Fin r).succ e, hbad⟩

theorem isMixedGood_of_avoids_coarseBadBases
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (havoid :
      ∀ (j : ℕ) (hj : j < r)
        (e : OrderedFace k (j + 1)),
        orderedFaceTuple e A.witness ∉
          P.orderedCoarseOwnAtomBadBaseSupport
            ⟨j, hj⟩ e
            (α (j + 1)) (β (j + 1))) :
    A.IsMixedGood P α β := by
  intro j hj e
  exact
    A.isMixedGoodAt_of_not_mem_coarseBadBase
      P j hj e (α (j + 1)) (β (j + 1))
      (havoid j hj e)

end ClosedOrderedAtomConfiguration

namespace OrderedCoarseFineComplex

noncomputable def orderedCoarseTopBadBaseDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : OrderedFace k r)
    (α β : ℕ → ℝ) :
    Finset (Fin r → G) := by
  classical
  exact
    (Finset.univ :
      Finset (OrderedPositiveSubface r)).biUnion fun q =>
      orderedFacePullbackFinset q.2
        (P.orderedCoarseOwnAtomBadBaseSupport
          q.1 (q.2.trans e)
          (α (q.1.1 + 1))
          (β (q.1.1 + 1)))

noncomputable def orderedCoarseBadBaseDeletionFamily
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ) :
    OrderedPattern.DeletionFamily (G := G) k r :=
  fun e => P.orderedCoarseTopBadBaseDeletion e α β

theorem mean_indicator_orderedCoarseTopBadBaseDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : OrderedFace k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1)) :
    mean (finsetIndicator
        (P.orderedCoarseTopBadBaseDeletion e α β)) ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (P.coarse.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          P.coarseUpperFaceAtomEnergyGap
              q.1 (q.2.trans e) /
            β (q.1.1 + 1)) := by
  calc
    mean (finsetIndicator
        (P.orderedCoarseTopBadBaseDeletion e α β)) ≤
        ∑ q : OrderedPositiveSubface r,
          mean (finsetIndicator
            (orderedFacePullbackFinset q.2
              (P.orderedCoarseOwnAtomBadBaseSupport
                q.1 (q.2.trans e)
                (α (q.1.1 + 1))
                (β (q.1.1 + 1))))) := by
      exact
        mean_finsetIndicator_biUnion_le_sum
          (Finset.univ :
            Finset (OrderedPositiveSubface r))
          (fun q =>
            orderedFacePullbackFinset q.2
              (P.orderedCoarseOwnAtomBadBaseSupport
                q.1 (q.2.trans e)
                (α (q.1.1 + 1))
                (β (q.1.1 + 1))))
    _ ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            P.coarseUpperFaceAtomEnergyGap
                q.1 (q.2.trans e) /
              β (q.1.1 + 1)) := by
      apply Finset.sum_le_sum
      intro q _hq
      rw [mean_indicator_orderedFacePullbackFinset]
      exact
        mean_indicator_orderedCoarseOwnAtomBadBaseSupport_le
          P q.1 (q.2.trans e)
          (hα q.1.1) (hβ q.1.1)

theorem faceDeletionDensity_orderedCoarseBadBaseDeletionFamily_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1))
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (P.orderedCoarseBadBaseDeletionFamily α β) e ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (P.coarse.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          P.coarseUpperFaceAtomEnergyGap
              q.1 (q.2.trans e) /
            β (q.1.1 + 1)) := by
  rw [show
      OrderedPattern.faceDeletionDensity
          (P.orderedCoarseBadBaseDeletionFamily α β) e =
        mean (finsetIndicator
          (P.orderedCoarseTopBadBaseDeletion e α β)) by
    unfold OrderedPattern.faceDeletionDensity
      orderedCoarseBadBaseDeletionFamily
    rw [mean_finsetIndicator]]
  exact
    mean_indicator_orderedCoarseTopBadBaseDeletion_le
      P e α β hα hβ

theorem faceDeletionDensity_orderedCoarseBadBaseDeletionFamily_le_fineGap
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1))
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (P.orderedCoarseBadBaseDeletionFamily α β) e ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (P.coarse.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          ((FacePartition.complexity
              (P.fine.partition q.1.succ
                (q.2.trans e)) : ℝ) *
            P.faceAtomEnergyGap
              q.1 (q.2.trans e)) /
            β (q.1.1 + 1)) := by
  calc
    OrderedPattern.faceDeletionDensity
        (P.orderedCoarseBadBaseDeletionFamily α β) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            P.coarseUpperFaceAtomEnergyGap
                q.1 (q.2.trans e) /
              β (q.1.1 + 1)) :=
      faceDeletionDensity_orderedCoarseBadBaseDeletionFamily_le
        P α β hα hβ e
    _ ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            ((FacePartition.complexity
                (P.fine.partition q.1.succ
                  (q.2.trans e)) : ℝ) *
              P.faceAtomEnergyGap
                q.1 (q.2.trans e)) /
              β (q.1.1 + 1)) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact add_le_add
        (le_refl _)
        (div_le_div_of_nonneg_right
          (P.coarseUpperFaceAtomEnergyGap_le
            q.1 (q.2.trans e))
          (hβ q.1.1).le)

theorem faceDeletionDensity_orderedCoarseBadBaseDeletionFamily_constant_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r coarseBound fineBound : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (hcoarse :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (P.coarse.partition j e) ≤ coarseBound)
    (hfine :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (P.fine.partition j e) ≤ fineBound)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (P.orderedCoarseBadBaseDeletionFamily
          (fun _ => α) (fun _ => β)) e ≤
      (Fintype.card (OrderedPositiveSubface r) : ℝ) *
        ((coarseBound : ℝ) * α +
          (fineBound : ℝ) * P.totalAtomEnergyGap / β) := by
  calc
    OrderedPattern.faceDeletionDensity
        (P.orderedCoarseBadBaseDeletionFamily
          (fun _ => α) (fun _ => β)) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) * α +
            ((FacePartition.complexity
                (P.fine.partition q.1.succ
                  (q.2.trans e)) : ℝ) *
              P.faceAtomEnergyGap
                q.1 (q.2.trans e)) / β) := by
      exact
        faceDeletionDensity_orderedCoarseBadBaseDeletionFamily_le_fineGap
          P (fun _ => α) (fun _ => β)
          (fun _ => hα) (fun _ => hβ) e
    _ ≤
        ∑ _q : OrderedPositiveSubface r,
          ((coarseBound : ℝ) * α +
            (fineBound : ℝ) * P.totalAtomEnergyGap / β) := by
      apply Finset.sum_le_sum
      intro q _hq
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr
            (hcoarse q.1.succ (q.2.trans e)))
          hα
      · apply div_le_div_of_nonneg_right _ hβ.le
        calc
          (FacePartition.complexity
                (P.fine.partition q.1.succ
                  (q.2.trans e)) : ℝ) *
              P.faceAtomEnergyGap
                q.1 (q.2.trans e) ≤
              (fineBound : ℝ) *
                P.faceAtomEnergyGap
                  q.1 (q.2.trans e) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr
                (hfine q.1.succ (q.2.trans e)))
              (P.faceAtomEnergyGap_nonneg
                q.1 (q.2.trans e))
          _ ≤
              (fineBound : ℝ) *
                P.totalAtomEnergyGap :=
            mul_le_mul_of_nonneg_left
              (P.faceAtomEnergyGap_le_total
                q.1 (q.2.trans e))
              (Nat.cast_nonneg fineBound)
    _ =
        (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          ((coarseBound : ℝ) * α +
            (fineBound : ℝ) * P.totalAtomEnergyGap / β) := by
      simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]

end OrderedCoarseFineComplex

namespace ClosedOrderedAtomConfiguration

theorem isMixedGood_of_avoids_coarseTopBadBaseDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (hrk : r ≤ k)
    (P : OrderedCoarseFineComplex G k r)
    (x : Fin k → G) (α β : ℕ → ℝ)
    (havoid :
      ∀ e : OrderedFace k r,
        orderedFaceTuple e x ∉
          P.orderedCoarseTopBadBaseDeletion e α β) :
    (ClosedOrderedAtomConfiguration.ofTuple
      P.coarse x).IsMixedGood P α β := by
  apply
    (ClosedOrderedAtomConfiguration.ofTuple
      P.coarse x).isMixedGood_of_avoids_coarseBadBases
      P α β
  intro j hj f hbad
  obtain ⟨e, d, hde⟩ :=
    exists_orderedFace_factor_through
      (Nat.succ_le_iff.mpr hj) hrk f
  apply havoid e
  rw [
    OrderedCoarseFineComplex.orderedCoarseTopBadBaseDeletion]
  apply Finset.mem_biUnion.mpr
  refine
    ⟨⟨⟨j, hj⟩, d⟩, Finset.mem_univ _, ?_⟩
  rw [mem_orderedFacePullbackFinset]
  have htuple :
      orderedFaceTuple d (orderedFaceTuple e x) =
        orderedFaceTuple f x := by
    rw [show
        orderedFaceTuple d (orderedFaceTuple e x) =
          orderedFaceTuple (d.trans e) x by rfl,
      hde]
  rw [htuple, hde]
  exact hbad

end ClosedOrderedAtomConfiguration

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedConfigurationCounting
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

structure PositiveOrderedFace (k r : ℕ) where
  lowerRank : Fin r
  face : OrderedFace k (lowerRank.1 + 1)
deriving DecidableEq

namespace PositiveOrderedFace

def equivSigma (k r : ℕ) :
    PositiveOrderedFace k r ≃
      Σ j : Fin r, OrderedFace k (j.1 + 1) where
  toFun e := ⟨e.lowerRank, e.face⟩
  invFun e := ⟨e.1, e.2⟩
  left_inv e := by cases e; rfl
  right_inv e := by cases e; rfl

noncomputable instance instFintype (k r : ℕ) :
    Fintype (PositiveOrderedFace k r) :=
  Fintype.ofEquiv
    (Σ j : Fin r, OrderedFace k (j.1 + 1))
    (equivSigma k r).symm

def rank {k r : ℕ} (e : PositiveOrderedFace k r) : ℕ :=
  e.lowerRank.1 + 1

@[simp]
theorem rank_pos {k r : ℕ} (e : PositiveOrderedFace k r) :
    0 < e.rank := by
  simp [rank]

noncomputable def boundary
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1)) :
    PositiveOrderedFace k r := by
  let j : Fin r :=
    ⟨e.lowerRank.1 - 1,
      lt_of_le_of_lt (Nat.sub_le _ _) e.lowerRank.2⟩
  refine ⟨j, ?_⟩
  have hj : j.1 + 1 = e.lowerRank.1 := by
    simp only [j]
    omega
  exact hj ▸ eraseBoundaryFace e.face i

@[simp]
theorem boundary_lowerRank
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1)) :
    (e.boundary hpos i).lowerRank.1 =
      e.lowerRank.1 - 1 := by
  rfl

theorem boundary_rank_lt
    {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1)) :
    (e.boundary hpos i).rank < e.rank := by
  simp only [rank, boundary_lowerRank]
  omega

theorem orderedFaceTuple_boundary
    {G : Type*} {k r : ℕ}
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1))
    (x : Fin k → G) :
    orderedFaceTuple (e.boundary hpos i).face x =
      (by
        have hj :
            (e.boundary hpos i).lowerRank.1 + 1 =
              e.lowerRank.1 := by
          simp only [boundary_lowerRank]
          omega
        exact hj ▸
          eraseBoundaryCoordinate i
            (orderedFaceTuple e.face x)) := by
  rcases e with ⟨⟨n, hn⟩, face⟩
  cases n with
  | zero => simp at hpos
  | succ n =>
      rfl

end PositiveOrderedFace

def IsDownwardClosedPositiveFaces
    {k r : ℕ}
    (s : Finset (PositiveOrderedFace k r)) : Prop :=
  ∀ (e : PositiveOrderedFace k r), e ∈ s →
    ∀ (hpos : 0 < e.lowerRank.1)
      (i : Fin (e.lowerRank.1 + 1)),
      e.boundary hpos i ∈ s

theorem downwardClosed_empty
    {k r : ℕ} :
    IsDownwardClosedPositiveFaces
      (∅ : Finset (PositiveOrderedFace k r)) := by
  intro e he
  simp at he

theorem downwardClosed_univ
    {k r : ℕ} :
    IsDownwardClosedPositiveFaces
      (Finset.univ : Finset (PositiveOrderedFace k r)) := by
  intro e _ hpos i
  exact Finset.mem_univ _

theorem exists_maxRank_mem
    {k r : ℕ}
    (s : Finset (PositiveOrderedFace k r))
    (hs : s.Nonempty) :
    ∃ e ∈ s, ∀ f ∈ s, f.rank ≤ e.rank := by
  classical
  induction s using Finset.induction with
  | empty =>
      exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
      by_cases hs0 : s.Nonempty
      · obtain ⟨e, he, hmax⟩ := ih hs0
        by_cases hae : a.rank ≤ e.rank
        · refine ⟨e, Finset.mem_insert_of_mem he, ?_⟩
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · exact hae
          · exact hmax f hf
        · refine ⟨a, by simp, ?_⟩
          intro f hf
          rw [Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · exact le_rfl
          · exact le_trans (hmax f hf) (Nat.le_of_not_ge hae)
      · have hsEmpty : s = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hs0
        subst s
        refine ⟨a, by simp, ?_⟩
        intro f hf
        have hfa : f = a := by simpa using hf
        subst f
        exact le_rfl

theorem IsDownwardClosedPositiveFaces.erase_maxRank
    {k r : ℕ}
    {s : Finset (PositiveOrderedFace k r)}
    (hclosed : IsDownwardClosedPositiveFaces s)
    {e : PositiveOrderedFace k r} (he : e ∈ s)
    (hmax : ∀ f ∈ s, f.rank ≤ e.rank) :
    IsDownwardClosedPositiveFaces (s.erase e) := by
  intro f hf hpos i
  have hfS : f ∈ s := Finset.mem_of_mem_erase hf
  have hbS := hclosed f hfS hpos i
  apply Finset.mem_erase.mpr
  refine ⟨?_, hbS⟩
  intro hbe
  have hranklt := f.boundary_rank_lt hpos i
  have hfle := hmax f hfS
  subst e
  omega

theorem exists_positiveFace_coordinate_not_mem_range
    {k r : ℕ}
    (e f : PositiveOrderedFace k r)
    (hle : f.rank ≤ e.rank) (hne : f ≠ e) :
    ∃ i : Fin (e.lowerRank.1 + 1),
      e.face i ∉ Set.range f.face := by
  classical
  rcases e with ⟨ej, ef⟩
  rcases f with ⟨fj, ff⟩
  by_contra hnone
  push Not at hnone
  have hsubset :
      Finset.univ.map ef.toEmbedding ⊆
        Finset.univ.map ff.toEmbedding := by
    intro v hv
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨j, hj⟩ := hnone i
    exact Finset.mem_map.mpr
      ⟨j, Finset.mem_univ _, hj⟩
  have hreverseRank : ej.1 + 1 ≤ fj.1 + 1 := by
    have hc :=
      Finset.card_le_card hsubset
    simpa [PositiveOrderedFace.rank] using hc
  have hforwardRank : fj.1 + 1 ≤ ej.1 + 1 := by
    simpa [PositiveOrderedFace.rank] using hle
  have hlowerVal : ej.1 = fj.1 := by
    omega
  have hlower : ej = fj := Fin.ext hlowerVal
  subst fj
  have hsets :
      Finset.univ.map ef.toEmbedding =
        Finset.univ.map ff.toEmbedding := by
    apply Finset.eq_of_subset_of_card_le hsubset
    simp
  have hrange : Set.range ef = Set.range ff := by
    ext v
    have hv := Finset.ext_iff.mp hsets v
    simpa using hv
  apply hne
  congr
  exact OrderEmbedding.range_inj_of_wellFoundedLT.mp hrange.symm

noncomputable def positiveFaceMissingCoordinate
    {k r : ℕ}
    (e f : PositiveOrderedFace k r)
    (hle : f.rank ≤ e.rank) (hne : f ≠ e) :
    Fin (e.lowerRank.1 + 1) :=
  Classical.choose
    (exists_positiveFace_coordinate_not_mem_range
      e f hle hne)

theorem positiveFaceMissingCoordinate_not_mem_range
    {k r : ℕ}
    (e f : PositiveOrderedFace k r)
    (hle : f.rank ≤ e.rank) (hne : f ≠ e) :
    e.face (positiveFaceMissingCoordinate e f hle hne) ∉
      Set.range f.face :=
  Classical.choose_spec
    (exists_positiveFace_coordinate_not_mem_range
      e f hle hne)

theorem orderedFaceTuple_split_update_eq_of_missing
    {G : Type*} {k n m : ℕ}
    (e : OrderedFace k n) (f : OrderedFace k m)
    (i : Fin n)
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin n → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) =
      orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  funext t
  by_cases hfe : f t ∈ Set.range e
  · obtain ⟨q, hq⟩ := hfe
    have hqi : q ≠ i := by
      intro h
      apply hmissing
      exact ⟨t, (h ▸ hq).symm⟩
    have hleft :=
      congrFun
        (orderedFaceTuple_splitOrderedFaceEquiv_symm
          e (Function.update y i a) z) q
    have hright :=
      congrFun
        (orderedFaceTuple_splitOrderedFaceEquiv_symm
          e y z) q
    change
      ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) (e q) =
        Function.update y i a q at hleft
    change
      ((splitOrderedFaceEquiv e).symm (y, z)) (e q) =
        y q at hright
    change
      ((splitOrderedFaceEquiv e).symm
          (Function.update y i a, z)) (f t) =
        ((splitOrderedFaceEquiv e).symm (y, z)) (f t)
    rw [← hq, hleft, hright]
    simp [hqi]
  · let v : OrderedFaceComplement e := ⟨f t, hfe⟩
    have hleft :=
      congrFun
        (orderedFaceComplementTuple_splitOrderedFaceEquiv_symm
          e (Function.update y i a) z) v
    have hright :=
      congrFun
        (orderedFaceComplementTuple_splitOrderedFaceEquiv_symm
          e y z) v
    exact hleft.trans hright.symm

theorem orderedFaceTuple_split_insertErased_eq_of_missing
    {G : Type*} {k j m : ℕ}
    (e : OrderedFace k (j + 1)) (f : OrderedFace k m)
    (i : Fin (j + 1))
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin (j + 1) → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm
          (Fin.insertNth i a
            (eraseBoundaryCoordinate i y), z)) =
      orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  have hinsert :
      Fin.insertNth i a (eraseBoundaryCoordinate i y) =
        Function.update y i a := by
    exact Fin.insertNth_removeNth i a y
  rw [hinsert]
  exact orderedFaceTuple_split_update_eq_of_missing
    e f i hmissing a y z

def configurationFaceWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  partitionAtomIndicator
    (C.partition e.lowerRank.succ e.face)
    (A.atom e.lowerRank.succ e.face) y

theorem configurationFaceWeight_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    0 ≤ configurationFaceWeight A e y :=
  partitionAtomIndicator_nonneg _ _ _

theorem configurationFaceWeight_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationFaceWeight A e y ≤ 1 :=
  partitionAtomIndicator_le_one _ _ _

noncomputable def partialConfigurationWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (x : Fin k → G) : ℝ :=
  ∏ e ∈ s,
    configurationFaceWeight A e
      (orderedFaceTuple e.face x)

noncomputable def partialConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r)) : ℝ :=
  mean (partialConfigurationWeight A s)

noncomputable def fullConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C) : ℝ :=
  partialConfigurationCount A Finset.univ

@[simp]
theorem partialConfigurationWeight_empty
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (x : Fin k → G) :
    partialConfigurationWeight A ∅ x = 1 := by
  simp [partialConfigurationWeight]

@[simp]
theorem partialConfigurationCount_empty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C) :
    partialConfigurationCount A ∅ = 1 := by
  change mean (fun _x : Fin k → G => (1 : ℝ)) = 1
  exact mean_const 1

theorem partialConfigurationWeight_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (x : Fin k → G) :
    0 ≤ partialConfigurationWeight A s x := by
  unfold partialConfigurationWeight
  exact Finset.prod_nonneg fun e he =>
    configurationFaceWeight_nonneg A e _

theorem partialConfigurationWeight_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (x : Fin k → G) :
    partialConfigurationWeight A s x ≤ 1 := by
  unfold partialConfigurationWeight
  apply Finset.prod_le_one₀
  · intro e he
    exact configurationFaceWeight_nonneg A e _
  · intro e he
    exact configurationFaceWeight_le_one A e _

theorem orderedFaceTuple_split_insertNth_erase_eq_of_missing
    {G : Type*} {k j m : ℕ}
    (e : OrderedFace k (j + 1)) (f : OrderedFace k m)
    (i : Fin (j + 1))
    (hmissing : e i ∉ Set.range f)
    (a : G) (y : Fin (j + 1) → G)
    (z : OrderedFaceComplement e → G) :
    orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm
          (Fin.insertNth i a (eraseCoordinate i y), z)) =
      orderedFaceTuple f
        ((splitOrderedFaceEquiv e).symm (y, z)) := by
  rw [insertNth_eraseCoordinate_eq_update]
  exact orderedFaceTuple_split_update_eq_of_missing
    e f i hmissing a y z

noncomputable def configurationMissingCoordinate
    {k r : ℕ}
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax : ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (f : PositiveOrderedFace k r) :
    Fin (e.lowerRank.1 + 1) := by
  classical
  by_cases hf : f ∈ s.erase e
  · exact positiveFaceMissingCoordinate e f
      (hmax f hf) (Finset.mem_erase.mp hf).1
  · exact 0

theorem configurationMissingCoordinate_not_mem_range
    {k r : ℕ}
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax : ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    {f : PositiveOrderedFace k r}
    (hf : f ∈ s.erase e) :
    e.face
        (configurationMissingCoordinate s e hmax f) ∉
      Set.range f.face := by
  rw [configurationMissingCoordinate]
  simp only [dite_eq_left hf]
  exact positiveFaceMissingCoordinate_not_mem_range
    e f (hmax f hf) (Finset.mem_erase.mp hf).1

noncomputable def configurationRemainderCutTest
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax : ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (a : G)
    (z : OrderedFaceComplement e.face → G) :
    CutTestFamily G (e.lowerRank.1 + 1) :=
  fun i y =>
    ∏ f ∈ s.erase e,
      if _hcoord :
          configurationMissingCoordinate s e hmax f = i
      then
        configurationFaceWeight A f
          (orderedFaceTuple f.face
            ((splitOrderedFaceEquiv e.face).symm
              (Fin.insertNth i a y, z)))
      else 1

theorem configurationRemainderCutTest_bounded
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax : ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (a : G)
    (z : OrderedFaceComplement e.face → G) :
    IsBoundedCutTest
      (configurationRemainderCutTest A s e hmax a z) := by
  constructor
  · intro i y
    unfold configurationRemainderCutTest
    apply Finset.prod_nonneg
    intro f hf
    split_ifs
    · exact configurationFaceWeight_nonneg A f _
    · positivity
  · intro i y
    unfold configurationRemainderCutTest
    apply Finset.prod_le_one₀
    · intro f hf
      split_ifs
      · exact configurationFaceWeight_nonneg A f _
      · positivity
    · intro f hf
      split_ifs
      · exact configurationFaceWeight_le_one A f _
      · exact le_rfl

theorem cutTestProduct_configurationRemainderCutTest
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax : ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (a : G)
    (y : Fin (e.lowerRank.1 + 1) → G)
    (z : OrderedFaceComplement e.face → G) :
    cutTestProduct
        (configurationRemainderCutTest A s e hmax a z) y =
      partialConfigurationWeight A (s.erase e)
        ((splitOrderedFaceEquiv e.face).symm (y, z)) := by
  classical
  unfold cutTestProduct configurationRemainderCutTest
  rw [Finset.prod_comm]
  unfold partialConfigurationWeight
  apply Finset.prod_congr rfl
  intro f hf
  let i :=
    configurationMissingCoordinate s e hmax f
  have hmissing :
      e.face i ∉ Set.range f.face :=
    configurationMissingCoordinate_not_mem_range
      s e hmax hf
  calc
    (∏ q : Fin (e.lowerRank.1 + 1),
        if hcoord :
            configurationMissingCoordinate s e hmax f = q
        then
          configurationFaceWeight A f
            (orderedFaceTuple f.face
              ((splitOrderedFaceEquiv e.face).symm
                (Fin.insertNth q a
                  (eraseCoordinate q y), z)))
        else 1) =
        (if hcoord :
            configurationMissingCoordinate s e hmax f = i
        then
          configurationFaceWeight A f
            (orderedFaceTuple f.face
              ((splitOrderedFaceEquiv e.face).symm
                (Fin.insertNth i a
                  (eraseCoordinate i y), z)))
        else 1) := by
      apply Fintype.prod_eq_single i
      intro q hqi
      have hne :
          configurationMissingCoordinate s e hmax f ≠ q := by
        intro h
        exact hqi h.symm
      simp [hne]
    _ =
        configurationFaceWeight A f
          (orderedFaceTuple f.face
            ((splitOrderedFaceEquiv e.face).symm
              (Fin.insertNth i a
                (eraseCoordinate i y), z))) := by
      simp [i]
    _ =
        configurationFaceWeight A f
          (orderedFaceTuple f.face
            ((splitOrderedFaceEquiv e.face).symm (y, z))) := by
      rw [orderedFaceTuple_split_insertNth_erase_eq_of_missing
        e.face f.face i hmissing a y z]

def positiveFaceLowerLayer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (C : OrderedPartitionComplex G k r)
    (e : PositiveOrderedFace k r) :
    OrderedFacePartitionSystem G k e.lowerRank.1 :=
  C.partition e.lowerRank.castSucc

noncomputable def configurationCoarseDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r) : ℝ :=
  orderedBoundaryStructured
    (positiveFaceLowerLayer P.coarse e)
    e.face
    (partitionAtomIndicator
      (P.fine.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face))
    (orderedFaceTuple e.face A.witness)

noncomputable def configurationFineDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  orderedBoundaryStructured
    (positiveFaceLowerLayer P.fine e)
    e.face
    (partitionAtomIndicator
      (P.fine.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face))
    y

noncomputable def configurationDefect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  configurationFineDensity P A e y -
    configurationCoarseDensity P A e

noncomputable def configurationUniform
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  configurationFaceWeight A e y -
    configurationFineDensity P A e y

noncomputable def configurationBoundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  partitionAtomIndicator
    (orderedBoundaryPartition
      (positiveFaceLowerLayer P.coarse e) e.face)
    (orderedBoundaryAtomAt
      (positiveFaceLowerLayer P.coarse e) e.face
      (orderedFaceTuple e.face A.witness))
    y

theorem configurationCoarseDensity_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r) :
    0 ≤ configurationCoarseDensity P A e := by
  exact conditionalMean_nonneg _
    (partitionAtomIndicator_nonneg _ _) _

theorem configurationCoarseDensity_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r) :
    configurationCoarseDensity P A e ≤ 1 := by
  exact conditionalMean_le_one _
    (partitionAtomIndicator_le_one _ _) _

theorem configurationBoundaryIndicator_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    0 ≤ configurationBoundaryIndicator P A e y :=
  partitionAtomIndicator_nonneg _ _ _

theorem configurationBoundaryIndicator_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationBoundaryIndicator P A e y ≤ 1 :=
  partitionAtomIndicator_le_one _ _ _

theorem configurationFaceWeight_decompose
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationFaceWeight A e y =
      configurationCoarseDensity P A e +
        configurationDefect P A e y +
        configurationUniform P A e y := by
  unfold configurationDefect configurationUniform
  ring

theorem coarse_boundary_mem_of_boundary_weight_ne_zero
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1))
    (x : Fin k → G)
    (hweight :
      configurationFaceWeight A (e.boundary hpos i)
          (orderedFaceTuple (e.boundary hpos i).face x) ≠
        0) :
    eraseBoundaryCoordinate i (orderedFaceTuple e.face x) ∈
      (positiveFaceLowerLayer P.coarse e
        (eraseBoundaryFace e.face i)).part
        (eraseBoundaryCoordinate i
          (orderedFaceTuple e.face A.witness)) := by
  rcases e with ⟨⟨n, hn⟩, eface⟩
  cases n with
  | zero =>
      simp at hpos
  | succ n =>
      let f :=
        (⟨⟨n, by omega⟩,
            eraseBoundaryFace eface i⟩ :
          PositiveOrderedFace k r)
      have hfine :
          orderedFaceTuple f.face x ∈
            (A.atom f.lowerRank.succ f.face).1 := by
        by_contra hnot
        exact hweight
          (partitionAtomIndicator_of_not_mem
            (P.fine.partition f.lowerRank.succ f.face)
            (A.atom f.lowerRank.succ f.face) hnot)
      have hcanonical :
          (A.atom f.lowerRank.succ f.face).1 =
            (P.fine.partition f.lowerRank.succ f.face).part
              (orderedFaceTuple f.face A.witness) := by
        exact congrArg Subtype.val
          (A.atom_eq_partitionAtomAt
            f.lowerRank.succ f.face)
      rw [hcanonical] at hfine
      have hcoarse :
          orderedFaceTuple f.face x ∈
            (P.coarse.partition f.lowerRank.succ f.face).part
              (orderedFaceTuple f.face A.witness) :=
        FacePartition.part_subset_of_le
          (P.refines f.lowerRank.succ f.face)
          (orderedFaceTuple f.face A.witness) hfine
      let j : Fin (r + 1) :=
        ⟨n + 1, Nat.lt_succ_of_lt hn⟩
      have hfj : f.lowerRank.succ = j := by
        apply Fin.ext
        rfl
      have hcoarse' :
          orderedFaceTuple f.face x ∈
            (P.coarse.partition j f.face).part
              (orderedFaceTuple f.face A.witness) := by
        subst j
        exact hcoarse
      simpa [f, j, positiveFaceLowerLayer,
        OrderedPartitionComplex.layer] using hcoarse'

theorem configurationBoundaryIndicator_mul_remainder
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (x : Fin k → G) :
    configurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x) *
        partialConfigurationWeight A (s.erase e) x =
      partialConfigurationWeight A (s.erase e) x := by
  by_cases hrem :
      partialConfigurationWeight A (s.erase e) x = 0
  · rw [hrem, mul_zero]
  · have hbaseMem :
        orderedFaceTuple e.face x ∈
          (orderedBoundaryAtomAt
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedFaceTuple e.face A.witness)).1 := by
      rw [mem_orderedBoundaryAtomAt_iff]
      intro i
      by_cases hzero : e.lowerRank.1 = 0
      · have heq :
            eraseBoundaryCoordinate i
                (orderedFaceTuple e.face x) =
              eraseBoundaryCoordinate i
                (orderedFaceTuple e.face A.witness) := by
          funext q
          have hq : q.1 < 0 := by
            simpa [hzero] using q.2
          omega
        rw [heq]
        exact
          (positiveFaceLowerLayer P.coarse e
            (eraseBoundaryFace e.face i)).mem_part
            (Finset.mem_univ _)
      · have hpos : 0 < e.lowerRank.1 :=
          Nat.pos_of_ne_zero hzero
        let f := e.boundary hpos i
        have hfS : f ∈ s :=
          hclosed e he hpos i
        have hfe : f ≠ e := by
          intro h
          have hlt := e.boundary_rank_lt hpos i
          change e.boundary hpos i = e at h
          rw [h] at hlt
          exact (Nat.lt_irrefl _ hlt)
        have hfErase : f ∈ s.erase e :=
          Finset.mem_erase.mpr ⟨hfe, hfS⟩
        have hfactor :
            configurationFaceWeight A f
                (orderedFaceTuple f.face x) ≠ 0 := by
          have hprod :
              (∏ g ∈ s.erase e,
                configurationFaceWeight A g
                  (orderedFaceTuple g.face x)) ≠ 0 := by
            simpa [partialConfigurationWeight] using hrem
          exact Finset.prod_ne_zero_iff.mp hprod f hfErase
        exact coarse_boundary_mem_of_boundary_weight_ne_zero
          P A e hpos i x hfactor
    rw [configurationBoundaryIndicator,
      partitionAtomIndicator_of_mem _ _ hbaseMem,
      one_mul]

noncomputable def configurationContribution
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (q : (Fin (e.lowerRank.1 + 1) → G) → ℝ) : ℝ :=
  mean fun x : Fin k → G =>
    q (orderedFaceTuple e.face x) *
      partialConfigurationWeight A (s.erase e) x

theorem partialConfigurationWeight_eq_face_mul_erase
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (x : Fin k → G) :
    partialConfigurationWeight A s x =
      configurationFaceWeight A e
          (orderedFaceTuple e.face x) *
        partialConfigurationWeight A (s.erase e) x := by
  unfold partialConfigurationWeight
  exact
    (Finset.mul_prod_erase s
      (fun f =>
        configurationFaceWeight A f
          (orderedFaceTuple f.face x)) he).symm

theorem partialConfigurationCount_decompose
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r) (he : e ∈ s) :
    partialConfigurationCount A s =
      configurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e) +
        configurationContribution A s e
          (configurationDefect P A e) +
        configurationContribution A s e
          (configurationUniform P A e) := by
  rw [partialConfigurationCount, partialConfigurationCount]
  have hpoint :
      partialConfigurationWeight A s =
        fun x =>
          configurationCoarseDensity P A e *
              partialConfigurationWeight A (s.erase e) x +
            configurationDefect P A e
                (orderedFaceTuple e.face x) *
              partialConfigurationWeight A (s.erase e) x +
            configurationUniform P A e
                (orderedFaceTuple e.face x) *
              partialConfigurationWeight A (s.erase e) x := by
    funext x
    rw [partialConfigurationWeight_eq_face_mul_erase
      A s e he x,
      configurationFaceWeight_decompose P A e]
    ring
  rw [hpoint, mean_add, mean_add, mean_smul]
  rfl

theorem configurationFace_isFaceCutRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (e : PositiveOrderedFace k r) :
    (⟨orderedBoundaryPartition
        (positiveFaceLowerLayer P.fine e) e.face⟩ :
      FaceRegularityState
        (Fin (e.lowerRank.1 + 1) → G)).IsFaceCutRegular
      (partitionAtomIndicator
        (P.fine.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face))
      (ε e.lowerRank) := by
  rw [positiveFaceLowerLayer]
  exact
    (hregular e.lowerRank).toBounded
      e.face
      (A.atom e.lowerRank.succ e.face)

theorem ClosedOrderedAtomConfiguration.IsGood.atPositiveFace
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (e : PositiveOrderedFace k r) :
    OrderedAtomIsGoodAtBoundary
      (positiveFaceLowerLayer P.fine e)
      (positiveFaceLowerLayer P.coarse e)
      e.face
      (P.fine.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
      (orderedFaceTuple e.face A.witness)
      (α e.rank) (β e.rank) := by
  rcases e with ⟨⟨j, hj⟩, e⟩
  exact hgood j hj e

theorem configurationContribution_uniform_eq_mean_faceCutCorrelation
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (a : G) :
    configurationContribution A s e
        (configurationUniform P A e) =
      mean fun z : OrderedFaceComplement e.face → G =>
        (⟨orderedBoundaryPartition
            (positiveFaceLowerLayer P.fine e) e.face⟩ :
          FaceRegularityState
            (Fin (e.lowerRank.1 + 1) → G)).faceCutCorrelation
          (partitionAtomIndicator
            (P.fine.partition e.lowerRank.succ e.face)
            (A.atom e.lowerRank.succ e.face))
          (configurationRemainderCutTest
            A s e hmax a z) := by
  unfold configurationContribution
  rw [mean_splitOrderedFace e.face, mean₂_comm]
  unfold mean₂
  apply congrArg mean
  funext z
  unfold FaceRegularityState.faceCutCorrelation
  apply congrArg mean
  funext y
  rw [cutTestProduct_configurationRemainderCutTest
    A s e hmax a y z]
  simp only [orderedFaceTuple_splitOrderedFaceEquiv_symm]
  rfl

theorem abs_configurationContribution_uniform_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank) :
    |configurationContribution A s e
        (configurationUniform P A e)| ≤
      ε e.lowerRank := by
  rw [configurationContribution_uniform_eq_mean_faceCutCorrelation
    P A s e hmax (Classical.choice inferInstance)]
  let S :
      FaceRegularityState
        (Fin (e.lowerRank.1 + 1) → G) :=
    ⟨orderedBoundaryPartition
      (positiveFaceLowerLayer P.fine e) e.face⟩
  let f :
      (Fin (e.lowerRank.1 + 1) → G) → ℝ :=
    partitionAtomIndicator
      (P.fine.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
  calc
    |mean fun z : OrderedFaceComplement e.face → G =>
        S.faceCutCorrelation f
          (configurationRemainderCutTest A s e hmax
            (Classical.choice inferInstance) z)| ≤
        mean fun z : OrderedFaceComplement e.face → G =>
          |S.faceCutCorrelation f
            (configurationRemainderCutTest A s e hmax
              (Classical.choice inferInstance) z)| :=
      Finset.abs_expect_le Finset.univ _
    _ ≤
        mean fun _z : OrderedFaceComplement e.face → G =>
          ε e.lowerRank := by
      apply mean_mono
      intro z
      exact
        configurationFace_isFaceCutRegular
          P A ε hregular e
          (configurationRemainderCutTest A s e hmax
            (Classical.choice inferInstance) z)
          (configurationRemainderCutTest_bounded
            A s e hmax (Classical.choice inferInstance) z)
    _ = ε e.lowerRank := mean_const _

theorem configurationDefect_mul_boundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationDefect P A e y *
        configurationBoundaryIndicator P A e y =
      orderedAtomBoundaryDefect
          (positiveFaceLowerLayer P.fine e)
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (P.fine.partition e.lowerRank.succ e.face)
          (A.atom e.lowerRank.succ e.face) y *
        configurationBoundaryIndicator P A e y := by
  let Q :=
    orderedBoundaryPartition
      (positiveFaceLowerLayer P.coarse e) e.face
  let b : Q.parts :=
    orderedBoundaryAtomAt
      (positiveFaceLowerLayer P.coarse e) e.face
      (orderedFaceTuple e.face A.witness)
  let f :
      (Fin (e.lowerRank.1 + 1) → G) → ℝ :=
    partitionAtomIndicator
      (P.fine.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
  by_cases hy : y ∈ b.1
  · have hcoarse :
        conditionalMean Q f y =
          conditionalMean Q f
            (orderedFaceTuple e.face A.witness) := by
      exact conditionalMean_eq_of_mem_part Q f hy
    rw [configurationBoundaryIndicator,
      partitionAtomIndicator_of_mem _ _ hy,
      mul_one, mul_one]
    change
      conditionalMean
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.fine e) e.face)
            f y -
          conditionalMean Q f
            (orderedFaceTuple e.face A.witness) =
        conditionalMean
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.fine e) e.face)
            f y -
          conditionalMean Q f y
    rw [hcoarse]
  · rw [configurationBoundaryIndicator,
      partitionAtomIndicator_of_not_mem _ _ hy,
      mul_zero, mul_zero]

theorem mean_sq_configurationDefect_mul_boundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (e : PositiveOrderedFace k r) :
    mean (fun y =>
      (configurationDefect P A e y *
        configurationBoundaryIndicator P A e y) ^ 2) =
      orderedLocalizedAtomDefectSq
        (positiveFaceLowerLayer P.fine e)
        (positiveFaceLowerLayer P.coarse e)
        e.face
        (P.fine.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face)
        (orderedBoundaryAtomAt
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (orderedFaceTuple e.face A.witness)) := by
  unfold orderedLocalizedAtomDefectSq
  apply congrArg mean
  funext y
  rw [configurationDefect_mul_boundaryIndicator P A e y,
    mul_pow]
  rw [show
    configurationBoundaryIndicator P A e y ^ 2 =
      configurationBoundaryIndicator P A e y by
        exact partitionAtomIndicator_sq _ _ _]
  rfl

theorem orderedBoundaryAtomMass_le_one
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (coarse : OrderedFacePartitionSystem G k j)
    (e : OrderedFace k (j + 1))
    (b : (orderedBoundaryPartition coarse e).parts) :
    orderedBoundaryAtomMass coarse e b ≤ 1 := by
  unfold orderedBoundaryAtomMass
  exact mean_le_of_le_const fun y =>
    partitionAtomIndicator_le_one _ _ y

theorem mean_sq_partialConfigurationWeight_le_one
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r)) :
    mean (fun x : Fin k → G =>
      partialConfigurationWeight A s x ^ 2) ≤ 1 := by
  apply mean_le_of_le_const
  intro x
  have h0 := partialConfigurationWeight_nonneg A s x
  have h1 := partialConfigurationWeight_le_one A s x
  nlinarith

theorem configurationContribution_defect_eq_localized
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s) :
    configurationContribution A s e
        (configurationDefect P A e) =
      mean fun x : Fin k → G =>
        (configurationDefect P A e
            (orderedFaceTuple e.face x) *
          configurationBoundaryIndicator P A e
            (orderedFaceTuple e.face x)) *
        partialConfigurationWeight A (s.erase e) x := by
  unfold configurationContribution
  apply congrArg mean
  funext x
  rw [mul_assoc,
    configurationBoundaryIndicator_mul_remainder
      P A s hclosed e he x]

theorem configurationContribution_defect_sq_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ : 0 ≤ β e.rank) :
    configurationContribution A s e
        (configurationDefect P A e) ^ 2 ≤
      β e.rank := by
  let u : (Fin k → G) → ℝ :=
    fun x =>
      configurationDefect P A e
          (orderedFaceTuple e.face x) *
        configurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x)
  let v : (Fin k → G) → ℝ :=
    partialConfigurationWeight A (s.erase e)
  have hlocal :
      mean (fun x : Fin k → G => u x ^ 2) ≤
        β e.rank := by
    have hgoodLocal :=
      (hgood.atPositiveFace P A α β e).localized_defect
        (positiveFaceLowerLayer P.fine e)
        (positiveFaceLowerLayer P.coarse e)
        e.face
        (P.fine.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face)
        (orderedFaceTuple e.face A.witness)
        (α e.rank) (β e.rank)
    have hmass :
        orderedBoundaryAtomMass
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedBoundaryAtomAt
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedFaceTuple e.face A.witness)) ≤
          1 :=
      orderedBoundaryAtomMass_le_one _ _ _
    calc
      mean (fun x : Fin k → G => u x ^ 2) =
          mean (fun y =>
            (configurationDefect P A e y *
              configurationBoundaryIndicator P A e y) ^ 2) := by
        exact mean_comp_orderedFaceTuple e.face
          (fun y =>
            (configurationDefect P A e y *
              configurationBoundaryIndicator P A e y) ^ 2)
      _ =
          orderedLocalizedAtomDefectSq
            (positiveFaceLowerLayer P.fine e)
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (P.fine.partition e.lowerRank.succ e.face)
            (A.atom e.lowerRank.succ e.face)
            (orderedBoundaryAtomAt
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedFaceTuple e.face A.witness)) :=
        mean_sq_configurationDefect_mul_boundaryIndicator
          P A e
      _ ≤
          β e.rank *
            orderedBoundaryAtomMass
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedBoundaryAtomAt
                (positiveFaceLowerLayer P.coarse e)
                e.face
                (orderedFaceTuple e.face A.witness)) :=
        hgoodLocal
      _ ≤ β e.rank := by
        exact mul_le_of_le_one_right hβ hmass
  have hv0 :
      0 ≤ mean (fun x : Fin k → G => v x ^ 2) :=
    mean_nonneg fun x => sq_nonneg _
  have hv1 :
      mean (fun x : Fin k → G => v x ^ 2) ≤ 1 :=
    mean_sq_partialConfigurationWeight_le_one
      A (s.erase e)
  calc
    configurationContribution A s e
        (configurationDefect P A e) ^ 2 =
        mean (fun x : Fin k → G => u x * v x) ^ 2 := by
      rw [configurationContribution_defect_eq_localized
        P A s hclosed e he]
    _ ≤
        mean (fun x : Fin k → G => u x ^ 2) *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mean_mul_sq_le_product u v
    _ ≤
        β e.rank *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mul_le_mul_of_nonneg_right hlocal hv0
    _ ≤ β e.rank :=
      mul_le_of_le_one_right hβ hv1

theorem abs_configurationContribution_defect_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ0 : 0 ≤ β e.rank)
    (hβδ : β e.rank ≤ δ ^ 2) :
    |configurationContribution A s e
        (configurationDefect P A e)| ≤ δ := by
  have hsquare :
      |configurationContribution A s e
          (configurationDefect P A e)| ^ 2 ≤
        δ ^ 2 := by
    rw [sq_abs]
    exact le_trans
      (configurationContribution_defect_sq_le
        P A α β hgood s hclosed e he hβ0)
      hβδ
  exact
    (sq_le_sq₀
      (abs_nonneg
        (configurationContribution A s e
          (configurationDefect P A e)))
      hδ).mp hsquare

theorem abs_partialConfigurationCount_sub_coarseDensity_mul_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (hβ0 : 0 ≤ β e.rank)
    (hβδ : β e.rank ≤ δ ^ 2) :
    |partialConfigurationCount A s -
        configurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| ≤
      δ + ε e.lowerRank := by
  have hdefect :
      |configurationContribution A s e
        (configurationDefect P A e)| ≤ δ :=
    abs_configurationContribution_defect_le
      P A α β hgood hδ s hclosed e he hβ0 hβδ
  have huniform :
      |configurationContribution A s e
        (configurationUniform P A e)| ≤
          ε e.lowerRank :=
    abs_configurationContribution_uniform_le
      P A ε hregular s e hmax
  rw [partialConfigurationCount_decompose
    P A s e he]
  calc
    |configurationCoarseDensity P A e *
            partialConfigurationCount A (s.erase e) +
          configurationContribution A s e
            (configurationDefect P A e) +
          configurationContribution A s e
            (configurationUniform P A e) -
        configurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| =
        |configurationContribution A s e
            (configurationDefect P A e) +
          configurationContribution A s e
            (configurationUniform P A e)| := by
      congr 1
      ring
    _ ≤
        |configurationContribution A s e
            (configurationDefect P A e)| +
          |configurationContribution A s e
            (configurationUniform P A e)| :=
      abs_add_le _ _
    _ ≤ δ + ε e.lowerRank :=
      add_le_add hdefect huniform

noncomputable def extendedConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (s : Finset (PositiveOrderedFace k r)) : ℝ := by
  classical
  exact
    if IsDownwardClosedPositiveFaces s then
      partialConfigurationCount A s
    else
      ∏ e ∈ s, configurationCoarseDensity P A e

@[simp]
theorem extendedConfigurationCount_empty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine) :
    extendedConfigurationCount P A ∅ = 1 := by
  rw [extendedConfigurationCount,
    ite_eq_left downwardClosed_empty,
    partialConfigurationCount_empty]

theorem extendedConfigurationCount_univ
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine) :
    extendedConfigurationCount P A Finset.univ =
      fullConfigurationCount A := by
  rw [extendedConfigurationCount,
    ite_eq_left downwardClosed_univ]
  rfl

theorem configurationCoarseDensity_lower
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (e : PositiveOrderedFace k r) :
    α e.rank ≤ configurationCoarseDensity P A e :=
  (hgood.atPositiveFace P A α β e).1

theorem extendedConfigurationCount_step
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hε : ∀ j, ε j ≤ η)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ δ ^ 2)
    (s : Finset (PositiveOrderedFace k r))
    (hs : s.Nonempty) :
    ∃ e ∈ s,
      |extendedConfigurationCount P A s -
          configurationCoarseDensity P A e *
            extendedConfigurationCount P A (s.erase e)| ≤
        η + δ := by
  classical
  by_cases hclosed : IsDownwardClosedPositiveFaces s
  · obtain ⟨e, he, hmax⟩ :=
      exists_maxRank_mem s hs
    have hclosedErase :
        IsDownwardClosedPositiveFaces (s.erase e) :=
      hclosed.erase_maxRank he hmax
    refine ⟨e, he, ?_⟩
    rw [extendedConfigurationCount,
      ite_eq_left hclosed,
      extendedConfigurationCount,
      ite_eq_left hclosedErase]
    have hrec :=
      abs_partialConfigurationCount_sub_coarseDensity_mul_le
        P A α β hgood ε hregular hδ
        s hclosed e he
        (fun f hf => hmax f (Finset.mem_of_mem_erase hf))
        (hβ0 e.rank) (hβδ e.rank)
    have heps := hε e.lowerRank
    linarith
  · unfold IsDownwardClosedPositiveFaces at hclosed
    push Not at hclosed
    obtain ⟨f, hf, hpos, i, hboundary⟩ := hclosed
    by_cases hrest : s.erase f = ∅
    · have hsEq : s = {f} := by
        rcases (Finset.erase_eq_empty_iff s f).mp hrest with
          hsEmpty | hsSingleton
        · exact (hs.ne_empty hsEmpty).elim
        · exact hsSingleton
      refine ⟨f, hf, ?_⟩
      have hcountS :
          extendedConfigurationCount P A s =
            configurationCoarseDensity P A f := by
        rw [extendedConfigurationCount, ite_eq_right]
        · simp [hsEq]
        · intro h
          exact hboundary (h f hf hpos i)
      have hcountErase :
          extendedConfigurationCount P A (s.erase f) = 1 := by
        rw [hrest, extendedConfigurationCount_empty]
      rw [hcountS, hcountErase, mul_one, sub_self, abs_zero]
      exact add_nonneg hη hδ
    · obtain ⟨e, heRest⟩ :
          (s.erase f).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hrest
      have heS : e ∈ s :=
        Finset.mem_of_mem_erase heRest
      have hef : e ≠ f :=
        (Finset.mem_erase.mp heRest).1
      have hfEraseE : f ∈ s.erase e :=
        Finset.mem_erase.mpr ⟨hef.symm, hf⟩
      have hclosedErase :
          ¬IsDownwardClosedPositiveFaces (s.erase e) := by
        intro h
        have hb := h f hfEraseE hpos i
        exact hboundary (Finset.mem_of_mem_erase hb)
      refine ⟨e, heS, ?_⟩
      have hcountS :
          extendedConfigurationCount P A s =
            ∏ g ∈ s,
              configurationCoarseDensity P A g := by
        rw [extendedConfigurationCount, ite_eq_right]
        intro h
        exact hboundary (h f hf hpos i)
      have hcountErase :
          extendedConfigurationCount P A (s.erase e) =
            ∏ g ∈ s.erase e,
              configurationCoarseDensity P A g := by
        rw [extendedConfigurationCount,
          ite_eq_right hclosedErase]
      rw [hcountS, hcountErase]
      have hprod :
          configurationCoarseDensity P A e *
              (∏ g ∈ s.erase e,
                configurationCoarseDensity P A g) =
            ∏ g ∈ s,
              configurationCoarseDensity P A g :=
        Finset.mul_prod_erase s
          (configurationCoarseDensity P A) heS
      rw [hprod, sub_self, abs_zero]
      exact add_nonneg hη hδ

theorem fullConfigurationCount_lower_bound
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    {ρ η δ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hα : ∀ n, ρ ≤ α n)
    (hε : ∀ j, ε j ≤ η)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ δ ^ 2) :
    ρ ^ Fintype.card (PositiveOrderedFace k r) -
        (Fintype.card (PositiveOrderedFace k r) : ℝ) *
          (η + δ) ≤
      fullConfigurationCount A := by
  let count :
      Finset (PositiveOrderedFace k r) → ℝ :=
    extendedConfigurationCount P A
  let p : PositiveOrderedFace k r → ℝ :=
    configurationCoarseDensity P A
  have hempty : count ∅ = 1 :=
    extendedConfigurationCount_empty P A
  have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := by
    intro e
    exact
      ⟨configurationCoarseDensity_nonneg P A e,
        configurationCoarseDensity_le_one P A e⟩
  have hpLower : ∀ e, ρ ≤ p e := by
    intro e
    exact le_trans
      (hα e.rank)
      (configurationCoarseDensity_lower
        P A α β hgood e)
  have hstep :
      ∀ s : Finset (PositiveOrderedFace k r), s.Nonempty →
        ∃ e ∈ s,
          |count s - p e * count (s.erase e)| ≤
            η + δ := by
    intro s hs
    exact extendedConfigurationCount_step
      P A α β hgood ε hregular
      hη hδ hε hβ0 hβδ s hs
  have hbound :=
    pow_sub_card_mul_le_finiteCount
      count p hρ (add_nonneg hη hδ)
      hempty hp hpLower hstep
      (Finset.univ :
        Finset (PositiveOrderedFace k r))
  rw [show count
      (Finset.univ :
        Finset (PositiveOrderedFace k r)) =
        fullConfigurationCount A by
      exact extendedConfigurationCount_univ P A] at hbound
  simpa using hbound

theorem fullConfigurationCount_pos
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.fine)
    (α β : ℕ → ℝ)
    (hgood : A.IsGood P.fine P.coarse α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    {ρ η δ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hα : ∀ n, ρ ≤ α n)
    (hε : ∀ j, ε j ≤ η)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ δ ^ 2)
    (hsmall :
      (Fintype.card (PositiveOrderedFace k r) : ℝ) *
          (η + δ) <
        ρ ^ Fintype.card (PositiveOrderedFace k r)) :
    0 < fullConfigurationCount A := by
  let count :
      Finset (PositiveOrderedFace k r) → ℝ :=
    extendedConfigurationCount P A
  let p : PositiveOrderedFace k r → ℝ :=
    configurationCoarseDensity P A
  have hempty : count ∅ = 1 :=
    extendedConfigurationCount_empty P A
  have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := by
    intro e
    exact
      ⟨configurationCoarseDensity_nonneg P A e,
        configurationCoarseDensity_le_one P A e⟩
  have hpLower : ∀ e, ρ ≤ p e := by
    intro e
    exact le_trans
      (hα e.rank)
      (configurationCoarseDensity_lower
        P A α β hgood e)
  have hstep :
      ∀ s : Finset (PositiveOrderedFace k r), s.Nonempty →
        ∃ e ∈ s,
          |count s - p e * count (s.erase e)| ≤
            η + δ := by
    intro s hs
    exact extendedConfigurationCount_step
      P A α β hgood ε hregular
      hη hδ hε hβ0 hβδ s hs
  have hpositive :=
    finiteCount_pos_of_card_mul_lt_pow
      count p hρ (add_nonneg hη hδ)
      hempty hp hpLower hstep
      (Finset.univ :
        Finset (PositiveOrderedFace k r))
      (by simpa using hsmall)
  rw [show count
      (Finset.univ :
        Finset (PositiveOrderedFace k r)) =
        fullConfigurationCount A by
      exact extendedConfigurationCount_univ P A] at hpositive
  exact hpositive

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.ConfigurationWeightedDefect
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def OrderedCoarseFineComplex.coarseDiagonal
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    OrderedCoarseFineComplex G k r where
  coarse := P.coarse
  fine := P.coarse
  refines := OrderedPartitionComplex.Refines.refl P.coarse

noncomputable def mixedConfigurationCoarseDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) : ℝ :=
  orderedBoundaryStructured
    (positiveFaceLowerLayer P.coarse e)
    e.face
    (partitionAtomIndicator
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face))
    (orderedFaceTuple e.face A.witness)

noncomputable def mixedConfigurationFineDensity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  orderedBoundaryStructured
    (positiveFaceLowerLayer P.fine e)
    e.face
    (partitionAtomIndicator
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face))
    y

noncomputable def mixedConfigurationDefect
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  mixedConfigurationFineDensity P A e y -
    mixedConfigurationCoarseDensity P A e

noncomputable def mixedConfigurationUniform
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  configurationFaceWeight A e y -
    mixedConfigurationFineDensity P A e y

noncomputable def mixedConfigurationBoundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  partitionAtomIndicator
    (orderedBoundaryPartition
      (positiveFaceLowerLayer P.coarse e) e.face)
    (orderedBoundaryAtomAt
      (positiveFaceLowerLayer P.coarse e) e.face
      (orderedFaceTuple e.face A.witness))
    y

theorem mixedConfigurationCoarseDensity_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) :
    0 ≤ mixedConfigurationCoarseDensity P A e := by
  exact conditionalMean_nonneg _
    (partitionAtomIndicator_nonneg _ _) _

theorem mixedConfigurationCoarseDensity_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) :
    mixedConfigurationCoarseDensity P A e ≤ 1 := by
  exact conditionalMean_le_one _
    (partitionAtomIndicator_le_one _ _) _

theorem mixedConfigurationBoundaryIndicator_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    0 ≤ mixedConfigurationBoundaryIndicator P A e y :=
  partitionAtomIndicator_nonneg _ _ _

theorem mixedConfigurationBoundaryIndicator_le_one
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    mixedConfigurationBoundaryIndicator P A e y ≤ 1 :=
  partitionAtomIndicator_le_one _ _ _

theorem mixedConfigurationFaceWeight_decompose
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationFaceWeight A e y =
      mixedConfigurationCoarseDensity P A e +
        mixedConfigurationDefect P A e y +
        mixedConfigurationUniform P A e y := by
  unfold mixedConfigurationDefect mixedConfigurationUniform
  ring

theorem coarse_boundary_mem_of_coarse_configuration_weight_ne_zero
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (hpos : 0 < e.lowerRank.1)
    (i : Fin (e.lowerRank.1 + 1))
    (x : Fin k → G)
    (hweight :
      configurationFaceWeight A (e.boundary hpos i)
          (orderedFaceTuple (e.boundary hpos i).face x) ≠
        0) :
    eraseBoundaryCoordinate i (orderedFaceTuple e.face x) ∈
      (positiveFaceLowerLayer P.coarse e
        (eraseBoundaryFace e.face i)).part
        (eraseBoundaryCoordinate i
          (orderedFaceTuple e.face A.witness)) := by
  exact
    coarse_boundary_mem_of_boundary_weight_ne_zero
      P.coarseDiagonal A e hpos i x hweight

theorem mixedConfigurationBoundaryIndicator_mul_remainder
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (x : Fin k → G) :
    mixedConfigurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x) *
        partialConfigurationWeight A (s.erase e) x =
      partialConfigurationWeight A (s.erase e) x := by
  simpa [mixedConfigurationBoundaryIndicator,
    configurationBoundaryIndicator,
    OrderedCoarseFineComplex.coarseDiagonal] using
    (configurationBoundaryIndicator_mul_remainder
      P.coarseDiagonal A s hclosed e he x)

theorem partialConfigurationCount_mixed_decompose
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r) (he : e ∈ s) :
    partialConfigurationCount A s =
      mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e) +
        configurationContribution A s e
          (mixedConfigurationDefect P A e) +
        configurationContribution A s e
          (mixedConfigurationUniform P A e) := by
  rw [partialConfigurationCount, partialConfigurationCount]
  have hpoint :
      partialConfigurationWeight A s =
        fun x =>
          mixedConfigurationCoarseDensity P A e *
              partialConfigurationWeight A (s.erase e) x +
            mixedConfigurationDefect P A e
                (orderedFaceTuple e.face x) *
              partialConfigurationWeight A (s.erase e) x +
            mixedConfigurationUniform P A e
                (orderedFaceTuple e.face x) *
              partialConfigurationWeight A (s.erase e) x := by
    funext x
    rw [partialConfigurationWeight_eq_face_mul_erase
      A s e he x,
      mixedConfigurationFaceWeight_decompose P A e]
    ring
  rw [hpoint, mean_add, mean_add, mean_smul]
  rfl

def IsFullyMixedPreliminaryOrderedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (τ : OrderedRegularityTolerance r) : Prop :=
  ∀ j : Fin r,
    IsPreliminaryOrderedRegular
      (P.fine.partition j.castSucc)
      (P.coarse.partition j.succ)
      (τ j)

theorem ClosedOrderedAtomConfiguration.IsMixedGood.atPositiveFace
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (e : PositiveOrderedFace k r) :
    OrderedAtomIsGoodAtBoundary
      (positiveFaceLowerLayer P.fine e)
      (positiveFaceLowerLayer P.coarse e)
      e.face
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
      (orderedFaceTuple e.face A.witness)
      (α e.rank) (β e.rank) := by
  rcases e with ⟨⟨j, hj⟩, e⟩
  exact hgood j hj e

theorem mixedConfigurationFace_isFaceCutRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (e : PositiveOrderedFace k r) :
    (⟨orderedBoundaryPartition
        (positiveFaceLowerLayer P.fine e) e.face⟩ :
      FaceRegularityState
        (Fin (e.lowerRank.1 + 1) → G)).IsFaceCutRegular
      (partitionAtomIndicator
        (P.coarse.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face))
      (τ e.lowerRank) := by
  rw [positiveFaceLowerLayer]
  exact
    (hregular e.lowerRank).toBounded
      e.face
      (A.atom e.lowerRank.succ e.face)

theorem mixedConfigurationContribution_uniform_eq_mean_faceCutCorrelation
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (a : G) :
    configurationContribution A s e
        (mixedConfigurationUniform P A e) =
      mean fun z : OrderedFaceComplement e.face → G =>
        (⟨orderedBoundaryPartition
            (positiveFaceLowerLayer P.fine e) e.face⟩ :
          FaceRegularityState
            (Fin (e.lowerRank.1 + 1) → G)).faceCutCorrelation
          (partitionAtomIndicator
            (P.coarse.partition e.lowerRank.succ e.face)
            (A.atom e.lowerRank.succ e.face))
          (configurationRemainderCutTest
            A s e hmax a z) := by
  unfold configurationContribution
  rw [mean_splitOrderedFace e.face, mean₂_comm]
  unfold mean₂
  apply congrArg mean
  funext z
  unfold FaceRegularityState.faceCutCorrelation
  apply congrArg mean
  funext y
  rw [cutTestProduct_configurationRemainderCutTest
    A s e hmax a y z]
  simp only [orderedFaceTuple_splitOrderedFaceEquiv_symm]
  rfl

theorem abs_mixedConfigurationContribution_uniform_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank) :
    |configurationContribution A s e
        (mixedConfigurationUniform P A e)| ≤
      τ e.lowerRank := by
  rw [
    mixedConfigurationContribution_uniform_eq_mean_faceCutCorrelation
      P A s e hmax (Classical.choice inferInstance)]
  let S :
      FaceRegularityState
        (Fin (e.lowerRank.1 + 1) → G) :=
    ⟨orderedBoundaryPartition
      (positiveFaceLowerLayer P.fine e) e.face⟩
  let f :
      (Fin (e.lowerRank.1 + 1) → G) → ℝ :=
    partitionAtomIndicator
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
  calc
    |mean fun z : OrderedFaceComplement e.face → G =>
        S.faceCutCorrelation f
          (configurationRemainderCutTest A s e hmax
            (Classical.choice inferInstance) z)| ≤
        mean fun z : OrderedFaceComplement e.face → G =>
          |S.faceCutCorrelation f
            (configurationRemainderCutTest A s e hmax
              (Classical.choice inferInstance) z)| :=
      Finset.abs_expect_le Finset.univ _
    _ ≤
        mean fun _z : OrderedFaceComplement e.face → G =>
          τ e.lowerRank := by
      apply mean_mono
      intro z
      exact
        mixedConfigurationFace_isFaceCutRegular
          P A τ hregular e
          (configurationRemainderCutTest A s e hmax
            (Classical.choice inferInstance) z)
          (configurationRemainderCutTest_bounded
            A s e hmax (Classical.choice inferInstance) z)
    _ = τ e.lowerRank := mean_const _

theorem isFullyMixedPreliminaryOrderedRegular_of_fine
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (M : Fin r → ℕ)
    (hε : ∀ j, 0 ≤ ε j)
    (hcomplexity :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M j) :
    IsFullyMixedPreliminaryOrderedRegular P
      (fun j => (M j : ℝ) * ε j) := by
  intro j
  exact P.preliminaryRegular_coarseUpper
    ε hregular j (M j) (hε j) (hcomplexity j)

theorem abs_mixedConfigurationContribution_uniform_le_of_fine
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (M : Fin r → ℕ)
    (hε : ∀ j, 0 ≤ ε j)
    (hcomplexity :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M j)
    (s : Finset (PositiveOrderedFace k r))
    (e : PositiveOrderedFace k r)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank) :
    |configurationContribution A s e
        (mixedConfigurationUniform P A e)| ≤
      (M e.lowerRank : ℝ) * ε e.lowerRank := by
  exact
    abs_mixedConfigurationContribution_uniform_le
      P A (fun j => (M j : ℝ) * ε j)
      (isFullyMixedPreliminaryOrderedRegular_of_fine
        P ε hregular M hε hcomplexity)
      s e hmax

theorem mixedConfigurationDefect_mul_boundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    mixedConfigurationDefect P A e y *
        mixedConfigurationBoundaryIndicator P A e y =
      orderedAtomBoundaryDefect
          (positiveFaceLowerLayer P.fine e)
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (P.coarse.partition e.lowerRank.succ e.face)
          (A.atom e.lowerRank.succ e.face) y *
        mixedConfigurationBoundaryIndicator P A e y := by
  let Q :=
    orderedBoundaryPartition
      (positiveFaceLowerLayer P.coarse e) e.face
  let b : Q.parts :=
    orderedBoundaryAtomAt
      (positiveFaceLowerLayer P.coarse e) e.face
      (orderedFaceTuple e.face A.witness)
  let f :
      (Fin (e.lowerRank.1 + 1) → G) → ℝ :=
    partitionAtomIndicator
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
  by_cases hy : y ∈ b.1
  · have hcoarse :
        conditionalMean Q f y =
          conditionalMean Q f
            (orderedFaceTuple e.face A.witness) := by
      exact conditionalMean_eq_of_mem_part Q f hy
    rw [mixedConfigurationBoundaryIndicator,
      partitionAtomIndicator_of_mem _ _ hy,
      mul_one, mul_one]
    change
      conditionalMean
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.fine e) e.face)
            f y -
          conditionalMean Q f
            (orderedFaceTuple e.face A.witness) =
        conditionalMean
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.fine e) e.face)
            f y -
          conditionalMean Q f y
    rw [hcoarse]
  · rw [mixedConfigurationBoundaryIndicator,
      partitionAtomIndicator_of_not_mem _ _ hy,
      mul_zero, mul_zero]

theorem mean_sq_mixedConfigurationDefect_mul_boundaryIndicator
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) :
    mean (fun y =>
      (mixedConfigurationDefect P A e y *
        mixedConfigurationBoundaryIndicator P A e y) ^ 2) =
      orderedLocalizedAtomDefectSq
        (positiveFaceLowerLayer P.fine e)
        (positiveFaceLowerLayer P.coarse e)
        e.face
        (P.coarse.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face)
        (orderedBoundaryAtomAt
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (orderedFaceTuple e.face A.witness)) := by
  unfold orderedLocalizedAtomDefectSq
  apply congrArg mean
  funext y
  rw [mixedConfigurationDefect_mul_boundaryIndicator P A e y,
    mul_pow]
  rw [show
    mixedConfigurationBoundaryIndicator P A e y ^ 2 =
      mixedConfigurationBoundaryIndicator P A e y by
        exact partitionAtomIndicator_sq _ _ _]
  rfl

theorem mixedConfigurationContribution_defect_eq_localized
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s) :
    configurationContribution A s e
        (mixedConfigurationDefect P A e) =
      mean fun x : Fin k → G =>
        (mixedConfigurationDefect P A e
            (orderedFaceTuple e.face x) *
          mixedConfigurationBoundaryIndicator P A e
            (orderedFaceTuple e.face x)) *
        partialConfigurationWeight A (s.erase e) x := by
  unfold configurationContribution
  apply congrArg mean
  funext x
  rw [mul_assoc,
    mixedConfigurationBoundaryIndicator_mul_remainder
      P A s hclosed e he x]

theorem mixedConfigurationContribution_defect_sq_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ : 0 ≤ β e.rank) :
    configurationContribution A s e
        (mixedConfigurationDefect P A e) ^ 2 ≤
      β e.rank := by
  let u : (Fin k → G) → ℝ :=
    fun x =>
      mixedConfigurationDefect P A e
          (orderedFaceTuple e.face x) *
        mixedConfigurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x)
  let v : (Fin k → G) → ℝ :=
    partialConfigurationWeight A (s.erase e)
  have hlocal :
      mean (fun x : Fin k → G => u x ^ 2) ≤
        β e.rank := by
    have hgoodLocal :=
      (hgood.atPositiveFace P A α β e).localized_defect
        (positiveFaceLowerLayer P.fine e)
        (positiveFaceLowerLayer P.coarse e)
        e.face
        (P.coarse.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face)
        (orderedFaceTuple e.face A.witness)
        (α e.rank) (β e.rank)
    have hmass :
        orderedBoundaryAtomMass
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedBoundaryAtomAt
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedFaceTuple e.face A.witness)) ≤
          1 :=
      orderedBoundaryAtomMass_le_one _ _ _
    calc
      mean (fun x : Fin k → G => u x ^ 2) =
          mean (fun y =>
            (mixedConfigurationDefect P A e y *
              mixedConfigurationBoundaryIndicator P A e y) ^ 2) := by
        exact mean_comp_orderedFaceTuple e.face
          (fun y =>
            (mixedConfigurationDefect P A e y *
              mixedConfigurationBoundaryIndicator P A e y) ^ 2)
      _ =
          orderedLocalizedAtomDefectSq
            (positiveFaceLowerLayer P.fine e)
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (P.coarse.partition e.lowerRank.succ e.face)
            (A.atom e.lowerRank.succ e.face)
            (orderedBoundaryAtomAt
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedFaceTuple e.face A.witness)) :=
        mean_sq_mixedConfigurationDefect_mul_boundaryIndicator
          P A e
      _ ≤
          β e.rank *
            orderedBoundaryAtomMass
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedBoundaryAtomAt
                (positiveFaceLowerLayer P.coarse e)
                e.face
                (orderedFaceTuple e.face A.witness)) :=
        hgoodLocal
      _ ≤ β e.rank := by
        exact mul_le_of_le_one_right hβ hmass
  have hv0 :
      0 ≤ mean (fun x : Fin k → G => v x ^ 2) :=
    mean_nonneg fun x => sq_nonneg _
  have hv1 :
      mean (fun x : Fin k → G => v x ^ 2) ≤ 1 :=
    mean_sq_partialConfigurationWeight_le_one
      A (s.erase e)
  calc
    configurationContribution A s e
        (mixedConfigurationDefect P A e) ^ 2 =
        mean (fun x : Fin k → G => u x * v x) ^ 2 := by
      rw [mixedConfigurationContribution_defect_eq_localized
        P A s hclosed e he]
    _ ≤
        mean (fun x : Fin k → G => u x ^ 2) *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mean_mul_sq_le_product u v
    _ ≤
        β e.rank *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mul_le_mul_of_nonneg_right hlocal hv0
    _ ≤ β e.rank :=
      mul_le_of_le_one_right hβ hv1

theorem abs_mixedConfigurationContribution_defect_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ0 : 0 ≤ β e.rank)
    (hβδ : β e.rank ≤ δ ^ 2) :
    |configurationContribution A s e
        (mixedConfigurationDefect P A e)| ≤ δ := by
  have hsquare :
      |configurationContribution A s e
          (mixedConfigurationDefect P A e)| ^ 2 ≤
        δ ^ 2 := by
    rw [sq_abs]
    exact le_trans
      (mixedConfigurationContribution_defect_sq_le
        P A α β hgood s hclosed e he hβ0)
      hβδ
  exact
    (sq_le_sq₀
      (abs_nonneg
        (configurationContribution A s e
          (mixedConfigurationDefect P A e)))
      hδ).mp hsquare

theorem abs_partialConfigurationCount_sub_mixedDensity_mul_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (hβ0 : 0 ≤ β e.rank)
    (hβδ : β e.rank ≤ δ ^ 2) :
    |partialConfigurationCount A s -
        mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| ≤
      δ + τ e.lowerRank := by
  have hdefect :
      |configurationContribution A s e
        (mixedConfigurationDefect P A e)| ≤ δ :=
    abs_mixedConfigurationContribution_defect_le
      P A α β hgood hδ s hclosed e he hβ0 hβδ
  have huniform :
      |configurationContribution A s e
        (mixedConfigurationUniform P A e)| ≤
          τ e.lowerRank :=
    abs_mixedConfigurationContribution_uniform_le
      P A τ hregular s e hmax
  rw [partialConfigurationCount_mixed_decompose
    P A s e he]
  calc
    |mixedConfigurationCoarseDensity P A e *
            partialConfigurationCount A (s.erase e) +
          configurationContribution A s e
            (mixedConfigurationDefect P A e) +
          configurationContribution A s e
            (mixedConfigurationUniform P A e) -
        mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| =
        |configurationContribution A s e
            (mixedConfigurationDefect P A e) +
          configurationContribution A s e
            (mixedConfigurationUniform P A e)| := by
      congr 1
      ring
    _ ≤
        |configurationContribution A s e
            (mixedConfigurationDefect P A e)| +
          |configurationContribution A s e
            (mixedConfigurationUniform P A e)| :=
      abs_add_le _ _
    _ ≤ δ + τ e.lowerRank :=
      add_le_add hdefect huniform

theorem abs_partialConfigurationCount_sub_mixedDensity_mul_le_of_fine
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (M : Fin r → ℕ)
    (hε : ∀ j, 0 ≤ ε j)
    (hcomplexity :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M j)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (hβ0 : 0 ≤ β e.rank)
    (hβδ : β e.rank ≤ δ ^ 2) :
    |partialConfigurationCount A s -
        mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| ≤
      δ + (M e.lowerRank : ℝ) * ε e.lowerRank := by
  exact
    abs_partialConfigurationCount_sub_mixedDensity_mul_le
      P A α β hgood
      (fun j => (M j : ℝ) * ε j)
      (isFullyMixedPreliminaryOrderedRegular_of_fine
        P ε hregular M hε hcomplexity)
      hδ s hclosed e he hmax hβ0 hβδ

noncomputable def mixedExtendedConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (s : Finset (PositiveOrderedFace k r)) : ℝ := by
  classical
  exact
    if IsDownwardClosedPositiveFaces s then
      partialConfigurationCount A s
    else
      ∏ e ∈ s, mixedConfigurationCoarseDensity P A e

@[simp]
theorem mixedExtendedConfigurationCount_empty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse) :
    mixedExtendedConfigurationCount P A ∅ = 1 := by
  rw [mixedExtendedConfigurationCount,
    ite_eq_left downwardClosed_empty,
    partialConfigurationCount_empty]

theorem mixedExtendedConfigurationCount_univ
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse) :
    mixedExtendedConfigurationCount P A Finset.univ =
      fullConfigurationCount A := by
  rw [mixedExtendedConfigurationCount,
    ite_eq_left downwardClosed_univ]
  rfl

theorem mixedConfigurationCoarseDensity_lower
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (e : PositiveOrderedFace k r) :
    α e.rank ≤ mixedConfigurationCoarseDensity P A e :=
  (hgood.atPositiveFace P A α β e).1

theorem mixedExtendedConfigurationCount_step_rankwise
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (δ : ℕ → ℝ)
    (hτ : ∀ j, 0 ≤ τ j)
    (hδ : ∀ n, 0 ≤ δ n)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ (δ n) ^ 2)
    (s : Finset (PositiveOrderedFace k r))
    (hs : s.Nonempty) :
    ∃ e ∈ s,
      |mixedExtendedConfigurationCount P A s -
          mixedConfigurationCoarseDensity P A e *
            mixedExtendedConfigurationCount P A (s.erase e)| ≤
        δ e.rank + τ e.lowerRank := by
  classical
  by_cases hclosed : IsDownwardClosedPositiveFaces s
  · obtain ⟨e, he, hmax⟩ :=
      exists_maxRank_mem s hs
    have hclosedErase :
        IsDownwardClosedPositiveFaces (s.erase e) :=
      hclosed.erase_maxRank he hmax
    refine ⟨e, he, ?_⟩
    rw [mixedExtendedConfigurationCount,
      ite_eq_left hclosed,
      mixedExtendedConfigurationCount,
      ite_eq_left hclosedErase]
    exact
      abs_partialConfigurationCount_sub_mixedDensity_mul_le
        P A α β hgood τ hregular (hδ e.rank)
        s hclosed e he
        (fun f hf => hmax f (Finset.mem_of_mem_erase hf))
        (hβ0 e.rank) (hβδ e.rank)
  · unfold IsDownwardClosedPositiveFaces at hclosed
    push Not at hclosed
    obtain ⟨f, hf, hpos, i, hboundary⟩ := hclosed
    by_cases hrest : s.erase f = ∅
    · have hsEq : s = {f} := by
        rcases (Finset.erase_eq_empty_iff s f).mp hrest with
          hsEmpty | hsSingleton
        · exact (hs.ne_empty hsEmpty).elim
        · exact hsSingleton
      refine ⟨f, hf, ?_⟩
      have hcountS :
          mixedExtendedConfigurationCount P A s =
            mixedConfigurationCoarseDensity P A f := by
        rw [mixedExtendedConfigurationCount, ite_eq_right]
        · simp [hsEq]
        · intro h
          exact hboundary (h f hf hpos i)
      have hcountErase :
          mixedExtendedConfigurationCount P A (s.erase f) = 1 := by
        rw [hrest, mixedExtendedConfigurationCount_empty]
      rw [hcountS, hcountErase, mul_one, sub_self, abs_zero]
      exact add_nonneg (hδ f.rank) (hτ f.lowerRank)
    · obtain ⟨e, heRest⟩ :
          (s.erase f).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hrest
      have heS : e ∈ s :=
        Finset.mem_of_mem_erase heRest
      have hef : e ≠ f :=
        (Finset.mem_erase.mp heRest).1
      have hfEraseE : f ∈ s.erase e :=
        Finset.mem_erase.mpr ⟨hef.symm, hf⟩
      have hclosedErase :
          ¬IsDownwardClosedPositiveFaces (s.erase e) := by
        intro h
        have hb := h f hfEraseE hpos i
        exact hboundary (Finset.mem_of_mem_erase hb)
      refine ⟨e, heS, ?_⟩
      have hcountS :
          mixedExtendedConfigurationCount P A s =
            ∏ g ∈ s,
              mixedConfigurationCoarseDensity P A g := by
        rw [mixedExtendedConfigurationCount, ite_eq_right]
        intro h
        exact hboundary (h f hf hpos i)
      have hcountErase :
          mixedExtendedConfigurationCount P A (s.erase e) =
            ∏ g ∈ s.erase e,
              mixedConfigurationCoarseDensity P A g := by
        rw [mixedExtendedConfigurationCount,
          ite_eq_right hclosedErase]
      rw [hcountS, hcountErase]
      have hprod :
          mixedConfigurationCoarseDensity P A e *
              (∏ g ∈ s.erase e,
                mixedConfigurationCoarseDensity P A g) =
            ∏ g ∈ s,
              mixedConfigurationCoarseDensity P A g :=
        Finset.mul_prod_erase s
          (mixedConfigurationCoarseDensity P A) heS
      rw [hprod, sub_self, abs_zero]
      exact add_nonneg (hδ e.rank) (hτ e.lowerRank)

theorem mixedFullConfigurationCount_lower_bound_rankwise
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (δ : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ α n)
    (hτ : ∀ j, 0 ≤ τ j)
    (hδ : ∀ n, 0 ≤ δ n)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ (δ n) ^ 2) :
    (∏ e : PositiveOrderedFace k r, α e.rank) -
        (∑ e : PositiveOrderedFace k r,
          (δ e.rank + τ e.lowerRank)) ≤
      fullConfigurationCount A := by
  let count :
      Finset (PositiveOrderedFace k r) → ℝ :=
    mixedExtendedConfigurationCount P A
  let p : PositiveOrderedFace k r → ℝ :=
    mixedConfigurationCoarseDensity P A
  let error : PositiveOrderedFace k r → ℝ :=
    fun e => δ e.rank + τ e.lowerRank
  have hempty : count ∅ = 1 :=
    mixedExtendedConfigurationCount_empty P A
  have hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1 := by
    intro e
    exact
      ⟨mixedConfigurationCoarseDensity_nonneg P A e,
        mixedConfigurationCoarseDensity_le_one P A e⟩
  have hpLower : ∀ e, α e.rank ≤ p e := by
    intro e
    exact mixedConfigurationCoarseDensity_lower
      P A α β hgood e
  have herror : ∀ e, 0 ≤ error e := by
    intro e
    exact add_nonneg (hδ e.rank) (hτ e.lowerRank)
  have hstep :
      ∀ s : Finset (PositiveOrderedFace k r), s.Nonempty →
        ∃ e ∈ s,
          |count s - p e * count (s.erase e)| ≤ error e := by
    intro s hs
    exact
      mixedExtendedConfigurationCount_step_rankwise
        P A α β hgood τ hregular δ hτ hδ hβ0 hβδ s hs
  have hbound :=
    finiteCount_prod_sub_sum_error_le
      count p error herror hempty hp hstep
      (Finset.univ :
        Finset (PositiveOrderedFace k r))
  have hproduct :
      (∏ e : PositiveOrderedFace k r, α e.rank) ≤
        ∏ e : PositiveOrderedFace k r, p e := by
    apply Finset.prod_le_prod₀
    · intro e _he
      exact hα e.rank
    · intro e _he
      exact hpLower e
  have hcountUniv :
      count
          (Finset.univ :
            Finset (PositiveOrderedFace k r)) =
        fullConfigurationCount A :=
    mixedExtendedConfigurationCount_univ P A
  rw [hcountUniv] at hbound
  calc
    (∏ e : PositiveOrderedFace k r, α e.rank) -
          (∑ e : PositiveOrderedFace k r,
            (δ e.rank + τ e.lowerRank)) ≤
        (∏ e : PositiveOrderedFace k r, p e) -
          (∑ e : PositiveOrderedFace k r, error e) := by
      exact sub_le_sub hproduct (le_refl _)
    _ ≤ fullConfigurationCount A := by
      simpa [p, error] using hbound

theorem mixedFullConfigurationCount_pos_rankwise
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (δ : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ α n)
    (hτ : ∀ j, 0 ≤ τ j)
    (hδ : ∀ n, 0 ≤ δ n)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ (δ n) ^ 2)
    (hsmall :
      (∑ e : PositiveOrderedFace k r,
          (δ e.rank + τ e.lowerRank)) <
        ∏ e : PositiveOrderedFace k r, α e.rank) :
    0 < fullConfigurationCount A := by
  have hlower :=
    mixedFullConfigurationCount_lower_bound_rankwise
      P A α β hgood τ hregular δ
      hα hτ hδ hβ0 hβδ
  linarith

theorem mixedFullConfigurationCount_lower_bound_of_fine
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (M : Fin r → ℕ)
    (hcomplexity :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M j)
    (δ : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ α n)
    (hε : ∀ j, 0 ≤ ε j)
    (hδ : ∀ n, 0 ≤ δ n)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ (δ n) ^ 2) :
    (∏ e : PositiveOrderedFace k r, α e.rank) -
        (∑ e : PositiveOrderedFace k r,
          (δ e.rank +
            (M e.lowerRank : ℝ) * ε e.lowerRank)) ≤
      fullConfigurationCount A := by
  apply
    mixedFullConfigurationCount_lower_bound_rankwise
      P A α β hgood
      (fun j => (M j : ℝ) * ε j)
      (isFullyMixedPreliminaryOrderedRegular_of_fine
        P ε hregular M hε hcomplexity)
      δ hα
  · intro j
    exact mul_nonneg (Nat.cast_nonneg _) (hε j)
  · exact hδ
  · exact hβ0
  · exact hβδ

theorem mixedFullConfigurationCount_pos_of_fine
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (ε : OrderedRegularityTolerance r)
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    (M : Fin r → ℕ)
    (hcomplexity :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (P.fine.partition j.succ e) ≤ M j)
    (δ : ℕ → ℝ)
    (hα : ∀ n, 0 ≤ α n)
    (hε : ∀ j, 0 ≤ ε j)
    (hδ : ∀ n, 0 ≤ δ n)
    (hβ0 : ∀ n, 0 ≤ β n)
    (hβδ : ∀ n, β n ≤ (δ n) ^ 2)
    (hsmall :
      (∑ e : PositiveOrderedFace k r,
          (δ e.rank +
            (M e.lowerRank : ℝ) * ε e.lowerRank)) <
        ∏ e : PositiveOrderedFace k r, α e.rank) :
    0 < fullConfigurationCount A := by
  have hlower :=
    mixedFullConfigurationCount_lower_bound_of_fine
      P A α β hgood ε hregular M hcomplexity δ
      hα hε hδ hβ0 hβδ
  linarith

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

theorem configurationFaceWeight_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G) :
    configurationFaceWeight A e y ^ 2 =
      configurationFaceWeight A e y := by
  exact partitionAtomIndicator_sq _ _ _

theorem partialConfigurationWeight_sq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r))
    (x : Fin k → G) :
    partialConfigurationWeight A s x ^ 2 =
      partialConfigurationWeight A s x := by
  classical
  unfold partialConfigurationWeight
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro e he
  exact configurationFaceWeight_sq A e _

theorem mean_sq_partialConfigurationWeight_eq_count
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r)) :
    mean (fun x : Fin k → G =>
      partialConfigurationWeight A s x ^ 2) =
      partialConfigurationCount A s := by
  unfold partialConfigurationCount
  apply congrArg mean
  funext x
  exact partialConfigurationWeight_sq A s x

theorem partialConfigurationCount_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {C : OrderedPartitionComplex G k r}
    (A : ClosedOrderedAtomConfiguration G k r C)
    (s : Finset (PositiveOrderedFace k r)) :
    0 ≤ partialConfigurationCount A s := by
  unfold partialConfigurationCount
  exact mean_nonneg
    (partialConfigurationWeight_nonneg A s)

theorem mean_sq_mixedConfigurationDefect_localized_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (e : PositiveOrderedFace k r)
    (hβ : 0 ≤ β e.rank) :
    mean (fun x : Fin k → G =>
      (mixedConfigurationDefect P A e
          (orderedFaceTuple e.face x) *
        mixedConfigurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x)) ^ 2) ≤
      β e.rank := by
  have hgoodLocal :=
    (hgood.atPositiveFace P A α β e).localized_defect
      (positiveFaceLowerLayer P.fine e)
      (positiveFaceLowerLayer P.coarse e)
      e.face
      (P.coarse.partition e.lowerRank.succ e.face)
      (A.atom e.lowerRank.succ e.face)
      (orderedFaceTuple e.face A.witness)
      (α e.rank) (β e.rank)
  have hmass :
      orderedBoundaryAtomMass
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (orderedBoundaryAtomAt
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedFaceTuple e.face A.witness)) ≤
        1 :=
    orderedBoundaryAtomMass_le_one _ _ _
  calc
    mean (fun x : Fin k → G =>
        (mixedConfigurationDefect P A e
            (orderedFaceTuple e.face x) *
          mixedConfigurationBoundaryIndicator P A e
            (orderedFaceTuple e.face x)) ^ 2) =
        mean (fun y =>
          (mixedConfigurationDefect P A e y *
            mixedConfigurationBoundaryIndicator P A e y) ^ 2) := by
      exact mean_comp_orderedFaceTuple e.face
        (fun y =>
          (mixedConfigurationDefect P A e y *
            mixedConfigurationBoundaryIndicator P A e y) ^ 2)
    _ =
        orderedLocalizedAtomDefectSq
          (positiveFaceLowerLayer P.fine e)
          (positiveFaceLowerLayer P.coarse e)
          e.face
          (P.coarse.partition e.lowerRank.succ e.face)
          (A.atom e.lowerRank.succ e.face)
          (orderedBoundaryAtomAt
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedFaceTuple e.face A.witness)) :=
      mean_sq_mixedConfigurationDefect_mul_boundaryIndicator P A e
    _ ≤
        β e.rank *
          orderedBoundaryAtomMass
            (positiveFaceLowerLayer P.coarse e)
            e.face
            (orderedBoundaryAtomAt
              (positiveFaceLowerLayer P.coarse e)
              e.face
              (orderedFaceTuple e.face A.witness)) :=
      hgoodLocal
    _ ≤ β e.rank :=
      mul_le_of_le_one_right hβ hmass

theorem mixedConfigurationContribution_defect_sq_le_mul_count
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ : 0 ≤ β e.rank) :
    configurationContribution A s e
        (mixedConfigurationDefect P A e) ^ 2 ≤
      β e.rank *
        partialConfigurationCount A (s.erase e) := by
  let u : (Fin k → G) → ℝ :=
    fun x =>
      mixedConfigurationDefect P A e
          (orderedFaceTuple e.face x) *
        mixedConfigurationBoundaryIndicator P A e
          (orderedFaceTuple e.face x)
  let v : (Fin k → G) → ℝ :=
    partialConfigurationWeight A (s.erase e)
  have hu :
      mean (fun x : Fin k → G => u x ^ 2) ≤
        β e.rank :=
    mean_sq_mixedConfigurationDefect_localized_le
      P A α β hgood e hβ
  have hv :
      mean (fun x : Fin k → G => v x ^ 2) =
        partialConfigurationCount A (s.erase e) :=
    mean_sq_partialConfigurationWeight_eq_count
      A (s.erase e)
  have hv0 :
      0 ≤ mean (fun x : Fin k → G => v x ^ 2) :=
    mean_nonneg fun x => sq_nonneg _
  calc
    configurationContribution A s e
        (mixedConfigurationDefect P A e) ^ 2 =
        mean (fun x : Fin k → G => u x * v x) ^ 2 := by
      rw [mixedConfigurationContribution_defect_eq_localized
        P A s hclosed e he]
    _ ≤
        mean (fun x : Fin k → G => u x ^ 2) *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mean_mul_sq_le_product u v
    _ ≤
        β e.rank *
          mean (fun x : Fin k → G => v x ^ 2) :=
      mul_le_mul_of_nonneg_right hu hv0
    _ =
        β e.rank *
          partialConfigurationCount A (s.erase e) := by
      rw [hv]

theorem abs_mixedConfigurationContribution_defect_le_sqrt_mul_count
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hβ : 0 ≤ β e.rank) :
    |configurationContribution A s e
        (mixedConfigurationDefect P A e)| ≤
      Real.sqrt
        (β e.rank *
          partialConfigurationCount A (s.erase e)) := by
  have hcount :
      0 ≤ partialConfigurationCount A (s.erase e) :=
    partialConfigurationCount_nonneg A (s.erase e)
  have hproduct :
      0 ≤ β e.rank *
        partialConfigurationCount A (s.erase e) :=
    mul_nonneg hβ hcount
  apply
    (sq_le_sq₀
      (abs_nonneg
        (configurationContribution A s e
          (mixedConfigurationDefect P A e)))
      (Real.sqrt_nonneg _)).mp
  rw [sq_abs, Real.sq_sqrt hproduct]
  exact
    mixedConfigurationContribution_defect_sq_le_mul_count
      P A α β hgood s hclosed e he hβ

theorem abs_partialConfigurationCount_sub_mixedDensity_mul_le_sqrt
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (hgood : A.IsMixedGood P α β)
    (τ : OrderedRegularityTolerance r)
    (hregular :
      IsFullyMixedPreliminaryOrderedRegular P τ)
    (s : Finset (PositiveOrderedFace k r))
    (hclosed : IsDownwardClosedPositiveFaces s)
    (e : PositiveOrderedFace k r) (he : e ∈ s)
    (hmax :
      ∀ f ∈ s.erase e, f.rank ≤ e.rank)
    (hβ : 0 ≤ β e.rank) :
    |partialConfigurationCount A s -
        mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| ≤
      Real.sqrt
          (β e.rank *
            partialConfigurationCount A (s.erase e)) +
        τ e.lowerRank := by
  have hdefect :
      |configurationContribution A s e
        (mixedConfigurationDefect P A e)| ≤
        Real.sqrt
          (β e.rank *
            partialConfigurationCount A (s.erase e)) :=
    abs_mixedConfigurationContribution_defect_le_sqrt_mul_count
      P A α β hgood s hclosed e he hβ
  have huniform :
      |configurationContribution A s e
        (mixedConfigurationUniform P A e)| ≤
          τ e.lowerRank :=
    abs_mixedConfigurationContribution_uniform_le
      P A τ hregular s e hmax
  rw [partialConfigurationCount_mixed_decompose
    P A s e he]
  calc
    |mixedConfigurationCoarseDensity P A e *
            partialConfigurationCount A (s.erase e) +
          configurationContribution A s e
            (mixedConfigurationDefect P A e) +
          configurationContribution A s e
            (mixedConfigurationUniform P A e) -
        mixedConfigurationCoarseDensity P A e *
          partialConfigurationCount A (s.erase e)| =
        |configurationContribution A s e
            (mixedConfigurationDefect P A e) +
          configurationContribution A s e
            (mixedConfigurationUniform P A e)| := by
      congr 1
      ring
    _ ≤
        |configurationContribution A s e
            (mixedConfigurationDefect P A e)| +
          |configurationContribution A s e
            (mixedConfigurationUniform P A e)| :=
      abs_add_le _ _
    _ ≤
        Real.sqrt
            (β e.rank *
              partialConfigurationCount A (s.erase e)) +
          τ e.lowerRank :=
      add_le_add hdefect huniform

end Erdos3.FixedDensity

end

end OAI
end

