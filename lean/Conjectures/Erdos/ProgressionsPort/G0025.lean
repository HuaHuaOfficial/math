import Conjectures.Erdos.ProgressionsPort.G0021

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.FixedDensity.StrongOrderedComplexRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

structure FixedUpperLayerRegularityCertificate
    (G : Type*) [Fintype G] [DecidableEq G]
    (k j : ℕ)
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (budget : ℕ) where
  steps : ℕ
  fine : OrderedFacePartitionSystem G k j
  steps_lt : steps < budget
  refines : OrderedFacePartitionRefines fine lower
  regular : IsPreliminaryOrderedRegular fine upper ε
  complexity :
    ∀ e,
      FacePartition.complexity (fine e) ≤
        (2 ^ (j + 1)) ^ steps *
          FacePartition.complexity (lower e)

theorem FixedUpperLayerRegularityCertificate.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    {ε : ℝ} {budget : ℕ}
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
        (budget : ℝ) * ε ^ 2) :
    Nonempty
      (FixedUpperLayerRegularityCertificate
        G k j lower upper ε budget) := by
  obtain ⟨steps, fine, hsteps, hrefines,
      hregular, hcomplexity⟩ :=
    exists_preliminaryOrderedRegular_refinement_with_complexity_before
      lower upper hε hlong
  exact ⟨{
    steps := steps
    fine := fine
    steps_lt := hsteps
    refines := hrefines
    regular := hregular
    complexity := hcomplexity }⟩

noncomputable def chosenFixedUpperLayerRegularityCertificate
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (lower : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℝ) (budget : ℕ)
    (hε : 0 ≤ ε)
    (hlong :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
        (budget : ℝ) * ε ^ 2) :
    FixedUpperLayerRegularityCertificate
      G k j lower upper ε budget :=
  Classical.choice
    (FixedUpperLayerRegularityCertificate.nonempty
      lower upper hε hlong)

noncomputable def fixedUpperLayerRegularityTower
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2) :
    ℕ → OrderedFacePartitionSystem G k j
  | 0 => initial
  | n + 1 =>
      (chosenFixedUpperLayerRegularityCertificate
        (fixedUpperLayerRegularityTower
          initial upper ε budget hε hlong n)
        upper (ε n) (budget n)
        (hε n) (hlong n)).fine

@[simp]
theorem fixedUpperLayerRegularityTower_zero
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2) :
    fixedUpperLayerRegularityTower
      initial upper ε budget hε hlong 0 = initial :=
  rfl

@[simp]
theorem fixedUpperLayerRegularityTower_succ
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2)
    (n : ℕ) :
    fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong (n + 1) =
      (chosenFixedUpperLayerRegularityCertificate
        (fixedUpperLayerRegularityTower
          initial upper ε budget hε hlong n)
        upper (ε n) (budget n)
        (hε n) (hlong n)).fine :=
  rfl

theorem fixedUpperLayerRegularityTower_refines
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2)
    (n : ℕ) :
    OrderedFacePartitionRefines
      (fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong (n + 1))
      (fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong n) := by
  rw [fixedUpperLayerRegularityTower_succ]
  exact
    (chosenFixedUpperLayerRegularityCertificate
      (fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong n)
      upper (ε n) (budget n)
      (hε n) (hlong n)).refines

theorem fixedUpperLayerRegularityTower_refines_initial
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2) :
    ∀ n,
      OrderedFacePartitionRefines
        (fixedUpperLayerRegularityTower
          initial upper ε budget hε hlong n)
        initial := by
  intro n
  induction n with
  | zero =>
      exact OrderedFacePartitionRefines.refl initial
  | succ n ih =>
      exact OrderedFacePartitionRefines.trans
        (fixedUpperLayerRegularityTower_refines
          initial upper ε budget hε hlong n)
        ih

theorem fixedUpperLayerRegularityTower_regular
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2)
    (n : ℕ) :
    IsPreliminaryOrderedRegular
      (fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong (n + 1))
      upper (ε n) := by
  rw [fixedUpperLayerRegularityTower_succ]
  exact
    (chosenFixedUpperLayerRegularityCertificate
      (fixedUpperLayerRegularityTower
        initial upper ε budget hε hlong n)
      upper (ε n) (budget n)
      (hε n) (hlong n)).regular

def fixedUpperLayerComplexityFactor
    (j : ℕ) (budget : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      (2 ^ (j + 1)) ^ (budget n) *
        fixedUpperLayerComplexityFactor j budget n

theorem complexity_fixedUpperLayerRegularityTower_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2) :
    ∀ (n : ℕ) (e : OrderedFace k j),
      FacePartition.complexity
          (fixedUpperLayerRegularityTower
            initial upper ε budget hε hlong n e) ≤
        fixedUpperLayerComplexityFactor j budget n *
          FacePartition.complexity (initial e) := by
  intro n
  induction n with
  | zero =>
      intro e
      simp [fixedUpperLayerComplexityFactor]
  | succ n ih =>
      intro e
      let certificate :=
        chosenFixedUpperLayerRegularityCertificate
          (fixedUpperLayerRegularityTower
            initial upper ε budget hε hlong n)
          upper (ε n) (budget n)
          (hε n) (hlong n)
      have hstep := certificate.complexity e
      have hexponent :
          (2 ^ (j + 1)) ^ certificate.steps ≤
            (2 ^ (j + 1)) ^ (budget n) :=
        Nat.pow_le_pow_right (by positivity)
          (Nat.le_of_lt certificate.steps_lt)
      rw [fixedUpperLayerRegularityTower_succ]
      calc
        FacePartition.complexity (certificate.fine e) ≤
            (2 ^ (j + 1)) ^ certificate.steps *
              FacePartition.complexity
                (fixedUpperLayerRegularityTower
                  initial upper ε budget hε hlong n e) :=
          hstep
        _ ≤
            (2 ^ (j + 1)) ^ (budget n) *
              FacePartition.complexity
                (fixedUpperLayerRegularityTower
                  initial upper ε budget hε hlong n e) :=
          Nat.mul_le_mul_right _ hexponent
        _ ≤
            (2 ^ (j + 1)) ^ (budget n) *
              (fixedUpperLayerComplexityFactor
                  j budget n *
                FacePartition.complexity (initial e)) :=
          Nat.mul_le_mul_left _ (ih e)
        _ =
            fixedUpperLayerComplexityFactor
                j budget (n + 1) *
              FacePartition.complexity (initial e) := by
          simp [fixedUpperLayerComplexityFactor,
            Nat.mul_assoc]

structure FixedUpperLayerCoarseFine
    (G : Type*) [Fintype G] [DecidableEq G]
    (k j : ℕ)
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (length : ℕ) where
  index : ℕ
  index_lt : index < length
  coarse : OrderedFacePartitionSystem G k j
  fine : OrderedFacePartitionSystem G k j
  refines : OrderedFacePartitionRefines fine coarse
  coarse_refines_initial :
    OrderedFacePartitionRefines coarse initial
  fine_regular :
    IsPreliminaryOrderedRegular fine upper (ε index)
  gap_nonneg :
    0 ≤ orderedLayerAtomEnergy fine upper -
      orderedLayerAtomEnergy coarse upper
  gap_le :
    orderedLayerAtomEnergy fine upper -
        orderedLayerAtomEnergy coarse upper ≤
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) /
        (length : ℝ)
  coarse_complexity :
    ∀ e,
      FacePartition.complexity (coarse e) ≤
        fixedUpperLayerComplexityFactor
            j budget index *
          FacePartition.complexity (initial e)
  fine_complexity :
    ∀ e,
      FacePartition.complexity (fine e) ≤
        fixedUpperLayerComplexityFactor
            j budget (index + 1) *
          FacePartition.complexity (initial e)

theorem exists_adjacent_real_sub_le_div
    (E : ℕ → ℝ) {length : ℕ}
    (hlength : 0 < length)
    {B : ℝ}
    (hE0 : 0 ≤ E 0)
    (hElast : E length ≤ B) :
    ∃ i : ℕ, i < length ∧
      E (i + 1) - E i ≤ B / length := by
  have htel :
      ∑ i ∈ Finset.range length,
          (E (i + 1) - E i) =
        E length - E 0 :=
    Finset.sum_range_sub E length
  have hsum :
      ∑ i ∈ Finset.range length,
          (E (i + 1) - E i) ≤
        ∑ _i ∈ Finset.range length,
          B / (length : ℝ) := by
    rw [htel]
    calc
      E length - E 0 ≤ B := by linarith
      _ =
          ∑ _i ∈ Finset.range length,
            B / (length : ℝ) := by
        simp only [Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        field_simp
  obtain ⟨i, hi, hsmall⟩ :=
    Finset.exists_le_of_sum_le
      ⟨0, Finset.mem_range.mpr hlength⟩ hsum
  exact ⟨i, Finset.mem_range.mp hi, hsmall⟩

theorem FixedUpperLayerCoarseFine.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2)
    {length : ℕ} (hlength : 0 < length) :
    Nonempty
      (FixedUpperLayerCoarseFine
        G k j initial upper ε budget length) := by
  let tower :=
    fixedUpperLayerRegularityTower
      initial upper ε budget hε hlong
  obtain ⟨i, hi, hgap⟩ :=
    exists_adjacent_real_sub_le_div
      (fun n => orderedLayerAtomEnergy
        (tower n) upper)
      hlength
      (orderedLayerAtomEnergy_nonneg
        (tower 0) upper)
      (orderedLayerAtomEnergy_le_card
        (tower length) upper)
  refine ⟨{
    index := i
    index_lt := hi
    coarse := tower i
    fine := tower (i + 1)
    refines := ?_
    coarse_refines_initial := ?_
    fine_regular := ?_
    gap_nonneg := ?_
    gap_le := hgap
    coarse_complexity := ?_
    fine_complexity := ?_ }⟩
  · exact fixedUpperLayerRegularityTower_refines
      initial upper ε budget hε hlong i
  · exact fixedUpperLayerRegularityTower_refines_initial
      initial upper ε budget hε hlong i
  · exact fixedUpperLayerRegularityTower_regular
      initial upper ε budget hε hlong i
  · exact sub_nonneg.mpr
      (orderedLayerAtomEnergy_mono
        (fixedUpperLayerRegularityTower_refines
          initial upper ε budget hε hlong i)
        upper)
  · exact complexity_fixedUpperLayerRegularityTower_le
      initial upper ε budget hε hlong i
  · exact complexity_fixedUpperLayerRegularityTower_le
      initial upper ε budget hε hlong (i + 1)

noncomputable def chosenFixedUpperLayerCoarseFine
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (ε : ℕ → ℝ) (budget : ℕ → ℕ)
    (hε : ∀ n, 0 ≤ ε n)
    (hlong :
      ∀ n,
        (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
          (budget n : ℝ) * (ε n) ^ 2)
    (length : ℕ) (hlength : 0 < length) :
    FixedUpperLayerCoarseFine
      G k j initial upper ε budget length :=
  Classical.choice
    (FixedUpperLayerCoarseFine.nonempty
      initial upper ε budget hε hlong hlength)

def selectedOrderedComplexTolerance
    {r : ℕ}
    (ε : (j : Fin r) → ℕ → ℝ)
    (index : Fin r → ℕ) :
    OrderedRegularityTolerance r :=
  fun j => ε j (index j)

structure StrongOrderedComplexRegularityCertificate
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ) where
  index : Fin r → ℕ
  coarse : OrderedPartitionComplex G k r
  fine : OrderedPartitionComplex G k r
  refines : fine.Refines coarse
  coarse_refines_initial : coarse.Refines initial
  coarse_topLayer_eq :
    coarse.topLayer = initial.topLayer
  fine_topLayer_eq :
    fine.topLayer = initial.topLayer
  index_lt : ∀ j, index j < length j
  regular :
    IsFullyPreliminaryOrderedRegular fine
      (selectedOrderedComplexTolerance ε index)
  gap_nonneg :
    ∀ j : Fin r,
      0 ≤
        orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (fine.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (fine.partition j.succ)
  gap_le :
    ∀ j : Fin r,
      orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (fine.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (fine.partition j.succ) ≤
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ)
  coarse_complexity :
    ∀ (j : Fin r) (e : OrderedFace k j.1),
      FacePartition.complexity
          (coarse.partition j.castSucc e) ≤
        fixedUpperLayerComplexityFactor
            j.1 (budget j) (index j) *
          FacePartition.complexity
            (initial.partition j.castSucc e)
  fine_complexity :
    ∀ (j : Fin r) (e : OrderedFace k j.1),
      FacePartition.complexity
          (fine.partition j.castSucc e) ≤
        fixedUpperLayerComplexityFactor
            j.1 (budget j) (index j + 1) *
          FacePartition.complexity
            (initial.partition j.castSucc e)

namespace StrongOrderedComplexRegularityCertificate

def toCoarseFine
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    OrderedCoarseFineComplex G k r where
  coarse := R.coarse
  fine := R.fine
  refines := R.refines

theorem fine_refines_initial
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    R.fine.Refines initial :=
  OrderedPartitionComplex.Refines.trans
    R.refines R.coarse_refines_initial

theorem boundedRegular
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    IsFullyPreliminaryOrderedBoundedRegular R.fine
      (selectedOrderedComplexTolerance ε R.index) :=
  R.regular.toBounded

end StrongOrderedComplexRegularityCertificate

theorem StrongOrderedComplexRegularityCertificate.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j) :
    Nonempty
      (StrongOrderedComplexRegularityCertificate
        G k r initial ε budget length) := by
  induction r with
  | zero =>
      let index : Fin 0 → ℕ := fun j => Fin.elim0 j
      refine ⟨{
        index := index
        coarse := initial
        fine := initial
        refines :=
          OrderedPartitionComplex.Refines.refl initial
        coarse_refines_initial :=
          OrderedPartitionComplex.Refines.refl initial
        coarse_topLayer_eq := rfl
        fine_topLayer_eq := rfl
        index_lt := ?_
        regular := ?_
        gap_nonneg := ?_
        gap_le := ?_
        coarse_complexity := ?_
        fine_complexity := ?_ }⟩
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
  | succ r ih =>
      let lowerInitial :
          OrderedFacePartitionSystem G k r :=
        initial.dropTop.topLayer
      let upper :
          OrderedFacePartitionSystem G k (r + 1) :=
        initial.topLayer
      have hεtop :
          ∀ n, 0 ≤ ε (Fin.last r) n :=
        fun n => hε (Fin.last r) n
      have hlongTop :
          ∀ n,
            (Fintype.card
              (OrderedFace k (r + 1)) : ℝ) <
              (budget (Fin.last r) n : ℝ) *
                (ε (Fin.last r) n) ^ 2 := by
        intro n
        have h := hlong (Fin.last r) n
        change
          (Fintype.card
            (OrderedFace k (r + 1)) : ℝ) <
            (budget (Fin.last r) n : ℝ) *
              (ε (Fin.last r) n) ^ 2 at h
        exact h
      let topChoice :=
        chosenFixedUpperLayerCoarseFine
          lowerInitial upper
          (ε (Fin.last r))
          (budget (Fin.last r))
          hεtop hlongTop
          (length (Fin.last r))
          (hlength (Fin.last r))
      let prepared :
          OrderedPartitionComplex G k r :=
        initial.dropTop.withTopLayer topChoice.fine
      let εlower : (j : Fin r) → ℕ → ℝ :=
        fun j => ε j.castSucc
      let budgetLower : (j : Fin r) → ℕ → ℕ :=
        fun j => budget j.castSucc
      let lengthLower : Fin r → ℕ :=
        fun j => length j.castSucc
      have hεlower :
          ∀ j n, 0 ≤ εlower j n :=
        fun j n => hε j.castSucc n
      have hlongLower :
          ∀ j n,
            (Fintype.card
              (OrderedFace k (j.1 + 1)) : ℝ) <
              (budgetLower j n : ℝ) *
                (εlower j n) ^ 2 :=
        fun j n => hlong j.castSucc n
      have hlengthLower :
          ∀ j, 0 < lengthLower j :=
        fun j => hlength j.castSucc
      obtain ⟨lowerCertificate⟩ :=
        ih prepared εlower budgetLower lengthLower
          hεlower hlongLower hlengthLower
      let coarsePrefix :
          OrderedPartitionComplex G k r :=
        lowerCertificate.coarse.withTopLayer
          topChoice.coarse
      let coarse :
          OrderedPartitionComplex G k (r + 1) :=
        coarsePrefix.appendTop upper
      let fine :
          OrderedPartitionComplex G k (r + 1) :=
        lowerCertificate.fine.appendTop upper
      let index : Fin (r + 1) → ℕ :=
        fun j =>
          Fin.lastCases topChoice.index
            lowerCertificate.index j
      have hlowerFineTop :
          lowerCertificate.fine.topLayer =
            topChoice.fine := by
        calc
          lowerCertificate.fine.topLayer =
              prepared.topLayer :=
            lowerCertificate.fine_topLayer_eq
          _ = topChoice.fine :=
            OrderedPartitionComplex.topLayer_withTopLayer
              initial.dropTop topChoice.fine
      have hlowerCoarseTop :
          lowerCertificate.coarse.topLayer =
            topChoice.fine := by
        calc
          lowerCertificate.coarse.topLayer =
              prepared.topLayer :=
            lowerCertificate.coarse_topLayer_eq
          _ = topChoice.fine :=
            OrderedPartitionComplex.topLayer_withTopLayer
              initial.dropTop topChoice.fine
      refine ⟨{
        index := index
        coarse := coarse
        fine := fine
        refines := ?_
        coarse_refines_initial := ?_
        coarse_topLayer_eq := ?_
        fine_topLayer_eq := ?_
        index_lt := ?_
        regular := ?_
        gap_nonneg := ?_
        gap_le := ?_
        coarse_complexity := ?_
        fine_complexity := ?_ }⟩
      · have hprefix :
            lowerCertificate.fine.Refines
              coarsePrefix := by
          intro q e
          cases q using Fin.lastCases with
          | last =>
              simp only [coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_last]
              change OrderedFace k r at e
              have heq :
                  lowerCertificate.fine.partition
                      (Fin.last r) e =
                    topChoice.fine e :=
                congrFun hlowerFineTop e
              rw [heq]
              exact topChoice.refines e
          | cast i =>
              simp only [coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_castSucc]
              exact lowerCertificate.refines
                i.castSucc e
        exact OrderedPartitionComplex.appendTop_refines
          hprefix
          (OrderedFacePartitionRefines.refl upper)
      · have hprefix :
            coarsePrefix.Refines initial.dropTop := by
          intro q e
          cases q using Fin.lastCases with
          | last =>
              simp only [coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_last]
              change OrderedFace k r at e
              exact topChoice.coarse_refines_initial e
          | cast i =>
              simp only [coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_castSucc]
              have h :=
                lowerCertificate.coarse_refines_initial
                  i.castSucc e
              simpa only [prepared,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_castSucc,
                OrderedPartitionComplex.dropTop] using h
        have happend :=
          OrderedPartitionComplex.appendTop_refines
            hprefix
            (OrderedFacePartitionRefines.refl upper)
        simpa [coarse, upper] using happend
      · simp [coarse, upper]
      · simp [fine, upper]
      · intro q
        cases q using Fin.lastCases with
        | last =>
            simpa [index] using topChoice.index_lt
        | cast i =>
            simpa [index, lengthLower] using
              lowerCertificate.index_lt i
      · intro q
        cases q using Fin.lastCases with
        | last =>
            simp only [fine,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              Fin.succ_last,
              selectedOrderedComplexTolerance,
              index, Fin.lastCases_last]
            change
              @IsPreliminaryOrderedRegular
                G _ _ k r
                (lowerCertificate.fine.partition
                  (Fin.last r))
                upper
                (ε (Fin.last r) topChoice.index)
            have hregular := topChoice.fine_regular
            rw [← hlowerFineTop] at hregular
            exact hregular
        | cast i =>
            have hregular :=
              lowerCertificate.regular i
            simp only [fine,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              Fin.succ_castSucc,
              selectedOrderedComplexTolerance,
              index, Fin.lastCases_castSucc]
            change
              @IsPreliminaryOrderedRegular
                G _ _ k i.1
                (lowerCertificate.fine.partition
                  i.castSucc)
                (lowerCertificate.fine.partition i.succ)
                (ε i.castSucc
                  (lowerCertificate.index i))
            exact hregular
      · intro q
        cases q using Fin.lastCases with
        | last =>
            have hgap := topChoice.gap_nonneg
            simp only [fine, coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last, Fin.succ_last]
            change
              0 ≤
                orderedLayerAtomEnergy
                    lowerCertificate.fine.topLayer upper -
                  orderedLayerAtomEnergy
                    topChoice.coarse upper
            rw [hlowerFineTop]
            exact hgap
        | cast i =>
            have hgap :=
              lowerCertificate.gap_nonneg i
            simp only [fine, coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              Fin.succ_castSucc]
            convert hgap using 1
      · intro q
        cases q using Fin.lastCases with
        | last =>
            have hgap := topChoice.gap_le
            simp only [fine, coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last, Fin.succ_last]
            change
              orderedLayerAtomEnergy
                    lowerCertificate.fine.topLayer upper -
                  orderedLayerAtomEnergy
                    topChoice.coarse upper ≤
                (Fintype.card
                  (OrderedFace k (r + 1)) : ℝ) /
                    (length (Fin.last r) : ℝ)
            rw [hlowerFineTop]
            exact hgap
        | cast i =>
            have hgap :=
              lowerCertificate.gap_le i
            simp only [fine, coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              Fin.succ_castSucc, lengthLower]
            convert hgap using 1; rfl
      · intro q
        cases q using Fin.lastCases with
        | last =>
            intro e
            have hcomplexity :=
              topChoice.coarse_complexity e
            simp only [coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last,
              index, Fin.lastCases_last]
            change OrderedFace k r at e
            change
              FacePartition.complexity
                    (topChoice.coarse e) ≤
                fixedUpperLayerComplexityFactor
                    r (budget (Fin.last r))
                    topChoice.index *
                  FacePartition.complexity
                    (initial.partition
                      (Fin.last r).castSucc e)
            exact hcomplexity
        | cast i =>
            intro e
            change OrderedFace k i.1 at e
            have hcomplexity :=
              lowerCertificate.coarse_complexity i e
            simp only [coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              index, Fin.lastCases_castSucc]
            change
              FacePartition.complexity
                  (lowerCertificate.coarse.partition
                    i.castSucc e) ≤
                fixedUpperLayerComplexityFactor
                    i.1 (budget i.castSucc)
                    (lowerCertificate.index i) *
                  FacePartition.complexity
                    (initial.partition
                      i.castSucc.castSucc e)
            simp only [budgetLower, prepared,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              OrderedPartitionComplex.dropTop] at hcomplexity
            convert hcomplexity using 1
      · intro q
        cases q using Fin.lastCases with
        | last =>
            intro e
            change OrderedFace k r at e
            have hcomplexity :=
              topChoice.fine_complexity e
            simp only [fine,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              index, Fin.lastCases_last]
            change
              FacePartition.complexity
                  (lowerCertificate.fine.partition
                    (Fin.last r) e) ≤
                fixedUpperLayerComplexityFactor
                    r (budget (Fin.last r))
                    (topChoice.index + 1) *
                  FacePartition.complexity
                    (initial.partition
                      (Fin.last r).castSucc e)
            have heq :
                lowerCertificate.fine.partition
                    (Fin.last r) e =
                  topChoice.fine e :=
              congrFun hlowerFineTop e
            rw [heq]
            exact hcomplexity
        | cast i =>
            intro e
            change OrderedFace k i.1 at e
            have hcomplexity :=
              lowerCertificate.fine_complexity i e
            simp only [fine,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              index, Fin.lastCases_castSucc]
            change
              FacePartition.complexity
                  (lowerCertificate.fine.partition
                    i.castSucc e) ≤
                fixedUpperLayerComplexityFactor
                    i.1 (budget i.castSucc)
                    (lowerCertificate.index i + 1) *
                  FacePartition.complexity
                    (initial.partition
                      i.castSucc.castSucc e)
            simp only [budgetLower, prepared,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              OrderedPartitionComplex.dropTop] at hcomplexity
            convert hcomplexity using 1

namespace StrongOrderedComplexRegularityCertificate

theorem totalAtomEnergyGap_le_sum_div
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    R.toCoarseFine.totalAtomEnergyGap ≤
      ∑ j : Fin r,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ) := by
  unfold OrderedCoarseFineComplex.totalAtomEnergyGap
    OrderedCoarseFineComplex.layerAtomEnergyGap
    toCoarseFine
  exact Finset.sum_le_sum fun j _ => R.gap_le j

theorem totalAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    0 ≤ R.toCoarseFine.totalAtomEnergyGap :=
  R.toCoarseFine.totalAtomEnergyGap_nonneg

theorem sum_faceAtomEnergyGap_trans_le_layer
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (e : OrderedFace k r) (j : Fin r) :
    (∑ d : OrderedFace r (j.1 + 1),
      R.toCoarseFine.faceAtomEnergyGap
        j (d.trans e)) ≤
      R.toCoarseFine.layerAtomEnergyGap j := by
  classical
  rw [R.toCoarseFine.layerAtomEnergyGap_eq_sum_face j]
  let φ : OrderedFace r (j.1 + 1) →
      OrderedFace k (j.1 + 1) :=
    fun d => d.trans e
  have hφ : Function.Injective φ := by
    intro d₁ d₂ h
    ext i
    exact congrArg Fin.val
      (e.injective
        (congrArg
          (fun f : OrderedFace k (j.1 + 1) => f i) h))
  calc
    (∑ d : OrderedFace r (j.1 + 1),
        R.toCoarseFine.faceAtomEnergyGap j (φ d)) =
        ∑ f ∈
            (Finset.univ :
              Finset (OrderedFace r (j.1 + 1))).image φ,
          R.toCoarseFine.faceAtomEnergyGap j f := by
      rw [Finset.sum_image hφ.injOn]
    _ ≤
        ∑ f : OrderedFace k (j.1 + 1),
          R.toCoarseFine.faceAtomEnergyGap j f := by
      exact
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _)
          (fun f _ _ =>
            R.toCoarseFine.faceAtomEnergyGap_nonneg j f)

theorem sum_faceAtomEnergyGap_trans_le_total
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (e : OrderedFace k r) :
    (∑ q : OrderedPositiveSubface r,
      R.toCoarseFine.faceAtomEnergyGap
        q.1 (q.2.trans e)) ≤
      R.toCoarseFine.totalAtomEnergyGap := by
  unfold OrderedCoarseFineComplex.totalAtomEnergyGap
  let E :=
    Equiv.psigmaEquivSigma
      (fun j : Fin r => OrderedFace r (j.1 + 1))
  calc
    (∑ q : OrderedPositiveSubface r,
        R.toCoarseFine.faceAtomEnergyGap
          q.1 (q.2.trans e)) =
        ∑ q : (Σ j : Fin r,
          OrderedFace r (j.1 + 1)),
          R.toCoarseFine.faceAtomEnergyGap
            q.1 (q.2.trans e) := by
      rw [← E.sum_comp
        (fun q : (Σ j : Fin r,
            OrderedFace r (j.1 + 1)) =>
          R.toCoarseFine.faceAtomEnergyGap
            q.1 (q.2.trans e))]
      rfl
    _ =
        ∑ j : Fin r,
          ∑ d : OrderedFace r (j.1 + 1),
            R.toCoarseFine.faceAtomEnergyGap
              j (d.trans e) := by
      exact
        Fintype.sum_sigma'
          (fun (j : Fin r)
            (d : OrderedFace r (j.1 + 1)) =>
            R.toCoarseFine.faceAtomEnergyGap
              j (d.trans e))
    _ ≤
        ∑ j : Fin r,
          R.toCoarseFine.layerAtomEnergyGap j := by
      exact Finset.sum_le_sum fun j _ =>
        R.sum_faceAtomEnergyGap_trans_le_layer e j

theorem sum_fineUpperComplexity_trans_le_allRankUpperComplexity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (e : OrderedFace k r) :
    (∑ q : OrderedPositiveSubface r,
      (FacePartition.complexity
        (R.fine.partition q.1.succ
          (q.2.trans e)) : ℝ)) ≤
      orderedAllRankUpperComplexity R.fine := by
  classical
  unfold orderedAllRankUpperComplexity
  let E :=
    Equiv.psigmaEquivSigma
      (fun j : Fin r => OrderedFace r (j.1 + 1))
  calc
    (∑ q : OrderedPositiveSubface r,
        (FacePartition.complexity
          (R.fine.partition q.1.succ
            (q.2.trans e)) : ℝ)) =
        ∑ q : (Σ j : Fin r,
          OrderedFace r (j.1 + 1)),
          (FacePartition.complexity
            (R.fine.partition q.1.succ
              (q.2.trans e)) : ℝ) := by
      rw [← E.sum_comp
        (fun q : (Σ j : Fin r,
            OrderedFace r (j.1 + 1)) =>
          (FacePartition.complexity
            (R.fine.partition q.1.succ
              (q.2.trans e)) : ℝ))]
      rfl
    _ =
        ∑ j : Fin r,
          ∑ d : OrderedFace r (j.1 + 1),
            (FacePartition.complexity
              (R.fine.partition j.succ
                (d.trans e)) : ℝ) := by
      exact
        Fintype.sum_sigma'
          (fun (j : Fin r)
            (d : OrderedFace r (j.1 + 1)) =>
            (FacePartition.complexity
              (R.fine.partition j.succ
                (d.trans e)) : ℝ))
    _ ≤
        ∑ j : Fin r,
          ∑ f : OrderedFace k (j.1 + 1),
            (FacePartition.complexity
              (R.fine.partition j.succ f) : ℝ) := by
      apply Finset.sum_le_sum
      intro j _hj
      let φ : OrderedFace r (j.1 + 1) →
          OrderedFace k (j.1 + 1) :=
        fun d => d.trans e
      have hφ : Function.Injective φ := by
        intro d₁ d₂ h
        ext i
        exact congrArg Fin.val
          (e.injective
            (congrArg
              (fun f : OrderedFace k (j.1 + 1) => f i) h))
      calc
        (∑ d : OrderedFace r (j.1 + 1),
            (FacePartition.complexity
              (R.fine.partition j.succ (φ d)) : ℝ)) =
            ∑ f ∈
                (Finset.univ :
                  Finset (OrderedFace r
                    (j.1 + 1))).image φ,
              (FacePartition.complexity
                (R.fine.partition j.succ f) : ℝ) := by
          rw [Finset.sum_image hφ.injOn]
        _ ≤
            ∑ f : OrderedFace k (j.1 + 1),
              (FacePartition.complexity
                (R.fine.partition j.succ f) : ℝ) := by
          exact
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _)
              (fun _ _ _ => Nat.cast_nonneg _)

theorem faceDeletionDensity_badBase_constant_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
      (∑ q : OrderedPositiveSubface r,
        (FacePartition.complexity
          (R.fine.partition q.1.succ
            (q.2.trans e)) : ℝ)) * α +
        R.toCoarseFine.totalAtomEnergyGap / β := by
  let P := R.toCoarseFine
  have hdeletion :
      OrderedPattern.faceDeletionDensity
          (orderedBadBaseDeletionFamily
            R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (R.fine.partition q.1.succ
                (q.2.trans e)) : ℝ) * α +
            P.faceAtomEnergyGap q.1 (q.2.trans e) / β) := by
    convert
      (faceDeletionDensity_orderedBadBaseDeletionFamily_le
        R.refines (fun _ => α) (fun _ => β)
        (fun _ => hα) (fun _ => hβ) e) using 1
    rfl
  calc
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (R.fine.partition q.1.succ
                (q.2.trans e)) : ℝ) * α +
            P.faceAtomEnergyGap q.1 (q.2.trans e) / β) :=
      hdeletion
    _ =
        (∑ q : OrderedPositiveSubface r,
          (FacePartition.complexity
            (R.fine.partition q.1.succ
              (q.2.trans e)) : ℝ)) * α +
          (∑ q : OrderedPositiveSubface r,
            P.faceAtomEnergyGap q.1 (q.2.trans e)) / β := by
      rw [Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_div]
    _ ≤
        (∑ q : OrderedPositiveSubface r,
          (FacePartition.complexity
            (R.fine.partition q.1.succ
              (q.2.trans e)) : ℝ)) * α +
          P.totalAtomEnergyGap / β := by
      exact add_le_add (le_refl _)
        (div_le_div_of_nonneg_right
          (R.sum_faceAtomEnergyGap_trans_le_total e) hβ.le)

theorem faceDeletionDensity_badBase_constant_le_sum_div
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
      (∑ q : OrderedPositiveSubface r,
        (FacePartition.complexity
          (R.fine.partition q.1.succ
            (q.2.trans e)) : ℝ)) * α +
        (∑ j : Fin r,
          (Fintype.card
            (OrderedFace k (j.1 + 1)) : ℝ) /
              (length j : ℝ)) / β := by
  exact
    (R.faceDeletionDensity_badBase_constant_le hα hβ e).trans
      (add_le_add (le_refl _)
        (div_le_div_of_nonneg_right
          R.totalAtomEnergyGap_le_sum_div hβ.le))

theorem faceDeletionDensity_badBase_constant_le_globalComplexity_sum_div
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
      orderedAllRankUpperComplexity R.fine * α +
        (∑ j : Fin r,
          (Fintype.card
            (OrderedFace k (j.1 + 1)) : ℝ) /
              (length j : ℝ)) / β := by
  exact
    (R.faceDeletionDensity_badBase_constant_le_sum_div
      hα hβ e).trans
      (add_le_add
        (mul_le_mul_of_nonneg_right
          (R.sum_fineUpperComplexity_trans_le_allRankUpperComplexity
            e)
          hα)
        (le_refl _))

theorem faceDeletionDensity_badBase_constant_of_complexity_le_sum_div
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r M : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (hcomplex :
      ∀ (j : Fin r) (e : OrderedFace k (j.1 + 1)),
        FacePartition.complexity
          (R.fine.partition j.succ e) ≤ M)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse (fun _ => α) (fun _ => β)) e ≤
      (Fintype.card (OrderedPositiveSubface r) : ℝ) *
          (M : ℝ) * α +
        (∑ j : Fin r,
          (Fintype.card
            (OrderedFace k (j.1 + 1)) : ℝ) /
              (length j : ℝ)) / β := by
  have hsum :
      (∑ q : OrderedPositiveSubface r,
        (FacePartition.complexity
          (R.fine.partition q.1.succ
            (q.2.trans e)) : ℝ)) ≤
        (Fintype.card
          (OrderedPositiveSubface r) : ℝ) * (M : ℝ) := by
    calc
      (∑ q : OrderedPositiveSubface r,
          (FacePartition.complexity
            (R.fine.partition q.1.succ
              (q.2.trans e)) : ℝ)) ≤
          ∑ _q : OrderedPositiveSubface r,
            (M : ℝ) := by
        apply Finset.sum_le_sum
        intro q _hq
        exact_mod_cast hcomplex q.1 (q.2.trans e)
      _ =
          (Fintype.card
            (OrderedPositiveSubface r) : ℝ) * (M : ℝ) := by
        simp
  exact
    (R.faceDeletionDensity_badBase_constant_le_sum_div
      hα hβ e).trans
      (add_le_add
        (mul_le_mul_of_nonneg_right hsum hα)
        (le_refl _))

end StrongOrderedComplexRegularityCertificate

theorem exists_strongOrderedComplexRegularity
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j) :
    ∃ R : StrongOrderedComplexRegularityCertificate
        G k r initial ε budget length,
      R.toCoarseFine.totalAtomEnergyGap ≤
        ∑ j : Fin r,
          (Fintype.card
            (OrderedFace k (j.1 + 1)) : ℝ) /
              (length j : ℝ) := by
  obtain ⟨R⟩ :=
    StrongOrderedComplexRegularityCertificate.nonempty
      initial ε budget length hε hlong hlength
  exact ⟨R, R.totalAtomEnergyGap_le_sum_div⟩

theorem exists_strongOrderedComplexRegularity_of_sum_div_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (γ : ℝ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j)
    (hγ :
      (∑ j : Fin r,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ)) ≤ γ) :
    ∃ R : StrongOrderedComplexRegularityCertificate
        G k r initial ε budget length,
      R.toCoarseFine.totalAtomEnergyGap ≤ γ := by
  obtain ⟨R, hR⟩ :=
    exists_strongOrderedComplexRegularity
      initial ε budget length hε hlong hlength
  exact ⟨R, hR.trans hγ⟩

theorem exists_strongOrderedComplexRegularity_of_sum_div_lt
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (γ : ℝ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j)
    (hγ :
      (∑ j : Fin r,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ)) < γ) :
    ∃ R : StrongOrderedComplexRegularityCertificate
        G k r initial ε budget length,
      R.toCoarseFine.totalAtomEnergyGap < γ := by
  obtain ⟨R, hR⟩ :=
    exists_strongOrderedComplexRegularity
      initial ε budget length hε hlong hlength
  exact ⟨R, hR.trans_lt hγ⟩

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.SourceFullOrderedRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

def topPositiveOrderedFace
    {k n : ℕ} (e : OrderedFace k (n + 1)) :
    PositiveOrderedFace k (n + 1) where
  lowerRank := Fin.last n
  face := e

@[simp]
theorem topPositiveOrderedFace_rank
    {k n : ℕ} (e : OrderedFace k (n + 1)) :
    (topPositiveOrderedFace e).rank = n + 1 := by
  rfl

@[simp]
theorem topPositiveOrderedFace_lowerRank_succ
    {k n : ℕ} (e : OrderedFace k (n + 1)) :
    (topPositiveOrderedFace e).lowerRank.succ =
      Fin.last (n + 1) := by
  apply Fin.ext
  rfl

theorem partialConfigurationWeight_univ_eq_zero_of_not_occurrence
    {G : Type*} [Fintype G] [DecidableEq G]
    {k n : ℕ}
    (H : OrderedPattern G k (n + 1))
    {C : OrderedPartitionComplex G k (n + 1)}
    (hC : OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H))
    (A : ClosedOrderedAtomConfiguration G k (n + 1) C)
    (hA : H.IsOccurrence A.witness)
    {x : Fin k → G} (hx : ¬H.IsOccurrence x) :
    partialConfigurationWeight A Finset.univ x = 0 := by
  have hmissing :
      ∃ e : OrderedFace k (n + 1),
        orderedFaceTuple e x ∉
          (A.atom (Fin.last (n + 1)) e).1 := by
    by_contra h
    push Not at h
    exact hx
      (A.isOccurrence_of_mem_topAtoms
        H hC hA x h)
  obtain ⟨e, he⟩ := hmissing
  unfold partialConfigurationWeight
  apply Finset.prod_eq_zero
    (Finset.mem_univ (topPositiveOrderedFace e))
  unfold configurationFaceWeight
  change
    partitionAtomIndicator
        (C.partition (Fin.last (n + 1)) e)
        (A.atom (Fin.last (n + 1)) e)
        (orderedFaceTuple e x) =
      0
  exact
    partitionAtomIndicator_of_not_mem
      (C.partition (Fin.last (n + 1)) e)
      (A.atom (Fin.last (n + 1)) e) he

theorem partialConfigurationWeight_univ_le_patternWeight
    {G : Type*} [Fintype G] [DecidableEq G]
    {k n : ℕ}
    (H : OrderedPattern G k (n + 1))
    {C : OrderedPartitionComplex G k (n + 1)}
    (hC : OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H))
    (A : ClosedOrderedAtomConfiguration G k (n + 1) C)
    (hA : H.IsOccurrence A.witness)
    (x : Fin k → G) :
    partialConfigurationWeight A Finset.univ x ≤
      H.toWeighted.patternWeight x := by
  by_cases hx : H.IsOccurrence x
  · rw [H.toWeighted_patternWeight_of_occurrence hx]
    exact partialConfigurationWeight_le_one
      A Finset.univ x
  · rw [H.toWeighted_patternWeight_of_not_occurrence hx,
      partialConfigurationWeight_univ_eq_zero_of_not_occurrence
        H hC A hA hx]

theorem fullConfigurationCount_le_patternCount
    {G : Type*} [Fintype G] [DecidableEq G]
    {k n : ℕ}
    (H : OrderedPattern G k (n + 1))
    {C : OrderedPartitionComplex G k (n + 1)}
    (hC : OrderedFacePartitionRefines C.topLayer
      (orderedPatternTopPartition H))
    (A : ClosedOrderedAtomConfiguration G k (n + 1) C)
    (hA : H.IsOccurrence A.witness) :
    fullConfigurationCount A ≤
      H.toWeighted.patternCount := by
  unfold fullConfigurationCount partialConfigurationCount
    WeightedOrderedPattern.patternCount
  exact mean_mono
    (partialConfigurationWeight_univ_le_patternWeight
      H hC A hA)

theorem orderedBadBaseDeletionFamily_isCover_of_good_count
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k n : ℕ} (hrk : n + 1 ≤ k)
    (H : OrderedPattern G k (n + 1))
    (P : OrderedCoarseFineComplex G k (n + 1))
    (hinitial :
      P.fine.Refines (orderedPatternInitialComplex H))
    (α β : ℕ → ℝ) (c : ℝ)
    (hcount : H.toWeighted.patternCount < c)
    (hgoodCount :
      ∀ A : ClosedOrderedAtomConfiguration
          G k (n + 1) P.fine,
        A.IsGood P.fine P.coarse α β →
          c ≤ fullConfigurationCount A) :
    H.IsCover
      (orderedBadBaseDeletionFamily
        P.fine P.coarse α β) := by
  intro x hx
  by_contra hsurvives
  push Not at hsurvives
  let A :
      ClosedOrderedAtomConfiguration
        G k (n + 1) P.fine :=
    ClosedOrderedAtomConfiguration.ofTuple P.fine x
  have hgood :
      A.IsGood P.fine P.coarse α β := by
    exact
      ClosedOrderedAtomConfiguration.isGood_of_avoids_topBadBaseDeletion
        hrk P.fine P.coarse x α β hsurvives
  have hcA : c ≤ fullConfigurationCount A :=
    hgoodCount A hgood
  have htop :
      OrderedFacePartitionRefines P.fine.topLayer
        (orderedPatternTopPartition H) :=
    orderedPatternTopPartition_refines_of_complex_refines_initial
      H hinitial
  have hAH :
      fullConfigurationCount A ≤
        H.toWeighted.patternCount := by
    exact fullConfigurationCount_le_patternCount
      H htop A ((H.mem_occurrenceFinset x).1 hx)
  linarith

theorem orderedBadBaseDeletionFamily_isCover
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k n : ℕ} (hrk : n + 1 ≤ k)
    (H : OrderedPattern G k (n + 1))
    (P : OrderedCoarseFineComplex G k (n + 1))
    (hinitial :
      P.fine.Refines (orderedPatternInitialComplex H))
    (α β : ℕ → ℝ)
    (ε : OrderedRegularityTolerance (n + 1))
    (hregular :
      IsFullyPreliminaryOrderedRegular P.fine ε)
    {ρ η δ : ℝ}
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hα : ∀ m, ρ ≤ α m)
    (hε : ∀ j, ε j ≤ η)
    (hβ0 : ∀ m, 0 ≤ β m)
    (hβδ : ∀ m, β m ≤ δ ^ 2)
    (hcount :
      H.toWeighted.patternCount <
        ρ ^ Fintype.card
            (PositiveOrderedFace k (n + 1)) -
          (Fintype.card
              (PositiveOrderedFace k (n + 1)) : ℝ) *
            (η + δ)) :
    H.IsCover
      (orderedBadBaseDeletionFamily
        P.fine P.coarse α β) := by
  apply orderedBadBaseDeletionFamily_isCover_of_good_count
    hrk H P hinitial α β
    (ρ ^ Fintype.card
        (PositiveOrderedFace k (n + 1)) -
      (Fintype.card
          (PositiveOrderedFace k (n + 1)) : ℝ) *
        (η + δ))
    hcount
  intro A hgood
  exact fullConfigurationCount_lower_bound
    P A α β hgood ε hregular
    hρ hη hδ hα hε hβ0 hβδ

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace OrderedCoarseFineComplex

noncomputable def sourceFullAtomDefectSq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    (x : Fin (e.lowerRank.1 + 1) → G) : ℝ :=
  atomBoundaryDefectSq
    (orderedBoundaryPartition
      (positiveFaceLowerLayer P.fine e) e.face)
    (orderedBoundaryPartition
      (positiveFaceLowerLayer P.coarse e) e.face)
    upper a x

theorem sourceFullAtomDefectSq_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    0 ≤ P.sourceFullAtomDefectSq e upper a x := by
  exact atomBoundaryDefectSq_nonneg _ _ upper a x

noncomputable def sourceFullLargeDefectBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts) (β : ℝ) :
    Finset (Fin (e.lowerRank.1 + 1) → G) :=
  largeAverageBaseSupport
    (orderedFullLowerBoundaryPartition P.coarse e)
    (P.sourceFullAtomDefectSq e upper a) β

@[simp]
theorem mem_sourceFullLargeDefectBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts) (β : ℝ)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    x ∈ P.sourceFullLargeDefectBaseSupport e upper a β ↔
      β <
        conditionalMean
          (orderedFullLowerBoundaryPartition P.coarse e)
          (P.sourceFullAtomDefectSq e upper a) x := by
  exact
    mem_largeAverageBaseSupport
      (orderedFullLowerBoundaryPartition P.coarse e)
      (P.sourceFullAtomDefectSq e upper a) β x

theorem mul_mean_indicator_sourceFullLargeDefectBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    {β : ℝ} (hβ : 0 ≤ β) :
    β * mean (finsetIndicator
        (P.sourceFullLargeDefectBaseSupport e upper a β)) ≤
      mean (P.sourceFullAtomDefectSq e upper a) := by
  exact
    mul_mean_indicator_largeAverageBaseSupport_le
      (orderedFullLowerBoundaryPartition P.coarse e)
      (P.sourceFullAtomDefectSq e upper a)
      (P.sourceFullAtomDefectSq_nonneg e upper a)
      hβ

theorem mul_mean_indicator_sourceFullLargeDefectBaseSupport_le_atomEnergy_sub
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    {β : ℝ} (hβ : 0 ≤ β) :
    β * mean (finsetIndicator
        (P.sourceFullLargeDefectBaseSupport e upper a β)) ≤
      orderedAtomEnergy
          (positiveFaceLowerLayer P.fine e) e.face upper -
        orderedAtomEnergy
          (positiveFaceLowerLayer P.coarse e) e.face upper := by
  refine
    (P.mul_mean_indicator_sourceFullLargeDefectBaseSupport_le
      e upper a hβ).trans ?_
  change
    mean
        (atomBoundaryDefectSq
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.fine e) e.face)
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.coarse e) e.face)
          upper a) ≤
      partitionAtomEnergy
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.fine e) e.face) upper -
        partitionAtomEnergy
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.coarse e) e.face) upper
  exact
    mean_atomBoundaryDefectSq_le_atomEnergy_sub
      (orderedBoundaryPartition_mono
        (fun f => P.refines e.lowerRank.castSucc f) e.face)
      upper a

theorem mean_indicator_sourceFullLargeDefectBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    {β : ℝ} (hβ : 0 < β) :
    mean (finsetIndicator
        (P.sourceFullLargeDefectBaseSupport e upper a β)) ≤
      mean (P.sourceFullAtomDefectSq e upper a) / β := by
  apply (le_div_iff₀ hβ).2
  simpa [mul_comm] using
    P.mul_mean_indicator_sourceFullLargeDefectBaseSupport_le
      e upper a hβ.le

theorem orderedAtomEnergy_sub_eq_sum_mean_sourceFullAtomDefectSq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G)) :
    orderedAtomEnergy
          (positiveFaceLowerLayer P.fine e) e.face upper -
        orderedAtomEnergy
          (positiveFaceLowerLayer P.coarse e) e.face upper =
      ∑ a : upper.parts,
        mean (P.sourceFullAtomDefectSq e upper a) := by
  rw [orderedAtomEnergy_sub_eq_sum_mean_sq
    (fine := positiveFaceLowerLayer P.fine e)
    (coarse := positiveFaceLowerLayer P.coarse e)
    (fun f => P.refines e.lowerRank.castSucc f)
    e.face upper]
  rfl

noncomputable def sourceFullAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts) (α β : ℝ) :
    Finset (Fin (e.lowerRank.1 + 1) → G) :=
  smallAverageBaseSupport
      (orderedBoundaryPartition
        (positiveFaceLowerLayer P.coarse e) e.face)
      (partitionAtomIndicator upper a) α ∪
    P.sourceFullLargeDefectBaseSupport e upper a β

@[simp]
theorem mem_sourceFullAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts) (α β : ℝ)
    (x : Fin (e.lowerRank.1 + 1) → G) :
    x ∈ P.sourceFullAtomBadBaseSupport e upper a α β ↔
      conditionalMean
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.coarse e) e.face)
          (partitionAtomIndicator upper a) x < α ∨
        β <
          conditionalMean
            (orderedFullLowerBoundaryPartition P.coarse e)
            (P.sourceFullAtomDefectSq e upper a) x := by
  rw [sourceFullAtomBadBaseSupport, Finset.mem_union,
    mem_smallAverageBaseSupport,
    P.mem_sourceFullLargeDefectBaseSupport]

theorem mean_indicator_atom_inter_sourceFullAtomBadBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (a : upper.parts)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (a.1 ∩ P.sourceFullAtomBadBaseSupport
          e upper a α β)) ≤
      α + mean (P.sourceFullAtomDefectSq e upper a) / β := by
  calc
    mean (finsetIndicator
        (a.1 ∩ P.sourceFullAtomBadBaseSupport
          e upper a α β)) ≤
        mean (finsetIndicator
          (a.1 ∩
            smallAverageBaseSupport
              (orderedBoundaryPartition
                (positiveFaceLowerLayer P.coarse e) e.face)
              (partitionAtomIndicator upper a) α)) +
          mean (finsetIndicator
            (P.sourceFullLargeDefectBaseSupport
              e upper a β)) := by
      exact
        mean_indicator_inter_union_le_add
          a.1
          (smallAverageBaseSupport
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.coarse e) e.face)
            (partitionAtomIndicator upper a) α)
          (P.sourceFullLargeDefectBaseSupport e upper a β)
    _ ≤
        α + mean (P.sourceFullAtomDefectSq e upper a) / β :=
      add_le_add
        (mean_indicator_inter_smallAverageBaseSupport_le
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.coarse e) e.face)
          a.1 hα)
        (P.mean_indicator_sourceFullLargeDefectBaseSupport_le
          e upper a hβ)

noncomputable def sourceFullOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (α β : ℝ) :
    Finset (Fin (e.lowerRank.1 + 1) → G) := by
  classical
  exact
    (Finset.univ : Finset upper.parts).biUnion fun a =>
      a.1 ∩ P.sourceFullAtomBadBaseSupport e upper a α β

@[simp]
theorem mem_sourceFullOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    (α β : ℝ) (x : Fin (e.lowerRank.1 + 1) → G) :
    x ∈ P.sourceFullOwnAtomBadBaseSupport e upper α β ↔
      x ∈ P.sourceFullAtomBadBaseSupport e upper
        (partitionAtomAt upper x) α β := by
  classical
  constructor
  · intro hx
    rw [sourceFullOwnAtomBadBaseSupport] at hx
    obtain ⟨a, _ha, hxpart⟩ :=
      Finset.mem_biUnion.mp hx
    have hxa : x ∈ a.1 :=
      (Finset.mem_inter.mp hxpart).1
    have hbad :
        x ∈ P.sourceFullAtomBadBaseSupport
          e upper a α β :=
      (Finset.mem_inter.mp hxpart).2
    have hcanonical : partitionAtomAt upper x = a :=
      (partitionAtomAt_eq_iff_mem upper x a).2 hxa
    simpa [hcanonical] using hbad
  · intro hbad
    rw [sourceFullOwnAtomBadBaseSupport]
    apply Finset.mem_biUnion.mpr
    refine ⟨partitionAtomAt upper x, Finset.mem_univ _, ?_⟩
    exact Finset.mem_inter.mpr
      ⟨upper.mem_part (Finset.mem_univ x), hbad⟩

theorem mean_indicator_sourceFullOwnAtomBadBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (upper : FacePartition (Fin (e.lowerRank.1 + 1) → G))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (P.sourceFullOwnAtomBadBaseSupport
          e upper α β)) ≤
      (FacePartition.complexity upper : ℝ) * α +
        (orderedAtomEnergy
            (positiveFaceLowerLayer P.fine e) e.face upper -
          orderedAtomEnergy
            (positiveFaceLowerLayer P.coarse e) e.face upper) / β := by
  calc
    mean (finsetIndicator
        (P.sourceFullOwnAtomBadBaseSupport
          e upper α β)) ≤
        ∑ a : upper.parts,
          mean (finsetIndicator
            (a.1 ∩ P.sourceFullAtomBadBaseSupport
              e upper a α β)) := by
      exact
        mean_finsetIndicator_biUnion_le_sum
          (Finset.univ : Finset upper.parts)
          (fun a =>
            a.1 ∩ P.sourceFullAtomBadBaseSupport
              e upper a α β)
    _ ≤
        ∑ a : upper.parts,
          (α + mean
            (P.sourceFullAtomDefectSq e upper a) / β) := by
      apply Finset.sum_le_sum
      intro a _ha
      exact
        P.mean_indicator_atom_inter_sourceFullAtomBadBaseSupport_le
          e upper a hα hβ
    _ =
        (FacePartition.complexity upper : ℝ) * α +
          (orderedAtomEnergy
              (positiveFaceLowerLayer P.fine e) e.face upper -
            orderedAtomEnergy
              (positiveFaceLowerLayer P.coarse e) e.face upper) / β := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      rw [Fintype.card_coe]
      rw [← P.orderedAtomEnergy_sub_eq_sum_mean_sourceFullAtomDefectSq
        e upper]
      rfl

noncomputable def sourceFullCoarseOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (α β : ℝ) :
    Finset (Fin (e.lowerRank.1 + 1) → G) :=
  P.sourceFullOwnAtomBadBaseSupport e
    (P.coarse.partition e.lowerRank.succ e.face) α β

@[simp]
theorem mem_sourceFullCoarseOwnAtomBadBaseSupport
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    (α β : ℝ) (x : Fin (e.lowerRank.1 + 1) → G) :
    x ∈ P.sourceFullCoarseOwnAtomBadBaseSupport e α β ↔
      x ∈ P.sourceFullAtomBadBaseSupport e
        (P.coarse.partition e.lowerRank.succ e.face)
        (partitionAtomAt
          (P.coarse.partition e.lowerRank.succ e.face) x)
        α β := by
  exact
    P.mem_sourceFullOwnAtomBadBaseSupport e
      (P.coarse.partition e.lowerRank.succ e.face) α β x

theorem mean_indicator_sourceFullCoarseOwnAtomBadBaseSupport_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : PositiveOrderedFace k r)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) :
    mean (finsetIndicator
        (P.sourceFullCoarseOwnAtomBadBaseSupport e α β)) ≤
      (FacePartition.complexity
          (P.coarse.partition e.lowerRank.succ e.face) : ℝ) * α +
        P.coarseUpperFaceAtomEnergyGap
          e.lowerRank e.face / β := by
  unfold sourceFullCoarseOwnAtomBadBaseSupport
    coarseUpperFaceAtomEnergyGap
  exact
    P.mean_indicator_sourceFullOwnAtomBadBaseSupport_le
      e (P.coarse.partition e.lowerRank.succ e.face) hα hβ

end OrderedCoarseFineComplex

theorem sourceFullMixedDefect_eq_orderedAtomBoundaryDefect_of_mem
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (y : Fin (e.lowerRank.1 + 1) → G)
    (hy :
      y ∈
        (orderedFullLowerBoundaryPartition P.coarse e).part
          (orderedFaceTuple e.face A.witness)) :
    sourceFullMixedDefect P A e y =
      orderedAtomBoundaryDefect
        (positiveFaceLowerLayer P.fine e)
        (positiveFaceLowerLayer P.coarse e)
        e.face
        (P.coarse.partition e.lowerRank.succ e.face)
        (A.atom e.lowerRank.succ e.face) y := by
  have himmediate :
      y ∈
        (orderedBoundaryPartition
          (positiveFaceLowerLayer P.coarse e) e.face).part
          (orderedFaceTuple e.face A.witness) :=
    FacePartition.part_subset_of_le
      (orderedFullLowerBoundaryPartition_le_immediate
        P.coarse e)
      (orderedFaceTuple e.face A.witness) hy
  have hindicator :
      mixedConfigurationBoundaryIndicator P A e y = 1 := by
    unfold mixedConfigurationBoundaryIndicator
    exact partitionAtomIndicator_of_mem _ _ himmediate
  have h :=
    mixedConfigurationDefect_mul_boundaryIndicator P A e y
  rw [hindicator, mul_one, mul_one] at h
  simpa [sourceFullMixedDefect] using h

theorem conditionalMean_sourceFullMixedDefect_sq_eq
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r) :
    conditionalMean
        (orderedFullLowerBoundaryPartition P.coarse e)
        (fun y => sourceFullMixedDefect P A e y ^ 2)
        (orderedFaceTuple e.face A.witness) =
      conditionalMean
        (orderedFullLowerBoundaryPartition P.coarse e)
        (P.sourceFullAtomDefectSq e
          (P.coarse.partition e.lowerRank.succ e.face)
          (A.atom e.lowerRank.succ e.face))
        (orderedFaceTuple e.face A.witness) := by
  unfold conditionalMean
  apply Finset.expect_congr rfl
  intro y hy
  rw [sourceFullMixedDefect_eq_orderedAtomBoundaryDefect_of_mem
    P A e y hy]
  rfl

namespace ClosedOrderedAtomConfiguration

def AvoidsSourceFullBadBases
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ) : Prop :=
  ∀ e : PositiveOrderedFace k r,
    orderedFaceTuple e.face A.witness ∉
      P.sourceFullCoarseOwnAtomBadBaseSupport e
        (α e.rank) (β e.rank)

theorem sourceFullMixedGoodAtFace_of_not_mem_badBase
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (e : PositiveOrderedFace k r)
    (α β : ℝ)
    (havoid :
      orderedFaceTuple e.face A.witness ∉
        P.sourceFullCoarseOwnAtomBadBaseSupport e α β) :
    SourceFullMixedGoodAtFace P A e α β := by
  let upper :=
    P.coarse.partition e.lowerRank.succ e.face
  let a : upper.parts :=
    A.atom e.lowerRank.succ e.face
  let x : Fin (e.lowerRank.1 + 1) → G :=
    orderedFaceTuple e.face A.witness
  have hcanonical :
      partitionAtomAt upper x = a := by
    exact (A.atom_eq_partitionAtomAt
      e.lowerRank.succ e.face).symm
  have hlocal :
      x ∉ P.sourceFullAtomBadBaseSupport
        e upper a α β := by
    intro hbad
    apply havoid
    apply
      (P.mem_sourceFullCoarseOwnAtomBadBaseSupport
        e α β x).2
    change
      x ∈ P.sourceFullAtomBadBaseSupport
        e upper (partitionAtomAt upper x) α β
    rw [hcanonical]
    exact hbad
  have hlow :
      x ∉
        smallAverageBaseSupport
          (orderedBoundaryPartition
            (positiveFaceLowerLayer P.coarse e) e.face)
          (partitionAtomIndicator upper a) α := by
    intro h
    exact hlocal (Finset.mem_union_left _ h)
  have hlarge :
      x ∉
        P.sourceFullLargeDefectBaseSupport
          e upper a β := by
    intro h
    exact hlocal (Finset.mem_union_right _ h)
  constructor
  · have hdensity :
        α ≤
          conditionalMean
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.coarse e) e.face)
            (partitionAtomIndicator upper a) x :=
      not_lt.mp fun h =>
        hlow
          ((mem_smallAverageBaseSupport
            (orderedBoundaryPartition
              (positiveFaceLowerLayer P.coarse e) e.face)
            (partitionAtomIndicator upper a) α x).2 h)
    simpa [sourceFullMixedCoarseDensity,
      mixedConfigurationCoarseDensity, upper, a, x,
      orderedBoundaryStructured] using hdensity
  · rw [conditionalMean_sourceFullMixedDefect_sq_eq P A e]
    have hdefect :
        conditionalMean
            (orderedFullLowerBoundaryPartition P.coarse e)
            (P.sourceFullAtomDefectSq e upper a) x ≤
          β :=
      not_lt.mp fun h =>
        hlarge
          ((P.mem_sourceFullLargeDefectBaseSupport
            e upper a β x).2 h)
    simpa [upper, a, x] using hdefect

theorem isSourceFullMixedGood_of_avoids_badBases
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (A : ClosedOrderedAtomConfiguration G k r P.coarse)
    (α β : ℕ → ℝ)
    (havoid : A.AvoidsSourceFullBadBases P α β) :
    A.IsSourceFullMixedGood P α β := by
  intro e
  exact
    A.sourceFullMixedGoodAtFace_of_not_mem_badBase
      P e (α e.rank) (β e.rank) (havoid e)

end ClosedOrderedAtomConfiguration

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

namespace OrderedCoarseFineComplex

noncomputable def sourceFullTopBadBaseDeletion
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
        (P.sourceFullCoarseOwnAtomBadBaseSupport
          ({ lowerRank := q.1
             face := q.2.trans e } : PositiveOrderedFace k r)
          (α (q.1.1 + 1))
          (β (q.1.1 + 1)))

noncomputable def sourceFullBadBaseDeletionFamily
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ) :
    OrderedPattern.DeletionFamily (G := G) k r :=
  fun e => P.sourceFullTopBadBaseDeletion e α β

theorem mean_indicator_sourceFullTopBadBaseDeletion_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (e : OrderedFace k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1)) :
    mean (finsetIndicator
        (P.sourceFullTopBadBaseDeletion e α β)) ≤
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
        (P.sourceFullTopBadBaseDeletion e α β)) ≤
        ∑ q : OrderedPositiveSubface r,
          mean (finsetIndicator
            (orderedFacePullbackFinset q.2
              (P.sourceFullCoarseOwnAtomBadBaseSupport
                ({ lowerRank := q.1
                   face := q.2.trans e } :
                  PositiveOrderedFace k r)
                (α (q.1.1 + 1))
                (β (q.1.1 + 1))))) := by
      exact
        mean_finsetIndicator_biUnion_le_sum
          (Finset.univ : Finset (OrderedPositiveSubface r))
          (fun q =>
            orderedFacePullbackFinset q.2
              (P.sourceFullCoarseOwnAtomBadBaseSupport
                ({ lowerRank := q.1
                   face := q.2.trans e } :
                  PositiveOrderedFace k r)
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
        P.mean_indicator_sourceFullCoarseOwnAtomBadBaseSupport_le
          ({ lowerRank := q.1
             face := q.2.trans e } : PositiveOrderedFace k r)
          (hα q.1.1) (hβ q.1.1)

theorem faceDeletionDensity_sourceFullBadBaseDeletionFamily_le
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1))
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (P.sourceFullBadBaseDeletionFamily α β) e ≤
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
          (P.sourceFullBadBaseDeletionFamily α β) e =
        mean (finsetIndicator
          (P.sourceFullTopBadBaseDeletion e α β)) by
    unfold OrderedPattern.faceDeletionDensity
      sourceFullBadBaseDeletionFamily
    rw [mean_finsetIndicator]]
  exact
    P.mean_indicator_sourceFullTopBadBaseDeletion_le
      e α β hα hβ

theorem faceDeletionDensity_sourceFullBadBaseDeletionFamily_le_fineGap
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r)
    (α β : ℕ → ℝ)
    (hα : ∀ j, 0 ≤ α (j + 1))
    (hβ : ∀ j, 0 < β (j + 1))
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (P.sourceFullBadBaseDeletionFamily α β) e ≤
      ∑ q : OrderedPositiveSubface r,
        ((FacePartition.complexity
            (P.coarse.partition q.1.succ
              (q.2.trans e)) : ℝ) *
            α (q.1.1 + 1) +
          ((FacePartition.complexity
              (P.fine.partition q.1.succ
                (q.2.trans e)) : ℝ) *
            P.faceAtomEnergyGap q.1 (q.2.trans e)) /
            β (q.1.1 + 1)) := by
  calc
    OrderedPattern.faceDeletionDensity
        (P.sourceFullBadBaseDeletionFamily α β) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            P.coarseUpperFaceAtomEnergyGap
                q.1 (q.2.trans e) /
              β (q.1.1 + 1)) :=
      P.faceDeletionDensity_sourceFullBadBaseDeletionFamily_le
        α β hα hβ e
    _ ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) *
              α (q.1.1 + 1) +
            ((FacePartition.complexity
                (P.fine.partition q.1.succ
                  (q.2.trans e)) : ℝ) *
              P.faceAtomEnergyGap q.1 (q.2.trans e)) /
              β (q.1.1 + 1)) := by
      apply Finset.sum_le_sum
      intro q _hq
      exact add_le_add
        (le_refl _)
        (div_le_div_of_nonneg_right
          (P.coarseUpperFaceAtomEnergyGap_le
            q.1 (q.2.trans e))
          (hβ q.1.1).le)

theorem faceDeletionDensity_sourceFullBadBaseDeletionFamily_constant_le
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
        (P.sourceFullBadBaseDeletionFamily
          (fun _ => α) (fun _ => β)) e ≤
      (Fintype.card (OrderedPositiveSubface r) : ℝ) *
        ((coarseBound : ℝ) * α +
          (fineBound : ℝ) * P.totalAtomEnergyGap / β) := by
  calc
    OrderedPattern.faceDeletionDensity
        (P.sourceFullBadBaseDeletionFamily
          (fun _ => α) (fun _ => β)) e ≤
        ∑ q : OrderedPositiveSubface r,
          ((FacePartition.complexity
              (P.coarse.partition q.1.succ
                (q.2.trans e)) : ℝ) * α +
            ((FacePartition.complexity
                (P.fine.partition q.1.succ
                  (q.2.trans e)) : ℝ) *
              P.faceAtomEnergyGap q.1 (q.2.trans e)) / β) := by
      exact
        P.faceDeletionDensity_sourceFullBadBaseDeletionFamily_le_fineGap
          (fun _ => α) (fun _ => β)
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
              P.faceAtomEnergyGap q.1 (q.2.trans e) ≤
              (fineBound : ℝ) *
                P.faceAtomEnergyGap q.1 (q.2.trans e) :=
            mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr
                (hfine q.1.succ (q.2.trans e)))
              (P.faceAtomEnergyGap_nonneg
                q.1 (q.2.trans e))
          _ ≤
              (fineBound : ℝ) * P.totalAtomEnergyGap :=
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

theorem isSourceFullMixedGood_of_avoids_sourceFullTopBadBaseDeletion
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ} (hrk : r ≤ k)
    (P : OrderedCoarseFineComplex G k r)
    (x : Fin k → G) (α β : ℕ → ℝ)
    (havoid :
      ∀ e : OrderedFace k r,
        orderedFaceTuple e x ∉
          P.sourceFullTopBadBaseDeletion e α β) :
    (ClosedOrderedAtomConfiguration.ofTuple
      P.coarse x).IsSourceFullMixedGood P α β := by
  apply
    (ClosedOrderedAtomConfiguration.ofTuple
      P.coarse x).isSourceFullMixedGood_of_avoids_badBases
      P α β
  intro f hbad
  obtain ⟨e, d, hde⟩ :=
    exists_orderedFace_factor_through
      (Nat.succ_le_iff.mpr f.lowerRank.2) hrk f.face
  apply havoid e
  rw [OrderedCoarseFineComplex.sourceFullTopBadBaseDeletion]
  apply Finset.mem_biUnion.mpr
  refine ⟨⟨f.lowerRank, d⟩, Finset.mem_univ _, ?_⟩
  rw [mem_orderedFacePullbackFinset]
  change
    orderedFaceTuple (d.trans e) x ∈
      P.sourceFullCoarseOwnAtomBadBaseSupport
        ({ lowerRank := f.lowerRank
           face := d.trans e } : PositiveOrderedFace k r)
        (α (f.lowerRank.1 + 1))
        (β (f.lowerRank.1 + 1))
  rw [hde]
  exact hbad

end ClosedOrderedAtomConfiguration

theorem sourceFullBadBaseDeletionFamily_isCover_of_sourceFullMixedGood_count
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k n : ℕ} (hrk : n + 1 ≤ k)
    (H : OrderedPattern G k (n + 1))
    (P : OrderedCoarseFineComplex G k (n + 1))
    (hinitial :
      P.coarse.Refines (orderedPatternInitialComplex H))
    (α β : ℕ → ℝ) (c : ℝ)
    (hcount : H.toWeighted.patternCount < c)
    (hgoodCount :
      ∀ A : ClosedOrderedAtomConfiguration
          G k (n + 1) P.coarse,
        A.IsSourceFullMixedGood P α β →
          c ≤ fullConfigurationCount A) :
    H.IsCover
      (P.sourceFullBadBaseDeletionFamily α β) := by
  intro x hx
  by_contra hsurvives
  push Not at hsurvives
  let A :
      ClosedOrderedAtomConfiguration
        G k (n + 1) P.coarse :=
    ClosedOrderedAtomConfiguration.ofTuple P.coarse x
  have hgood : A.IsSourceFullMixedGood P α β := by
    exact
      ClosedOrderedAtomConfiguration.isSourceFullMixedGood_of_avoids_sourceFullTopBadBaseDeletion
        hrk P x α β hsurvives
  have hcA : c ≤ fullConfigurationCount A :=
    hgoodCount A hgood
  have htop :
      OrderedFacePartitionRefines P.coarse.topLayer
        (orderedPatternTopPartition H) :=
    orderedPatternTopPartition_refines_of_complex_refines_initial
      H hinitial
  have hAH :
      fullConfigurationCount A ≤
        H.toWeighted.patternCount :=
    fullConfigurationCount_le_patternCount
      H htop A ((H.mem_occurrenceFinset x).1 hx)
  linarith

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.CoarseTargetRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

structure CoarseTargetOrderedComplexRegularityCertificate
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ) where
  index : Fin r → ℕ
  coarse : OrderedPartitionComplex G k r
  fine : OrderedPartitionComplex G k r
  refines : fine.Refines coarse
  coarse_refines_initial : coarse.Refines initial
  coarse_topLayer_eq :
    coarse.topLayer = initial.topLayer
  fine_topLayer_eq :
    fine.topLayer = initial.topLayer
  index_lt : ∀ j, index j < length j
  mixedRegular :
    ∀ j : Fin r,
      IsPreliminaryOrderedRegular
        (fine.partition j.castSucc)
        (coarse.partition j.succ)
        (ε j (index j))
  gap_nonneg :
    ∀ j : Fin r,
      0 ≤
        orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (coarse.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (coarse.partition j.succ)
  gap_le :
    ∀ j : Fin r,
      orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (coarse.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (coarse.partition j.succ) ≤
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ)
  coarse_complexity :
    ∀ (j : Fin r) (e : OrderedFace k j.1),
      FacePartition.complexity
          (coarse.partition j.castSucc e) ≤
        fixedUpperLayerComplexityFactor
            j.1 (budget j) (index j) *
          FacePartition.complexity
            (initial.partition j.castSucc e)
  fine_complexity :
    ∀ (j : Fin r) (e : OrderedFace k j.1),
      FacePartition.complexity
          (fine.partition j.castSucc e) ≤
        fixedUpperLayerComplexityFactor
            j.1 (budget j) (index j + 1) *
          FacePartition.complexity
            (initial.partition j.castSucc e)

namespace CoarseTargetOrderedComplexRegularityCertificate

def toCoarseFine
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : CoarseTargetOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    OrderedCoarseFineComplex G k r where
  coarse := R.coarse
  fine := R.fine
  refines := R.refines

theorem fine_refines_initial
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : CoarseTargetOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    R.fine.Refines initial :=
  OrderedPartitionComplex.Refines.trans
    R.refines R.coarse_refines_initial

end CoarseTargetOrderedComplexRegularityCertificate

theorem CoarseTargetOrderedComplexRegularityCertificate.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j) :
    Nonempty
      (CoarseTargetOrderedComplexRegularityCertificate
        G k r initial ε budget length) := by
  induction r with
  | zero =>
      let index : Fin 0 → ℕ := fun j => Fin.elim0 j
      refine ⟨{
        index := index
        coarse := initial
        fine := initial
        refines :=
          OrderedPartitionComplex.Refines.refl initial
        coarse_refines_initial :=
          OrderedPartitionComplex.Refines.refl initial
        coarse_topLayer_eq := rfl
        fine_topLayer_eq := rfl
        index_lt := ?_
        mixedRegular := ?_
        gap_nonneg := ?_
        gap_le := ?_
        coarse_complexity := ?_
        fine_complexity := ?_ }⟩
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
      · intro j
        exact Fin.elim0 j
  | succ r ih =>
      let lowerInitial :
          OrderedFacePartitionSystem G k r :=
        initial.dropTop.topLayer
      let upper :
          OrderedFacePartitionSystem G k (r + 1) :=
        initial.topLayer
      have hεtop :
          ∀ n, 0 ≤ ε (Fin.last r) n :=
        fun n => hε (Fin.last r) n
      have hlongTop :
          ∀ n,
            (Fintype.card
              (OrderedFace k (r + 1)) : ℝ) <
              (budget (Fin.last r) n : ℝ) *
                (ε (Fin.last r) n) ^ 2 := by
        intro n
        have h := hlong (Fin.last r) n
        change
          (Fintype.card
            (OrderedFace k (r + 1)) : ℝ) <
            (budget (Fin.last r) n : ℝ) *
              (ε (Fin.last r) n) ^ 2 at h
        exact h
      let topChoice :=
        chosenFixedUpperLayerCoarseFine
          lowerInitial upper
          (ε (Fin.last r))
          (budget (Fin.last r))
          hεtop hlongTop
          (length (Fin.last r))
          (hlength (Fin.last r))
      let prepared :
          OrderedPartitionComplex G k r :=
        initial.dropTop.withTopLayer topChoice.coarse
      let εlower : (j : Fin r) → ℕ → ℝ :=
        fun j => ε j.castSucc
      let budgetLower : (j : Fin r) → ℕ → ℕ :=
        fun j => budget j.castSucc
      let lengthLower : Fin r → ℕ :=
        fun j => length j.castSucc
      have hεlower :
          ∀ j n, 0 ≤ εlower j n :=
        fun j n => hε j.castSucc n
      have hlongLower :
          ∀ j n,
            (Fintype.card
              (OrderedFace k (j.1 + 1)) : ℝ) <
              (budgetLower j n : ℝ) *
                (εlower j n) ^ 2 :=
        fun j n => hlong j.castSucc n
      have hlengthLower :
          ∀ j, 0 < lengthLower j :=
        fun j => hlength j.castSucc
      obtain ⟨lowerCertificate⟩ :=
        ih prepared εlower budgetLower lengthLower
          hεlower hlongLower hlengthLower
      let coarsePrefix :
          OrderedPartitionComplex G k r :=
        lowerCertificate.coarse
      let finePrefix :
          OrderedPartitionComplex G k r :=
        lowerCertificate.fine.withTopLayer topChoice.fine
      let coarse :
          OrderedPartitionComplex G k (r + 1) :=
        coarsePrefix.appendTop upper
      let fine :
          OrderedPartitionComplex G k (r + 1) :=
        finePrefix.appendTop upper
      let index : Fin (r + 1) → ℕ :=
        fun j =>
          Fin.lastCases topChoice.index
            lowerCertificate.index j
      have hlowerFineTop :
          lowerCertificate.fine.topLayer =
            topChoice.coarse := by
        calc
          lowerCertificate.fine.topLayer =
              prepared.topLayer :=
            lowerCertificate.fine_topLayer_eq
          _ = topChoice.coarse :=
            OrderedPartitionComplex.topLayer_withTopLayer
              initial.dropTop topChoice.coarse
      have hlowerCoarseTop :
          lowerCertificate.coarse.topLayer =
            topChoice.coarse := by
        calc
          lowerCertificate.coarse.topLayer =
              prepared.topLayer :=
            lowerCertificate.coarse_topLayer_eq
          _ = topChoice.coarse :=
            OrderedPartitionComplex.topLayer_withTopLayer
              initial.dropTop topChoice.coarse
      refine ⟨{
        index := index
        coarse := coarse
        fine := fine
        refines := ?_
        coarse_refines_initial := ?_
        coarse_topLayer_eq := ?_
        fine_topLayer_eq := ?_
        index_lt := ?_
        mixedRegular := ?_
        gap_nonneg := ?_
        gap_le := ?_
        coarse_complexity := ?_
        fine_complexity := ?_ }⟩
      · have hprefix :
            finePrefix.Refines coarsePrefix := by
          intro q e
          cases q using Fin.lastCases with
          | last =>
              simp only [finePrefix, coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_last]
              change OrderedFace k r at e
              have heq :
                  lowerCertificate.coarse.partition
                      (Fin.last r) e =
                    topChoice.coarse e :=
                congrFun hlowerCoarseTop e
              rw [heq]
              exact topChoice.refines e
          | cast i =>
              simp only [finePrefix, coarsePrefix,
                OrderedPartitionComplex.withTopLayer,
                Fin.lastCases_castSucc]
              exact lowerCertificate.refines
                i.castSucc e
        exact OrderedPartitionComplex.appendTop_refines
          hprefix
          (OrderedFacePartitionRefines.refl upper)
      · have hprepared :
            prepared.Refines initial.dropTop := by
          exact OrderedPartitionComplex.withTopLayer_refines
            initial.dropTop topChoice.coarse
            (by
              simpa only [lowerInitial] using
                topChoice.coarse_refines_initial)
        have hprefix :
            coarsePrefix.Refines initial.dropTop :=
          OrderedPartitionComplex.Refines.trans
            lowerCertificate.coarse_refines_initial
            hprepared
        have happend :=
          OrderedPartitionComplex.appendTop_refines
            hprefix
            (OrderedFacePartitionRefines.refl upper)
        simpa [coarse, coarsePrefix, upper] using happend
      · simp [coarse, upper]
      · simp [fine, upper]
      · intro q
        cases q using Fin.lastCases with
        | last =>
            simpa [index] using topChoice.index_lt
        | cast i =>
            simpa [index, lengthLower] using
              lowerCertificate.index_lt i
      · intro q
        cases q using Fin.lastCases with
        | last =>
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last, Fin.succ_last,
              index, Fin.lastCases_last]
            exact topChoice.fine_regular
        | cast i =>
            have hregular :=
              lowerCertificate.mixedRegular i
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc, Fin.succ_castSucc,
              index, Fin.lastCases_castSucc]
            change
              @IsPreliminaryOrderedRegular
                G _ _ k i.1
                (lowerCertificate.fine.partition
                  i.castSucc)
                (lowerCertificate.coarse.partition
                  i.succ)
                (ε i.castSucc
                  (lowerCertificate.index i))
            exact hregular
      · intro q
        cases q using Fin.lastCases with
        | last =>
            have hgap := topChoice.gap_nonneg
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last, Fin.succ_last]
            change
              0 ≤
                orderedLayerAtomEnergy
                    topChoice.fine upper -
                  orderedLayerAtomEnergy
                    lowerCertificate.coarse.topLayer
                    upper
            rw [hlowerCoarseTop]
            exact hgap
        | cast i =>
            have hgap :=
              lowerCertificate.gap_nonneg i
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc, Fin.succ_castSucc]
            convert hgap using 1
      · intro q
        cases q using Fin.lastCases with
        | last =>
            have hgap := topChoice.gap_le
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.appendTop_partition_last,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last, Fin.succ_last]
            change
              orderedLayerAtomEnergy
                    topChoice.fine upper -
                  orderedLayerAtomEnergy
                    lowerCertificate.coarse.topLayer
                    upper ≤
                (Fintype.card
                  (OrderedFace k (r + 1)) : ℝ) /
                    (length (Fin.last r) : ℝ)
            rw [hlowerCoarseTop]
            exact hgap
        | cast i =>
            have hgap :=
              lowerCertificate.gap_le i
            simp only [fine, finePrefix, coarse,
              coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc, Fin.succ_castSucc,
              lengthLower]
            convert hgap using 1; rfl
      · intro q
        cases q using Fin.lastCases with
        | last =>
            intro e
            change OrderedFace k r at e
            have hcomplexity :=
              topChoice.coarse_complexity e
            simp only [coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              index, Fin.lastCases_last]
            change
              FacePartition.complexity
                  (lowerCertificate.coarse.partition
                    (Fin.last r) e) ≤
                fixedUpperLayerComplexityFactor
                    r (budget (Fin.last r))
                    topChoice.index *
                  FacePartition.complexity
                    (initial.partition
                      (Fin.last r).castSucc e)
            have heq :
                lowerCertificate.coarse.partition
                    (Fin.last r) e =
                  topChoice.coarse e :=
              congrFun hlowerCoarseTop e
            rw [heq]
            exact hcomplexity
        | cast i =>
            intro e
            change OrderedFace k i.1 at e
            have hcomplexity :=
              lowerCertificate.coarse_complexity i e
            simp only [coarse, coarsePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              index, Fin.lastCases_castSucc]
            change
              FacePartition.complexity
                  (lowerCertificate.coarse.partition
                    i.castSucc e) ≤
                fixedUpperLayerComplexityFactor
                    i.1 (budget i.castSucc)
                    (lowerCertificate.index i) *
                  FacePartition.complexity
                    (initial.partition
                      i.castSucc.castSucc e)
            simp only [budgetLower, prepared,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              OrderedPartitionComplex.dropTop] at hcomplexity
            convert hcomplexity using 1
      · intro q
        cases q using Fin.lastCases with
        | last =>
            intro e
            change OrderedFace k r at e
            have hcomplexity :=
              topChoice.fine_complexity e
            simp only [fine, finePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_last,
              index, Fin.lastCases_last]
            exact hcomplexity
        | cast i =>
            intro e
            change OrderedFace k i.1 at e
            have hcomplexity :=
              lowerCertificate.fine_complexity i e
            simp only [fine, finePrefix,
              OrderedPartitionComplex.appendTop_partition_castSucc,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              index, Fin.lastCases_castSucc]
            change
              FacePartition.complexity
                  (lowerCertificate.fine.partition
                    i.castSucc e) ≤
                fixedUpperLayerComplexityFactor
                    i.1 (budget i.castSucc)
                    (lowerCertificate.index i + 1) *
                  FacePartition.complexity
                    (initial.partition
                      i.castSucc.castSucc e)
            simp only [budgetLower, prepared,
              OrderedPartitionComplex.withTopLayer,
              Fin.lastCases_castSucc,
              OrderedPartitionComplex.dropTop] at hcomplexity
            convert hcomplexity using 1

namespace OrderedCoarseFineComplex

noncomputable def totalCoarseUpperAtomEnergyGap
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) : ℝ :=
  ∑ j : Fin r, P.coarseUpperLayerAtomEnergyGap j

theorem totalCoarseUpperAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    (P : OrderedCoarseFineComplex G k r) :
    0 ≤ P.totalCoarseUpperAtomEnergyGap := by
  unfold totalCoarseUpperAtomEnergyGap
  exact Finset.sum_nonneg fun j _ =>
    sub_nonneg.mpr
      (orderedLayerAtomEnergy_mono
        (fun e => P.refines j.castSucc e)
        (P.coarse.partition j.succ))

end OrderedCoarseFineComplex

namespace CoarseTargetOrderedComplexRegularityCertificate

theorem totalCoarseUpperAtomEnergyGap_le_sum_div
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : CoarseTargetOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    R.toCoarseFine.totalCoarseUpperAtomEnergyGap ≤
      ∑ j : Fin r,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (length j : ℝ) := by
  unfold OrderedCoarseFineComplex.totalCoarseUpperAtomEnergyGap
    OrderedCoarseFineComplex.coarseUpperLayerAtomEnergyGap
    toCoarseFine
  exact Finset.sum_le_sum fun j _ => R.gap_le j

theorem totalCoarseUpperAtomEnergyGap_nonneg
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : CoarseTargetOrderedComplexRegularityCertificate
      G k r initial ε budget length) :
    0 ≤ R.toCoarseFine.totalCoarseUpperAtomEnergyGap :=
  R.toCoarseFine.totalCoarseUpperAtomEnergyGap_nonneg

end CoarseTargetOrderedComplexRegularityCertificate

theorem exists_coarseTargetOrderedComplexRegularity
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (ε : (j : Fin r) → ℕ → ℝ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (hε : ∀ j n, 0 ≤ ε j n)
    (hlong :
      ∀ j n,
        (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
          (budget j n : ℝ) * (ε j n) ^ 2)
    (hlength : ∀ j, 0 < length j) :
    ∃ R : CoarseTargetOrderedComplexRegularityCertificate
        G k r initial ε budget length,
      R.toCoarseFine.totalCoarseUpperAtomEnergyGap ≤
        ∑ j : Fin r,
          (Fintype.card
            (OrderedFace k (j.1 + 1)) : ℝ) /
              (length j : ℝ) := by
  obtain ⟨R⟩ :=
    CoarseTargetOrderedComplexRegularityCertificate.nonempty
      initial ε budget length hε hlong hlength
  exact
    ⟨R,
      R.totalCoarseUpperAtomEnergyGap_le_sum_div⟩

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.OrderedRemovalAssembly
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def orderedRemovalConfigurationFaceCount (k r : ℕ) : ℕ :=
  Fintype.card (PositiveOrderedFace k r)

noncomputable def orderedRemovalTopSubfaceCount (r : ℕ) : ℕ :=
  Fintype.card (OrderedPositiveSubface r)

noncomputable def orderedRemovalComplexityCoefficient (r M : ℕ) : ℕ :=
  orderedRemovalTopSubfaceCount r * M

noncomputable def orderedRemovalDensityFloor
    (r M : ℕ) (ξ : ℝ) : ℝ :=
  min (1 / 2)
    (ξ /
      (4 *
        ((orderedRemovalComplexityCoefficient r M : ℝ) + 1)))

noncomputable def orderedRemovalCountingError
    (k r M : ℕ) (ξ : ℝ) : ℝ :=
  orderedRemovalDensityFloor r M ξ ^
      orderedRemovalConfigurationFaceCount k r /
    (4 *
      ((orderedRemovalConfigurationFaceCount k r : ℝ) + 1))

noncomputable def orderedRemovalDefectThreshold
    (k r M : ℕ) (ξ : ℝ) : ℝ :=
  orderedRemovalCountingError k r M ξ ^ 2

noncomputable def orderedRemovalEnergyGapTarget
    (k r M : ℕ) (ξ : ℝ) : ℝ :=
  ξ * orderedRemovalDefectThreshold k r M ξ / 4

noncomputable def orderedRemovalAlpha
    (r M : ℕ) (ξ : ℝ) : ℕ → ℝ :=
  fun _ => orderedRemovalDensityFloor r M ξ

noncomputable def orderedRemovalBeta
    (k r M : ℕ) (ξ : ℝ) : ℕ → ℝ :=
  fun _ => orderedRemovalDefectThreshold k r M ξ

noncomputable def orderedRemovalTolerance
    (k r M : ℕ) (ξ : ℝ) :
    OrderedRegularityTolerance r :=
  fun _ => orderedRemovalCountingError k r M ξ

noncomputable def orderedRemovalDeletionError
    (r M : ℕ) (α gap β : ℝ) : ℝ :=
  (orderedRemovalComplexityCoefficient r M : ℝ) * α +
    gap / β

noncomputable def orderedRemovalConfigurationLowerBound
    (k r : ℕ) (ρ η δ : ℝ) : ℝ :=
  ρ ^ orderedRemovalConfigurationFaceCount k r -
    (orderedRemovalConfigurationFaceCount k r : ℝ) *
      (η + δ)

theorem orderedRemovalDensityFloor_pos
    {r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 < orderedRemovalDensityFloor r M ξ := by
  unfold orderedRemovalDensityFloor
  apply lt_min
  · norm_num
  · exact div_pos hξ
      (mul_pos (by norm_num)
        (by positivity))

theorem orderedRemovalDensityFloor_nonneg
    {r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 ≤ orderedRemovalDensityFloor r M ξ :=
  (orderedRemovalDensityFloor_pos hξ).le

theorem orderedRemovalDensityFloor_le_half
    (r M : ℕ) (ξ : ℝ) :
    orderedRemovalDensityFloor r M ξ ≤ 1 / 2 := by
  unfold orderedRemovalDensityFloor
  exact min_le_left _ _

theorem orderedRemovalDensityFloor_le_fraction
    (r M : ℕ) (ξ : ℝ) :
    orderedRemovalDensityFloor r M ξ ≤
      ξ /
        (4 *
          ((orderedRemovalComplexityCoefficient r M : ℝ) + 1)) := by
  unfold orderedRemovalDensityFloor
  exact min_le_right _ _

theorem orderedRemovalCountingError_pos
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 < orderedRemovalCountingError k r M ξ := by
  unfold orderedRemovalCountingError
  exact div_pos
    (pow_pos (orderedRemovalDensityFloor_pos hξ) _)
    (mul_pos (by norm_num) (by positivity))

theorem orderedRemovalCountingError_nonneg
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 ≤ orderedRemovalCountingError k r M ξ :=
  (orderedRemovalCountingError_pos hξ).le

theorem orderedRemovalDefectThreshold_pos
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 < orderedRemovalDefectThreshold k r M ξ := by
  unfold orderedRemovalDefectThreshold
  exact sq_pos_of_pos
    (orderedRemovalCountingError_pos hξ)

theorem orderedRemovalDefectThreshold_nonneg
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 ≤ orderedRemovalDefectThreshold k r M ξ :=
  (orderedRemovalDefectThreshold_pos hξ).le

theorem orderedRemovalEnergyGapTarget_pos
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 < orderedRemovalEnergyGapTarget k r M ξ := by
  unfold orderedRemovalEnergyGapTarget
  exact div_pos
    (mul_pos hξ (orderedRemovalDefectThreshold_pos hξ))
    (by norm_num)

theorem orderedRemoval_complexity_mul_densityFloor_le_quarter
    {r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    (orderedRemovalComplexityCoefficient r M : ℝ) *
        orderedRemovalDensityFloor r M ξ ≤
      ξ / 4 := by
  let C : ℝ :=
    (orderedRemovalComplexityCoefficient r M : ℝ)
  have hC : 0 ≤ C := by
    exact Nat.cast_nonneg _
  have hden : 0 < C + 1 := by positivity
  have hfloor :
      orderedRemovalDensityFloor r M ξ ≤
        ξ / (4 * (C + 1)) := by
    exact orderedRemovalDensityFloor_le_fraction r M ξ
  calc
    C * orderedRemovalDensityFloor r M ξ ≤
        C * (ξ / (4 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hfloor hC
    _ = (C / (C + 1)) * (ξ / 4) := by
      field_simp
    _ ≤ 1 * (ξ / 4) := by
      apply mul_le_mul_of_nonneg_right
      · exact (div_le_one hden).2 (by linarith)
      · positivity
    _ = ξ / 4 := one_mul _

theorem orderedRemovalEnergyGapTarget_div_defectThreshold
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    orderedRemovalEnergyGapTarget k r M ξ /
        orderedRemovalDefectThreshold k r M ξ =
      ξ / 4 := by
  unfold orderedRemovalEnergyGapTarget
  have hβ :
      orderedRemovalDefectThreshold k r M ξ ≠ 0 :=
    (orderedRemovalDefectThreshold_pos hξ).ne'
  field_simp

theorem orderedRemovalDeletionError_le
    {k r M : ℕ} {ξ gap : ℝ}
    (hξ : 0 < ξ)
    (hgap :
      gap ≤ orderedRemovalEnergyGapTarget k r M ξ) :
    orderedRemovalDeletionError r M
        (orderedRemovalDensityFloor r M ξ)
        gap
        (orderedRemovalDefectThreshold k r M ξ) ≤
      ξ := by
  unfold orderedRemovalDeletionError
  have hβ :
      0 < orderedRemovalDefectThreshold k r M ξ :=
    orderedRemovalDefectThreshold_pos hξ
  calc
    (orderedRemovalComplexityCoefficient r M : ℝ) *
          orderedRemovalDensityFloor r M ξ +
        gap / orderedRemovalDefectThreshold k r M ξ ≤
        ξ / 4 +
          orderedRemovalEnergyGapTarget k r M ξ /
            orderedRemovalDefectThreshold k r M ξ := by
      exact add_le_add
        (orderedRemoval_complexity_mul_densityFloor_le_quarter hξ)
        (div_le_div_of_nonneg_right hgap hβ.le)
    _ = ξ / 2 := by
      rw [orderedRemovalEnergyGapTarget_div_defectThreshold hξ]
      ring
    _ ≤ ξ := by linarith

theorem orderedRemoval_counting_margin
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    (orderedRemovalConfigurationFaceCount k r : ℝ) *
        (orderedRemovalCountingError k r M ξ +
          orderedRemovalCountingError k r M ξ) <
      orderedRemovalDensityFloor r M ξ ^
        orderedRemovalConfigurationFaceCount k r := by
  let N : ℝ :=
    (orderedRemovalConfigurationFaceCount k r : ℝ)
  let p : ℝ :=
    orderedRemovalDensityFloor r M ξ ^
      orderedRemovalConfigurationFaceCount k r
  have hN : 0 ≤ N := by
    exact Nat.cast_nonneg _
  have hp : 0 < p := by
    exact pow_pos (orderedRemovalDensityFloor_pos hξ) _
  have hden : 0 < 4 * (N + 1) := by positivity
  have hcoeff :
      (2 * N) / (4 * (N + 1)) < 1 := by
    apply (div_lt_one hden).2
    linarith
  calc
    N *
        (orderedRemovalCountingError k r M ξ +
          orderedRemovalCountingError k r M ξ) =
        ((2 * N) / (4 * (N + 1))) * p := by
      unfold orderedRemovalCountingError
      dsimp only [N, p]
      ring
    _ < 1 * p :=
      mul_lt_mul_of_pos_right hcoeff hp
    _ = p := one_mul _

theorem orderedRemovalConfigurationLowerBound_pos
    {k r M : ℕ} {ξ : ℝ} (hξ : 0 < ξ) :
    0 <
      orderedRemovalConfigurationLowerBound k r
        (orderedRemovalDensityFloor r M ξ)
        (orderedRemovalCountingError k r M ξ)
        (orderedRemovalCountingError k r M ξ) := by
  unfold orderedRemovalConfigurationLowerBound
  have hmargin :=
    orderedRemoval_counting_margin
      (k := k) (r := r) (M := M) hξ
  linarith

noncomputable def orderedRemovalRegularityBudget
    (k j : ℕ) (τ : ℝ) : ℕ :=
  Nat.ceil
      ((Fintype.card (OrderedFace k (j + 1)) : ℝ) /
        τ ^ 2) +
    1

noncomputable def orderedRemovalRegularityBudgetSchedule
    (k r : ℕ)
    (τ : (j : Fin r) → ℕ → ℝ) :
    (j : Fin r) → ℕ → ℕ :=
  fun j n => orderedRemovalRegularityBudget k j.1 (τ j n)

theorem orderedRemovalRegularityBudget_pos
    (k j : ℕ) (τ : ℝ) :
    0 < orderedRemovalRegularityBudget k j τ := by
  unfold orderedRemovalRegularityBudget
  omega

theorem orderedRemovalRegularityBudget_spec
    {k j : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (Fintype.card (OrderedFace k (j + 1)) : ℝ) <
      (orderedRemovalRegularityBudget k j τ : ℝ) * τ ^ 2 := by
  have hsq : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hquot :
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) /
          τ ^ 2 <
        (orderedRemovalRegularityBudget k j τ : ℝ) := by
    unfold orderedRemovalRegularityBudget
    calc
      (Fintype.card (OrderedFace k (j + 1)) : ℝ) /
            τ ^ 2 ≤
          (Nat.ceil
            ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) /
                τ ^ 2) : ℝ) :=
        Nat.le_ceil _
      _ <
          (Nat.ceil
            ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) /
                τ ^ 2) : ℝ) + 1 := by
        linarith
      _ =
          ((Nat.ceil
              ((Fintype.card
                (OrderedFace k (j + 1)) : ℝ) /
                  τ ^ 2) + 1 : ℕ) : ℝ) := by
        norm_num
  exact (div_lt_iff₀ hsq).1 hquot

theorem orderedRemovalRegularityBudgetSchedule_spec
    {k r : ℕ}
    {τ : (j : Fin r) → ℕ → ℝ}
    (hτ : ∀ j n, 0 < τ j n) :
    ∀ j n,
      (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) <
        (orderedRemovalRegularityBudgetSchedule
          k r τ j n : ℝ) * (τ j n) ^ 2 := by
  intro j n
  exact orderedRemovalRegularityBudget_spec (hτ j n)

noncomputable def orderedRemovalEnergyTimescale
    (k r : ℕ) (γ : ℝ) : ℕ :=
  Nat.ceil (orderedAllRankAtomEnergyBudget k r / γ) + 1

noncomputable def orderedRemovalEnergyLength
    (k r : ℕ) (γ : ℝ) : Fin r → ℕ :=
  fun _ => orderedRemovalEnergyTimescale k r γ

theorem orderedRemovalEnergyTimescale_pos
    (k r : ℕ) (γ : ℝ) :
    0 < orderedRemovalEnergyTimescale k r γ := by
  unfold orderedRemovalEnergyTimescale
  omega

theorem orderedRemovalEnergyLength_pos
    (k r : ℕ) (γ : ℝ) :
    ∀ j, 0 < orderedRemovalEnergyLength k r γ j := by
  intro j
  exact orderedRemovalEnergyTimescale_pos k r γ

theorem orderedRemovalEnergyLength_sum_div_lt
    {k r : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (∑ j : Fin r,
      (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) /
          (orderedRemovalEnergyLength k r γ j : ℝ)) <
      γ := by
  let B : ℝ := orderedAllRankAtomEnergyBudget k r
  let L : ℕ := orderedRemovalEnergyTimescale k r γ
  have hLNat : 0 < L :=
    orderedRemovalEnergyTimescale_pos k r γ
  have hLCast : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast hLNat
  have hquot : B / γ < (L : ℝ) := by
    dsimp only [B, L]
    unfold orderedRemovalEnergyTimescale
    calc
      orderedAllRankAtomEnergyBudget k r / γ ≤
          (Nat.ceil
            (orderedAllRankAtomEnergyBudget k r / γ) : ℝ) :=
        Nat.le_ceil _
      _ <
          (Nat.ceil
            (orderedAllRankAtomEnergyBudget k r / γ) : ℝ) + 1 := by
        linarith
      _ =
          ((Nat.ceil
              (orderedAllRankAtomEnergyBudget k r / γ) + 1 : ℕ) : ℝ) := by
        norm_num
  have hbudget : B < (L : ℝ) * γ :=
    (div_lt_iff₀ hγ).1 hquot
  unfold orderedRemovalEnergyLength
  change
    (∑ j : Fin r,
      (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) / (L : ℝ)) < γ
  rw [← Finset.sum_div]
  change B / (L : ℝ) < γ
  apply (div_lt_iff₀ hLCast).2
  simpa [mul_comm] using hbudget

theorem fixedUpperLayerComplexityFactor_monotone
    (j : ℕ) (budget : ℕ → ℕ) :
    Monotone (fixedUpperLayerComplexityFactor j budget) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [fixedUpperLayerComplexityFactor]
  exact Nat.le_mul_of_pos_left _
    (pow_pos (by positivity) _)

def orderedRemovalFinePartitionComplexityBound
    (r initialBound : ℕ)
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ) : ℕ :=
  initialBound *
    (1 +
      ∑ j : Fin r,
        fixedUpperLayerComplexityFactor
          j.1 (budget j) (length j))

theorem fixedUpperLayerComplexityFactor_le_removalBoundFactor
    {r : ℕ}
    (budget : (j : Fin r) → ℕ → ℕ)
    (length : Fin r → ℕ)
    (j : Fin r) :
    fixedUpperLayerComplexityFactor
        j.1 (budget j) (length j) ≤
      1 +
        ∑ i : Fin r,
          fixedUpperLayerComplexityFactor
            i.1 (budget i) (length i) := by
  have hsum :
      fixedUpperLayerComplexityFactor
          j.1 (budget j) (length j) ≤
        ∑ i : Fin r,
          fixedUpperLayerComplexityFactor
            i.1 (budget i) (length i) := by
    exact Finset.single_le_sum
      (fun i _ => Nat.zero_le
        (fixedUpperLayerComplexityFactor
          i.1 (budget i) (length i)))
      (Finset.mem_univ j)
  omega

namespace StrongOrderedComplexRegularityCertificate

theorem fine_complexity_le_removalBound
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r initialBound : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (hinitial :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (initial.partition j e) ≤ initialBound) :
    ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
      FacePartition.complexity
          (R.fine.partition j e) ≤
        orderedRemovalFinePartitionComplexityBound
          r initialBound budget length := by
  intro j
  cases j using Fin.lastCases with
  | last =>
      intro e
      have htop := congrFun R.fine_topLayer_eq e
      simp only [OrderedPartitionComplex.topLayer] at htop
      rw [htop]
      apply (hinitial (Fin.last r) e).trans
      unfold orderedRemovalFinePartitionComplexityBound
      exact Nat.le_mul_of_pos_right initialBound
        (by positivity)
  | cast i =>
      intro e
      have hcertificate := R.fine_complexity i e
      have hindex :
          R.index i + 1 ≤ length i :=
        R.index_lt i
      have hfactor :
          fixedUpperLayerComplexityFactor
              i.1 (budget i) (R.index i + 1) ≤
            fixedUpperLayerComplexityFactor
              i.1 (budget i) (length i) :=
        fixedUpperLayerComplexityFactor_monotone
          i.1 (budget i) hindex
      have hfactorBound :
          fixedUpperLayerComplexityFactor
              i.1 (budget i) (length i) ≤
            1 +
              ∑ q : Fin r,
                fixedUpperLayerComplexityFactor
                  q.1 (budget q) (length q) :=
        fixedUpperLayerComplexityFactor_le_removalBoundFactor
          budget length i
      calc
        FacePartition.complexity
            (R.fine.partition i.castSucc e) ≤
            fixedUpperLayerComplexityFactor
                i.1 (budget i) (R.index i + 1) *
              FacePartition.complexity
                (initial.partition i.castSucc e) :=
          hcertificate
        _ ≤
            fixedUpperLayerComplexityFactor
                i.1 (budget i) (R.index i + 1) *
              initialBound :=
          Nat.mul_le_mul_left _
            (hinitial i.castSucc e)
        _ ≤
            fixedUpperLayerComplexityFactor
                i.1 (budget i) (length i) *
              initialBound :=
          Nat.mul_le_mul_right initialBound hfactor
        _ ≤
            orderedRemovalFinePartitionComplexityBound
              r initialBound budget length := by
          unfold orderedRemovalFinePartitionComplexityBound
          simpa [Nat.mul_comm] using
            Nat.mul_le_mul_left initialBound hfactorBound

end StrongOrderedComplexRegularityCertificate

noncomputable def orderedRemovalRankCleaningError
    (r : ℕ)
    (complexity : Fin r → ℕ)
    (α : ℕ → ℝ)
    (gap : Fin r → ℝ)
    (β : ℕ → ℝ) : ℝ :=
  ∑ j : Fin r,
    ((Fintype.card
        (OrderedFace r (j.1 + 1)) : ℝ) *
        (complexity j : ℝ) * α (j.1 + 1) +
      gap j / β (j.1 + 1))

noncomputable def orderedRemovalRankDensityProduct
    (k r : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∏ e : PositiveOrderedFace k r, α e.rank

noncomputable def orderedRemovalRankCountingError
    (k r : ℕ)
    (η : Fin r → ℝ)
    (δ : ℕ → ℝ) : ℝ :=
  ∑ e : PositiveOrderedFace k r,
    (η e.lowerRank + δ e.rank)

def IsRankSensitiveOrderedRemovalChoice
    (k r : ℕ) (ξ : ℝ)
    (complexity : Fin r → ℕ)
    (α β : ℕ → ℝ)
    (gap : Fin r → ℝ)
    (η : Fin r → ℝ)
    (δ : ℕ → ℝ) : Prop :=
  orderedRemovalRankCleaningError
      r complexity α gap β ≤ ξ ∧
    orderedRemovalRankCountingError k r η δ <
      orderedRemovalRankDensityProduct k r α

structure IsStrongOrderedRemovalCompatible
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r initialBound : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (ξ : ℝ) : Prop where
  tolerance_le :
    ∀ j : Fin r,
      selectedOrderedComplexTolerance ε R.index j ≤
        orderedRemovalCountingError k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ
  reciprocal_gap_le :
    (∑ j : Fin r,
      (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) /
          (length j : ℝ)) ≤
      orderedRemovalEnergyGapTarget k r
        (orderedRemovalFinePartitionComplexityBound
          r initialBound budget length) ξ

namespace StrongOrderedComplexRegularityCertificate

theorem faceDeletionDensity_badBase_le_removalAllowance
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r initialBound : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (hinitial :
      ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
        FacePartition.complexity
          (initial.partition j e) ≤ initialBound)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hcompatible :
      IsStrongOrderedRemovalCompatible
        (initialBound := initialBound) R ξ)
    (e : OrderedFace k r) :
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse
          (orderedRemovalAlpha r
            (orderedRemovalFinePartitionComplexityBound
              r initialBound budget length) ξ)
          (orderedRemovalBeta k r
            (orderedRemovalFinePartitionComplexityBound
              r initialBound budget length) ξ)) e ≤
      ξ := by
  let M :=
    orderedRemovalFinePartitionComplexityBound
      r initialBound budget length
  let gap : ℝ :=
    ∑ j : Fin r,
      (Fintype.card
        (OrderedFace k (j.1 + 1)) : ℝ) /
          (length j : ℝ)
  change
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse
          (fun _ => orderedRemovalDensityFloor r M ξ)
          (fun _ =>
            orderedRemovalDefectThreshold k r M ξ)) e ≤
      ξ
  have hdeletion :=
    R.faceDeletionDensity_badBase_constant_of_complexity_le_sum_div
      (M := M)
      (α := orderedRemovalDensityFloor r M ξ)
      (β := orderedRemovalDefectThreshold k r M ξ)
      (fun j e =>
        R.fine_complexity_le_removalBound
          hinitial j.succ e)
      (orderedRemovalDensityFloor_nonneg
        (r := r) (M := M) hξ)
      (orderedRemovalDefectThreshold_pos
        (k := k) (r := r) (M := M) hξ)
      e
  calc
    OrderedPattern.faceDeletionDensity
        (orderedBadBaseDeletionFamily
          R.fine R.coarse
          (fun _ => orderedRemovalDensityFloor r M ξ)
          (fun _ =>
            orderedRemovalDefectThreshold k r M ξ)) e ≤
        (Fintype.card (OrderedPositiveSubface r) : ℝ) *
            (M : ℝ) *
            orderedRemovalDensityFloor r M ξ +
          gap /
            orderedRemovalDefectThreshold k r M ξ := by
      simpa [M, gap] using hdeletion
    _ =
        orderedRemovalDeletionError r M
          (orderedRemovalDensityFloor r M ξ)
          gap
          (orderedRemovalDefectThreshold k r M ξ) := by
      unfold orderedRemovalDeletionError
        orderedRemovalComplexityCoefficient
        orderedRemovalTopSubfaceCount
      push_cast
      ring
    _ ≤ ξ :=
      orderedRemovalDeletionError_le hξ
        hcompatible.reciprocal_gap_le

theorem removalConfigurationLowerBound_le_fullConfigurationCount
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r initialBound : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (A : ClosedOrderedAtomConfiguration G k r R.fine)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hcompatible :
      IsStrongOrderedRemovalCompatible
        (initialBound := initialBound) R ξ)
    (hgood :
      A.IsGood R.fine R.coarse
        (orderedRemovalAlpha r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)
        (orderedRemovalBeta k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)) :
    orderedRemovalConfigurationLowerBound k r
        (orderedRemovalDensityFloor r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)
        (orderedRemovalCountingError k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)
        (orderedRemovalCountingError k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ) ≤
      fullConfigurationCount A := by
  let M :=
    orderedRemovalFinePartitionComplexityBound
      r initialBound budget length
  unfold orderedRemovalConfigurationLowerBound
    orderedRemovalConfigurationFaceCount
  apply
    fullConfigurationCount_lower_bound
      R.toCoarseFine A
      (orderedRemovalAlpha r M ξ)
      (orderedRemovalBeta k r M ξ)
      hgood
      (selectedOrderedComplexTolerance ε R.index)
      R.regular
      (orderedRemovalDensityFloor_nonneg hξ)
      (orderedRemovalCountingError_nonneg hξ)
      (orderedRemovalCountingError_nonneg hξ)
      (fun _ => le_rfl)
      hcompatible.tolerance_le
      (fun _ =>
        orderedRemovalDefectThreshold_nonneg hξ)
      (fun _ => le_rfl)

theorem fullConfigurationCount_pos_of_removalParameters
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r initialBound : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {ε : (j : Fin r) → ℕ → ℝ}
    {budget : (j : Fin r) → ℕ → ℕ}
    {length : Fin r → ℕ}
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial ε budget length)
    (A : ClosedOrderedAtomConfiguration G k r R.fine)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hcompatible :
      IsStrongOrderedRemovalCompatible
        (initialBound := initialBound) R ξ)
    (hgood :
      A.IsGood R.fine R.coarse
        (orderedRemovalAlpha r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)
        (orderedRemovalBeta k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ)) :
    0 < fullConfigurationCount A := by
  exact
    (orderedRemovalConfigurationLowerBound_pos
      (k := k) (r := r)
      (M := orderedRemovalFinePartitionComplexityBound
        r initialBound budget length) hξ).trans_le
      (R.removalConfigurationLowerBound_le_fullConfigurationCount
        A hξ hcompatible hgood)

end StrongOrderedComplexRegularityCertificate

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

structure NatGrowthFunction where
  toFun : ℕ → ℕ
  monotone' : Monotone toFun
  above_diagonal : ∀ n, n + 1 ≤ toFun n

namespace NatGrowthFunction

instance : CoeFun NatGrowthFunction (fun _ => ℕ → ℕ) :=
  ⟨NatGrowthFunction.toFun⟩

theorem monotone (F : NatGrowthFunction) :
    Monotone F :=
  F.monotone'

theorem positive (F : NatGrowthFunction) (n : ℕ) :
    0 < F n := by
  exact lt_of_lt_of_le (Nat.zero_lt_succ n)
    (F.above_diagonal n)

theorem one_le (F : NatGrowthFunction) (n : ℕ) :
    1 ≤ F n :=
  F.positive n

end NatGrowthFunction

noncomputable def growthRegularityStepTolerance
    (F : NatGrowthFunction) (M : ℕ) : ℝ :=
  1 / (F M : ℝ)

noncomputable def growthRegularityStepBudget
    (k j : ℕ) (F : NatGrowthFunction) (M : ℕ) : ℕ :=
  orderedRemovalRegularityBudget
    k j (growthRegularityStepTolerance F M)

noncomputable def growthRegularityComplexity
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ℕ → ℕ
  | 0 => initialBound
  | n + 1 =>
      (2 ^ (j + 1)) ^
          growthRegularityStepBudget
            k j F
              (growthRegularityComplexity
                k j initialBound F n) *
        growthRegularityComplexity
          k j initialBound F n

noncomputable def growthRegularityTolerance
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ℕ → ℝ :=
  fun n =>
    growthRegularityStepTolerance F
      (growthRegularityComplexity
        k j initialBound F n)

noncomputable def growthRegularityBudget
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ℕ → ℕ :=
  fun n =>
    growthRegularityStepBudget k j F
      (growthRegularityComplexity
        k j initialBound F n)

@[simp]
theorem growthRegularityComplexity_zero
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    growthRegularityComplexity
      k j initialBound F 0 = initialBound :=
  rfl

@[simp]
theorem growthRegularityComplexity_succ
    (k j initialBound n : ℕ) (F : NatGrowthFunction) :
    growthRegularityComplexity
        k j initialBound F (n + 1) =
      (2 ^ (j + 1)) ^
          growthRegularityBudget
            k j initialBound F n *
        growthRegularityComplexity
          k j initialBound F n :=
  rfl

@[simp]
theorem growthRegularityTolerance_eq
    (k j initialBound n : ℕ) (F : NatGrowthFunction) :
    growthRegularityTolerance
        k j initialBound F n =
      1 /
        (F (growthRegularityComplexity
          k j initialBound F n) : ℝ) :=
  rfl

@[simp]
theorem growthRegularityBudget_eq
    (k j initialBound n : ℕ) (F : NatGrowthFunction) :
    growthRegularityBudget
        k j initialBound F n =
      Nat.ceil
          ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) /
            (growthRegularityTolerance
              k j initialBound F n) ^ 2) +
        1 :=
  rfl

theorem growthRegularityStepTolerance_pos
    (F : NatGrowthFunction) (M : ℕ) :
    0 < growthRegularityStepTolerance F M := by
  unfold growthRegularityStepTolerance
  exact one_div_pos.mpr
    (by exact_mod_cast F.positive M)

theorem growthRegularityTolerance_pos
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ∀ n,
      0 <
        growthRegularityTolerance
          k j initialBound F n := by
  intro n
  exact growthRegularityStepTolerance_pos F
    (growthRegularityComplexity
      k j initialBound F n)

theorem growthRegularityBudget_pos
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ∀ n,
      0 <
        growthRegularityBudget
          k j initialBound F n := by
  intro n
  exact orderedRemovalRegularityBudget_pos _ _ _

theorem growthRegularityBudget_spec
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ∀ n,
      (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) <
        (growthRegularityBudget
            k j initialBound F n : ℝ) *
          (growthRegularityTolerance
            k j initialBound F n) ^ 2 := by
  intro n
  exact orderedRemovalRegularityBudget_spec
    (growthRegularityTolerance_pos
      k j initialBound F n)

theorem growthRegularityComplexity_eq_factor_mul
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    ∀ n,
      growthRegularityComplexity
          k j initialBound F n =
        fixedUpperLayerComplexityFactor
            j (growthRegularityBudget
              k j initialBound F) n *
          initialBound := by
  intro n
  induction n with
  | zero =>
      simp [fixedUpperLayerComplexityFactor]
  | succ n ih =>
      rw [growthRegularityComplexity_succ, ih]
      simp [fixedUpperLayerComplexityFactor,
        Nat.mul_assoc]

theorem growthRegularityComplexity_pos
    {k j initialBound : ℕ} (F : NatGrowthFunction)
    (hinitial : 0 < initialBound) :
    ∀ n,
      0 <
        growthRegularityComplexity
          k j initialBound F n := by
  intro n
  induction n with
  | zero =>
      simpa using hinitial
  | succ n ih =>
      rw [growthRegularityComplexity_succ]
      exact Nat.mul_pos
        (pow_pos (by positivity) _)
        ih

theorem growthRegularityComplexity_monotone
    (k j initialBound : ℕ) (F : NatGrowthFunction) :
    Monotone
      (growthRegularityComplexity
        k j initialBound F) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [growthRegularityComplexity_succ]
  exact Nat.le_mul_of_pos_left _
    (pow_pos (by positivity) _)

noncomputable def growthRegularityLength
    (k j : ℕ) (γ : ℝ) : ℕ :=
  Nat.ceil
      ((Fintype.card
        (OrderedFace k (j + 1)) : ℝ) / γ) +
    1

theorem growthRegularityLength_pos
    (k j : ℕ) (γ : ℝ) :
    0 < growthRegularityLength k j γ := by
  unfold growthRegularityLength
  omega

theorem orderedFace_card_div_growthRegularityLength_lt
    {k j : ℕ} {γ : ℝ} (hγ : 0 < γ) :
    (Fintype.card
        (OrderedFace k (j + 1)) : ℝ) /
        (growthRegularityLength k j γ : ℝ) <
      γ := by
  let A : ℝ :=
    (Fintype.card
      (OrderedFace k (j + 1)) : ℝ)
  let L : ℕ :=
    growthRegularityLength k j γ
  have hLNat : 0 < L :=
    growthRegularityLength_pos k j γ
  have hLCast : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast hLNat
  have hquot : A / γ < (L : ℝ) := by
    dsimp only [A, L]
    unfold growthRegularityLength
    calc
      (Fintype.card
          (OrderedFace k (j + 1)) : ℝ) / γ ≤
          (Nat.ceil
            ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) / γ) : ℝ) :=
        Nat.le_ceil _
      _ <
          (Nat.ceil
            ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) / γ) : ℝ) + 1 := by
        linarith
      _ =
          ((Nat.ceil
            ((Fintype.card
              (OrderedFace k (j + 1)) : ℝ) / γ) + 1 : ℕ) : ℝ) := by
        norm_num
  have hA : A < (L : ℝ) * γ :=
    (div_lt_iff₀ hγ).1 hquot
  apply (div_lt_iff₀ hLCast).2
  simpa [mul_comm] using hA

structure GrowthFunctionFixedUpperCertificate
    (G : Type*) [Fintype G] [DecidableEq G]
    (k j initialBound : ℕ)
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (F : NatGrowthFunction) (γ : ℝ) where
  index : ℕ
  index_lt :
    index < growthRegularityLength k j γ
  coarse : OrderedFacePartitionSystem G k j
  fine : OrderedFacePartitionSystem G k j
  refines : OrderedFacePartitionRefines fine coarse
  coarse_refines_initial :
    OrderedFacePartitionRefines coarse initial
  fine_regular :
    IsPreliminaryOrderedRegular fine upper
      (1 /
        (F (growthRegularityComplexity
          k j initialBound F index) : ℝ))
  gap_nonneg :
    0 ≤
      orderedLayerAtomEnergy fine upper -
        orderedLayerAtomEnergy coarse upper
  gap_le :
    orderedLayerAtomEnergy fine upper -
        orderedLayerAtomEnergy coarse upper ≤ γ
  coarse_complexity :
    ∀ e,
      FacePartition.complexity (coarse e) ≤
        growthRegularityComplexity
          k j initialBound F index
  fine_complexity :
    ∀ e,
      FacePartition.complexity (fine e) ≤
        growthRegularityComplexity
          k j initialBound F (index + 1)

theorem GrowthFunctionFixedUpperCertificate.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k j initialBound : ℕ}
    (initial : OrderedFacePartitionSystem G k j)
    (upper : OrderedFacePartitionSystem G k (j + 1))
    (F : NatGrowthFunction) {γ : ℝ} (hγ : 0 < γ)
    (hinitial :
      ∀ e,
        FacePartition.complexity (initial e) ≤
          initialBound) :
    Nonempty
      (GrowthFunctionFixedUpperCertificate
        G k j initialBound initial upper F γ) := by
  let τ : ℕ → ℝ :=
    growthRegularityTolerance k j initialBound F
  let B : ℕ → ℕ :=
    growthRegularityBudget k j initialBound F
  let L : ℕ :=
    growthRegularityLength k j γ
  obtain ⟨R⟩ :=
    FixedUpperLayerCoarseFine.nonempty
      initial upper τ B
      (fun n =>
        (growthRegularityTolerance_pos
          k j initialBound F n).le)
      (growthRegularityBudget_spec
        k j initialBound F)
      (growthRegularityLength_pos k j γ)
  refine ⟨{
    index := R.index
    index_lt := R.index_lt
    coarse := R.coarse
    fine := R.fine
    refines := R.refines
    coarse_refines_initial :=
      R.coarse_refines_initial
    fine_regular := ?_
    gap_nonneg := R.gap_nonneg
    gap_le := ?_
    coarse_complexity := ?_
    fine_complexity := ?_ }⟩
  · simpa [τ, growthRegularityTolerance_eq] using
      R.fine_regular
  · exact R.gap_le.trans
      (orderedFace_card_div_growthRegularityLength_lt
        hγ).le
  · intro e
    calc
      FacePartition.complexity (R.coarse e) ≤
          fixedUpperLayerComplexityFactor
              j B R.index *
            FacePartition.complexity (initial e) :=
        R.coarse_complexity e
      _ ≤
          fixedUpperLayerComplexityFactor
              j B R.index *
            initialBound :=
        Nat.mul_le_mul_left _ (hinitial e)
      _ =
          growthRegularityComplexity
            k j initialBound F R.index := by
        rw [growthRegularityComplexity_eq_factor_mul]
  · intro e
    calc
      FacePartition.complexity (R.fine e) ≤
          fixedUpperLayerComplexityFactor
              j B (R.index + 1) *
            FacePartition.complexity (initial e) :=
        R.fine_complexity e
      _ ≤
          fixedUpperLayerComplexityFactor
              j B (R.index + 1) *
            initialBound :=
        Nat.mul_le_mul_left _ (hinitial e)
      _ =
          growthRegularityComplexity
            k j initialBound F (R.index + 1) := by
        rw [growthRegularityComplexity_eq_factor_mul]

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem complexity_orderedPatternInitialComplex_le_two
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ} (H : OrderedPattern G k r) :
    ∀ (j : Fin (r + 1)) (e : OrderedFace k j.1),
      FacePartition.complexity
          ((orderedPatternInitialComplex H).partition j e) ≤ 2 := by
  intro j
  cases j using Fin.lastCases with
  | last =>
      intro e
      change
        FacePartition.complexity
            ((orderedPatternInitialComplex H).topLayer e) ≤ 2
      rw [orderedPatternInitialComplex_topLayer]
      exact complexity_orderedPatternTopPartition_le_two H e
  | cast i =>
      intro e
      simp [orderedPatternInitialComplex,
        indiscreteOrderedPartitionComplex,
        OrderedPartitionComplex.withTopLayer]

structure OrderedRemovalSchedule
    (k r initialBound : ℕ) (ξ : ℝ) where
  tolerance : (j : Fin r) → ℕ → ℝ
  budget : (j : Fin r) → ℕ → ℕ
  length : Fin r → ℕ
  tolerance_pos : ∀ j n, 0 < tolerance j n
  budget_spec :
    ∀ j n,
      (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
        (budget j n : ℝ) * (tolerance j n) ^ 2
  length_pos : ∀ j, 0 < length j
  tolerance_le :
    ∀ j n,
      tolerance j n ≤
        orderedRemovalCountingError k r
          (orderedRemovalFinePartitionComplexityBound
            r initialBound budget length) ξ
  reciprocal_gap_le :
    (∑ j : Fin r,
      (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
        (length j : ℝ)) ≤
      orderedRemovalEnergyGapTarget k r
        (orderedRemovalFinePartitionComplexityBound
          r initialBound budget length) ξ

def HasOrderedRemovalSchedules
    (k r initialBound : ℕ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ →
    Nonempty (OrderedRemovalSchedule k r initialBound ξ)

namespace OrderedRemovalSchedule

theorem certificateCompatible
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r initialBound : ℕ} {ξ : ℝ}
    {initial : OrderedPartitionComplex G k r}
    (S : OrderedRemovalSchedule k r initialBound ξ)
    (R : StrongOrderedComplexRegularityCertificate
      G k r initial S.tolerance S.budget S.length) :
    IsStrongOrderedRemovalCompatible
      (initialBound := initialBound) R ξ where
  tolerance_le j :=
    S.tolerance_le j (R.index j)
  reciprocal_gap_le :=
    S.reciprocal_gap_le

theorem certificate_nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r initialBound : ℕ} {ξ : ℝ}
    (S : OrderedRemovalSchedule k r initialBound ξ)
    (initial : OrderedPartitionComplex G k r) :
    Nonempty
      (StrongOrderedComplexRegularityCertificate
        G k r initial S.tolerance S.budget S.length) := by
  exact StrongOrderedComplexRegularityCertificate.nonempty
    initial S.tolerance S.budget S.length
    (fun j n => (S.tolerance_pos j n).le)
    S.budget_spec S.length_pos

end OrderedRemovalSchedule

theorem hasUniformOrderedPatternRemoval_succ_of_schedules
    (k n : ℕ) (hrank : n + 1 ≤ k)
    (hschedules :
      HasOrderedRemovalSchedules k (n + 1) 2) :
    HasUniformOrderedPatternRemoval k (n + 1) := by
  intro ξ hξ
  let S : OrderedRemovalSchedule k (n + 1) 2 ξ :=
    Classical.choice (hschedules ξ hξ)
  let M : ℕ :=
    orderedRemovalFinePartitionComplexityBound
      (n + 1) 2 S.budget S.length
  let c : ℝ :=
    orderedRemovalConfigurationLowerBound k (n + 1)
      (orderedRemovalDensityFloor (n + 1) M ξ)
      (orderedRemovalCountingError k (n + 1) M ξ)
      (orderedRemovalCountingError k (n + 1) M ξ)
  have hc : 0 < c := by
    exact orderedRemovalConfigurationLowerBound_pos
      (k := k) (r := n + 1) (M := M) hξ
  refine ⟨c, hc, ?_⟩
  intro G instFintype instDecidableEq instNonempty H hcount
  let initial : OrderedPartitionComplex G k (n + 1) :=
    orderedPatternInitialComplex H
  obtain ⟨R⟩ := S.certificate_nonempty initial
  let P : OrderedCoarseFineComplex G k (n + 1) :=
    R.toCoarseFine
  let α : ℕ → ℝ :=
    orderedRemovalAlpha (n + 1) M ξ
  let β : ℕ → ℝ :=
    orderedRemovalBeta k (n + 1) M ξ
  let D : OrderedPattern.DeletionFamily
      (G := G) k (n + 1) :=
    orderedBadBaseDeletionFamily R.fine R.coarse α β
  have hinitial :
      R.fine.Refines (orderedPatternInitialComplex H) := by
    exact R.fine_refines_initial
  have hcompatible :
      IsStrongOrderedRemovalCompatible
        (initialBound := 2) R ξ :=
    S.certificateCompatible R
  have hcover : H.IsCover D := by
    apply orderedBadBaseDeletionFamily_isCover
      hrank H P hinitial α β
      (selectedOrderedComplexTolerance S.tolerance R.index)
      R.regular
      (orderedRemovalDensityFloor_nonneg hξ)
      (orderedRemovalCountingError_nonneg hξ)
      (orderedRemovalCountingError_nonneg hξ)
      (fun _ => le_rfl)
      hcompatible.tolerance_le
      (fun _ => orderedRemovalDefectThreshold_nonneg hξ)
      (fun _ => le_rfl)
    simpa [c, M, orderedRemovalConfigurationLowerBound,
      orderedRemovalConfigurationFaceCount] using hcount
  refine ⟨D, hcover, ?_⟩
  intro e
  exact R.faceDeletionDensity_badBase_le_removalAllowance
    (complexity_orderedPatternInitialComplex_le_two H)
    hξ hcompatible e

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.AdaptiveCoarseTargetRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

inductive AdaptiveCoarseTargetSchedule (k : ℕ) : ℕ → Type
  | nil : AdaptiveCoarseTargetSchedule k 0
  | node {r : ℕ}
      (tolerance : ℕ → ℝ)
      (budget : ℕ → ℕ)
      (length : ℕ)
      (next : Fin length → AdaptiveCoarseTargetSchedule k r) :
      AdaptiveCoarseTargetSchedule k (r + 1)

namespace AdaptiveCoarseTargetSchedule

def IsAdmissible {k r : ℕ} :
    AdaptiveCoarseTargetSchedule k r → Prop
  | .nil => True
  | .node tolerance budget length next =>
      (∀ n, 0 ≤ tolerance n) ∧
      (∀ n,
        (Fintype.card (OrderedFace k r) : ℝ) <
          (budget n : ℝ) * (tolerance n) ^ 2) ∧
      0 < length ∧
      ∀ i, (next i).IsAdmissible

inductive Landing {k : ℕ} :
    {r : ℕ} → AdaptiveCoarseTargetSchedule k r → Type
  | nil : Landing (.nil : AdaptiveCoarseTargetSchedule k 0)
  | node {r : ℕ}
      {tolerance : ℕ → ℝ}
      {budget : ℕ → ℕ}
      {length : ℕ}
      {next : Fin length → AdaptiveCoarseTargetSchedule k r}
      (index : Fin length)
      (lower : Landing (next index)) :
      Landing (.node tolerance budget length next)

namespace Landing

def tolerance {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    (j : Fin r) → ℕ → ℝ :=
  match P with
  | .nil => fun j => Fin.elim0 j
  | .node (tolerance := tolerance) _ lower =>
      fun j => Fin.lastCases tolerance lower.tolerance j

def budget {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    (j : Fin r) → ℕ → ℕ :=
  match P with
  | .nil => fun j => Fin.elim0 j
  | .node (budget := budget) _ lower =>
      fun j => Fin.lastCases budget lower.budget j

def length {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    Fin r → ℕ :=
  match P with
  | .nil => fun j => Fin.elim0 j
  | .node (length := length) _ lower =>
      fun j => Fin.lastCases length lower.length j

def index {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    Fin r → ℕ :=
  match P with
  | .nil => fun j => Fin.elim0 j
  | .node chosen lower =>
      fun j => Fin.lastCases chosen.1 lower.index j

@[simp]
theorem tolerance_node_last
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).tolerance (Fin.last r) =
      tolerance := by
  simp [Landing.tolerance]

@[simp]
theorem tolerance_node_castSucc
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing)
    (j : Fin r) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).tolerance j.castSucc =
      lower.tolerance j := by
  simp [Landing.tolerance]

@[simp]
theorem budget_node_last
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).budget (Fin.last r) =
      budget := by
  simp [Landing.budget]

@[simp]
theorem budget_node_castSucc
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing)
    (j : Fin r) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).budget j.castSucc =
      lower.budget j := by
  simp [Landing.budget]

@[simp]
theorem length_node_last
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).length (Fin.last r) =
      length := by
  simp [Landing.length]

@[simp]
theorem length_node_castSucc
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing)
    (j : Fin r) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).length j.castSucc =
      lower.length j := by
  simp [Landing.length]

@[simp]
theorem index_node_last
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).index (Fin.last r) =
      chosen.1 := by
  simp [Landing.index]

@[simp]
theorem index_node_castSucc
    {k r : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {length : ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (chosen : Fin length)
    (lower : (next chosen).Landing)
    (j : Fin r) :
    (Landing.node
      (tolerance := tolerance) (budget := budget)
      chosen lower).index j.castSucc =
      lower.index j := by
  simp [Landing.index]

theorem index_lt_length {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    ∀ j, P.index j < P.length j := by
  induction P with
  | nil =>
      intro j
      exact Fin.elim0 j
  | node chosen lower ih =>
      intro j
      cases j using Fin.lastCases with
      | last =>
          simp [index, length]
      | cast j =>
          simpa [index, length] using ih j

theorem tolerance_nonneg {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) (hS : S.IsAdmissible) :
    ∀ j n, 0 ≤ P.tolerance j n := by
  induction P with
  | nil =>
      intro j
      exact Fin.elim0 j
  | @node r tolerance budget length next chosen lower ih =>
      rcases hS with ⟨htolerance, _hbudget, _hlength, hnext⟩
      intro j n
      cases j using Fin.lastCases with
      | last =>
          simpa using htolerance n
      | cast j =>
          simpa using ih (hnext chosen) j n

theorem budget_spec {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) (hS : S.IsAdmissible) :
    ∀ j n,
      (Fintype.card (OrderedFace k (j.1 + 1)) : ℝ) <
        (P.budget j n : ℝ) * (P.tolerance j n) ^ 2 := by
  induction P with
  | nil =>
      intro j
      exact Fin.elim0 j
  | @node r tolerance budget length next chosen lower ih =>
      rcases hS with ⟨_htolerance, hbudget, _hlength, hnext⟩
      intro j n
      cases j using Fin.lastCases with
      | last =>
          change
            (Fintype.card (OrderedFace k (r + 1)) : ℝ) <
              ((Landing.node
                (tolerance := tolerance) (budget := budget)
                chosen lower).budget (Fin.last r) n : ℕ) *
                (Landing.node
                  (tolerance := tolerance) (budget := budget)
                  chosen lower).tolerance (Fin.last r) n ^ 2
          rw [budget_node_last, tolerance_node_last]
          exact hbudget n
      | cast j =>
          change
            (Fintype.card (OrderedFace k (j.1 + 1)) : ℝ) <
              ((Landing.node
                (tolerance := tolerance) (budget := budget)
                chosen lower).budget j.castSucc n : ℕ) *
                (Landing.node
                  (tolerance := tolerance) (budget := budget)
                  chosen lower).tolerance j.castSucc n ^ 2
          rw [budget_node_castSucc, tolerance_node_castSucc]
          exact ih (hnext chosen) j n

theorem length_pos {k r : ℕ}
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) (hS : S.IsAdmissible) :
    ∀ j, 0 < P.length j := by
  induction P with
  | nil =>
      intro j
      exact Fin.elim0 j
  | @node r tolerance budget length next chosen lower ih =>
      rcases hS with ⟨_htolerance, _hbudget, hlength, hnext⟩
      intro j
      cases j using Fin.lastCases with
      | last =>
          simpa using hlength
      | cast j =>
          simpa using ih (hnext chosen) j

end Landing

structure Realization
    {G : Type*} [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (S : AdaptiveCoarseTargetSchedule k r) where
  landing : S.Landing
  certificate :
    CoarseTargetOrderedComplexRegularityCertificate
      G k r initial
        landing.tolerance landing.budget landing.length
  index_eq : certificate.index = landing.index

theorem Realization.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (S : AdaptiveCoarseTargetSchedule k r)
    (hS : S.IsAdmissible) :
    Nonempty (Realization k r initial S) := by
  induction r with
  | zero =>
      cases S with
      | nil =>
          let landing :
              (AdaptiveCoarseTargetSchedule.nil :
                AdaptiveCoarseTargetSchedule k 0).Landing :=
            Landing.nil
          let certificate :
              CoarseTargetOrderedComplexRegularityCertificate
                G k 0 initial
                  landing.tolerance landing.budget landing.length := {
            index := landing.index
            coarse := initial
            fine := initial
            refines :=
              OrderedPartitionComplex.Refines.refl initial
            coarse_refines_initial :=
              OrderedPartitionComplex.Refines.refl initial
            coarse_topLayer_eq := rfl
            fine_topLayer_eq := rfl
            index_lt := fun j => Fin.elim0 j
            mixedRegular := fun j => Fin.elim0 j
            gap_nonneg := fun j => Fin.elim0 j
            gap_le := fun j => Fin.elim0 j
            coarse_complexity := fun j => Fin.elim0 j
            fine_complexity := fun j => Fin.elim0 j }
          exact ⟨{
            landing := landing
            certificate := certificate
            index_eq := rfl }⟩
  | succ r ih =>
      cases S with
      | @node _ tolerance budget length next =>
          rcases hS with
            ⟨htolerance, hbudget, hlength, hnext⟩
          let lowerInitial :
              OrderedFacePartitionSystem G k r :=
            initial.dropTop.topLayer
          let upper :
              OrderedFacePartitionSystem G k (r + 1) :=
            initial.topLayer
          let topChoice :=
            chosenFixedUpperLayerCoarseFine
              lowerInitial upper tolerance budget
              htolerance hbudget length hlength
          let chosen : Fin length :=
            ⟨topChoice.index, topChoice.index_lt⟩
          let prepared :
              OrderedPartitionComplex G k r :=
            initial.dropTop.withTopLayer topChoice.coarse
          obtain ⟨lowerRealization⟩ :=
            ih prepared (next chosen) (hnext chosen)
          let lowerLanding := lowerRealization.landing
          let lowerCertificate := lowerRealization.certificate
          have hindexLower :
              lowerCertificate.index = lowerLanding.index :=
            lowerRealization.index_eq
          let landing :
              (AdaptiveCoarseTargetSchedule.node
                tolerance budget length next).Landing :=
            Landing.node
              (tolerance := tolerance) (budget := budget)
              chosen lowerLanding
          let coarsePrefix :
              OrderedPartitionComplex G k r :=
            lowerCertificate.coarse
          let finePrefix :
              OrderedPartitionComplex G k r :=
            lowerCertificate.fine.withTopLayer topChoice.fine
          let coarse :
              OrderedPartitionComplex G k (r + 1) :=
            coarsePrefix.appendTop upper
          let fine :
              OrderedPartitionComplex G k (r + 1) :=
            finePrefix.appendTop upper
          have hlowerFineTop :
              lowerCertificate.fine.topLayer =
                topChoice.coarse := by
            calc
              lowerCertificate.fine.topLayer =
                  prepared.topLayer :=
                lowerCertificate.fine_topLayer_eq
              _ = topChoice.coarse :=
                OrderedPartitionComplex.topLayer_withTopLayer
                  initial.dropTop topChoice.coarse
          have hlowerCoarseTop :
              lowerCertificate.coarse.topLayer =
                topChoice.coarse := by
            calc
              lowerCertificate.coarse.topLayer =
                  prepared.topLayer :=
                lowerCertificate.coarse_topLayer_eq
              _ = topChoice.coarse :=
                OrderedPartitionComplex.topLayer_withTopLayer
                  initial.dropTop topChoice.coarse
          let certificate :
              CoarseTargetOrderedComplexRegularityCertificate
                G k (r + 1) initial
                  landing.tolerance landing.budget landing.length := {
            index := landing.index
            coarse := coarse
            fine := fine
            refines := by
              have hprefix :
                  finePrefix.Refines coarsePrefix := by
                intro q e
                cases q using Fin.lastCases with
                | last =>
                    simp only [finePrefix, coarsePrefix,
                      OrderedPartitionComplex.withTopLayer,
                      Fin.lastCases_last]
                    change OrderedFace k r at e
                    have heq :
                        lowerCertificate.coarse.partition
                            (Fin.last r) e =
                          topChoice.coarse e :=
                      congrFun hlowerCoarseTop e
                    rw [heq]
                    exact topChoice.refines e
                | cast i =>
                    simp only [finePrefix, coarsePrefix,
                      OrderedPartitionComplex.withTopLayer,
                      Fin.lastCases_castSucc]
                    exact lowerCertificate.refines
                      i.castSucc e
              exact OrderedPartitionComplex.appendTop_refines
                hprefix
                (OrderedFacePartitionRefines.refl upper)
            coarse_refines_initial := by
              have hprepared :
                  prepared.Refines initial.dropTop := by
                exact
                  OrderedPartitionComplex.withTopLayer_refines
                    initial.dropTop topChoice.coarse
                    (by
                      simpa only [lowerInitial] using
                        topChoice.coarse_refines_initial)
              have hprefix :
                  coarsePrefix.Refines initial.dropTop :=
                OrderedPartitionComplex.Refines.trans
                  lowerCertificate.coarse_refines_initial
                  hprepared
              have happend :=
                OrderedPartitionComplex.appendTop_refines
                  hprefix
                  (OrderedFacePartitionRefines.refl upper)
              simpa [coarse, coarsePrefix, upper] using happend
            coarse_topLayer_eq := by
              simp [coarse, upper]
            fine_topLayer_eq := by
              simp [fine, upper]
            index_lt := by
              exact landing.index_lt_length
            mixedRegular := by
              intro q
              cases q using Fin.lastCases with
              | last =>
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.appendTop_partition_last,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_last, Fin.succ_last]
                  change
                    IsPreliminaryOrderedRegular
                      topChoice.fine upper
                      (landing.tolerance (Fin.last r)
                        (landing.index (Fin.last r)))
                  simpa [landing, chosen] using
                    topChoice.fine_regular
              | cast i =>
                  have hregular :=
                    lowerCertificate.mixedRegular i
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc, Fin.succ_castSucc]
                  change
                    @IsPreliminaryOrderedRegular
                      G _ _ k i.1
                      (lowerCertificate.fine.partition
                        i.castSucc)
                      (lowerCertificate.coarse.partition
                        i.succ)
                      (landing.tolerance i.castSucc
                        (landing.index i.castSucc))
                  rw [show landing.tolerance i.castSucc =
                      lowerLanding.tolerance i by
                        simp [landing]]
                  rw [show landing.index i.castSucc =
                      lowerLanding.index i by
                        simp [landing]]
                  rw [← congrFun hindexLower i]
                  exact hregular
            gap_nonneg := by
              intro q
              cases q using Fin.lastCases with
              | last =>
                  have hgap := topChoice.gap_nonneg
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.appendTop_partition_last,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_last, Fin.succ_last]
                  change
                    0 ≤
                      orderedLayerAtomEnergy
                          topChoice.fine upper -
                        orderedLayerAtomEnergy
                          lowerCertificate.coarse.topLayer
                          upper
                  rw [hlowerCoarseTop]
                  exact hgap
              | cast i =>
                  have hgap :=
                    lowerCertificate.gap_nonneg i
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc, Fin.succ_castSucc]
                  convert hgap using 1
            gap_le := by
              intro q
              cases q using Fin.lastCases with
              | last =>
                  have hgap := topChoice.gap_le
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.appendTop_partition_last,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_last, Fin.succ_last]
                  change
                    orderedLayerAtomEnergy
                          topChoice.fine upper -
                        orderedLayerAtomEnergy
                          lowerCertificate.coarse.topLayer
                          upper ≤
                      (Fintype.card
                        (OrderedFace k (r + 1)) : ℝ) /
                          (landing.length (Fin.last r) : ℝ)
                  rw [hlowerCoarseTop]
                  simpa [landing] using hgap
              | cast i =>
                  have hgap :=
                    lowerCertificate.gap_le i
                  simp only [fine, finePrefix, coarse,
                    coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc, Fin.succ_castSucc]
                  change
                    orderedLayerAtomEnergy
                          (lowerCertificate.fine.partition
                            i.castSucc)
                          (lowerCertificate.coarse.partition
                            i.succ) -
                        orderedLayerAtomEnergy
                          (lowerCertificate.coarse.partition
                            i.castSucc)
                          (lowerCertificate.coarse.partition
                            i.succ) ≤
                      (Fintype.card
                        (OrderedFace k (i.1 + 1)) : ℝ) /
                          (landing.length i.castSucc : ℝ)
                  rw [show landing.length i.castSucc =
                      lowerLanding.length i by
                        simp [landing]]
                  exact hgap
            coarse_complexity := by
              intro q
              cases q using Fin.lastCases with
              | last =>
                  intro e
                  change OrderedFace k r at e
                  have hcomplexity :=
                    topChoice.coarse_complexity e
                  simp only [coarse, coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc]
                  change
                    FacePartition.complexity
                        (lowerCertificate.coarse.partition
                          (Fin.last r) e) ≤
                      fixedUpperLayerComplexityFactor
                          r (landing.budget (Fin.last r))
                          (landing.index (Fin.last r)) *
                        FacePartition.complexity
                          (initial.partition
                            (Fin.last r).castSucc e)
                  have heq :
                      lowerCertificate.coarse.partition
                          (Fin.last r) e =
                        topChoice.coarse e :=
                    congrFun hlowerCoarseTop e
                  rw [heq]
                  simp only [landing, chosen,
                    Landing.budget_node_last,
                    Landing.index_node_last]
                  convert hcomplexity using 1; rfl
              | cast i =>
                  intro e
                  change OrderedFace k i.1 at e
                  have hcomplexity :=
                    lowerCertificate.coarse_complexity i e
                  simp only [coarse, coarsePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc]
                  change
                    FacePartition.complexity
                        (lowerCertificate.coarse.partition
                          i.castSucc e) ≤
                      fixedUpperLayerComplexityFactor
                          i.1 (landing.budget i.castSucc)
                          (landing.index i.castSucc) *
                        FacePartition.complexity
                          (initial.partition
                            i.castSucc.castSucc e)
                  rw [show landing.budget i.castSucc =
                      lowerLanding.budget i by
                        simp [landing]]
                  rw [show landing.index i.castSucc =
                      lowerLanding.index i by
                        simp [landing]]
                  rw [← congrFun hindexLower i]
                  simp only [prepared,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc,
                    OrderedPartitionComplex.dropTop] at hcomplexity
                  convert hcomplexity using 1
            fine_complexity := by
              intro q
              cases q using Fin.lastCases with
              | last =>
                  intro e
                  change OrderedFace k r at e
                  have hcomplexity :=
                    topChoice.fine_complexity e
                  simp only [fine, finePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_last]
                  change
                    FacePartition.complexity
                        (topChoice.fine e) ≤
                      fixedUpperLayerComplexityFactor
                          r (landing.budget (Fin.last r))
                          (landing.index (Fin.last r) + 1) *
                        FacePartition.complexity
                          (initial.partition
                            (Fin.last r).castSucc e)
                  simp only [landing, chosen,
                    Landing.budget_node_last,
                    Landing.index_node_last]
                  convert hcomplexity using 1
                  rfl
              | cast i =>
                  intro e
                  change OrderedFace k i.1 at e
                  have hcomplexity :=
                    lowerCertificate.fine_complexity i e
                  simp only [fine, finePrefix,
                    OrderedPartitionComplex.appendTop_partition_castSucc,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc]
                  change
                    FacePartition.complexity
                        (lowerCertificate.fine.partition
                          i.castSucc e) ≤
                      fixedUpperLayerComplexityFactor
                          i.1 (landing.budget i.castSucc)
                          (landing.index i.castSucc + 1) *
                        FacePartition.complexity
                          (initial.partition
                            i.castSucc.castSucc e)
                  rw [show landing.budget i.castSucc =
                      lowerLanding.budget i by
                        simp [landing]]
                  rw [show landing.index i.castSucc =
                      lowerLanding.index i by
                        simp [landing]]
                  rw [← congrFun hindexLower i]
                  simp only [prepared,
                    OrderedPartitionComplex.withTopLayer,
                    Fin.lastCases_castSucc,
                    OrderedPartitionComplex.dropTop] at hcomplexity
                  convert hcomplexity using 1 }
          exact ⟨{
            landing := landing
            certificate := certificate
            index_eq := rfl }⟩

theorem exists_landing_certificate
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (S : AdaptiveCoarseTargetSchedule k r)
    (hS : S.IsAdmissible) :
    ∃ P : S.Landing,
      ∃ R :
          CoarseTargetOrderedComplexRegularityCertificate
            G k r initial P.tolerance P.budget P.length,
        R.index = P.index := by
  obtain ⟨realization⟩ :=
    Realization.nonempty initial S hS
  exact
    ⟨realization.landing, realization.certificate,
      realization.index_eq⟩

end AdaptiveCoarseTargetSchedule

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.TowerDominatingGrowth
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

structure DescendingGrowthHierarchy
    (F : NatGrowthFunction) (depth : ℕ) where
  level : Fin (depth + 1) → ℕ
  step_eq :
    ∀ i : Fin depth,
      level i.castSucc = F (level i.succ)

namespace DescendingGrowthHierarchy

theorem lower_le_growth
    {F : NatGrowthFunction} {depth : ℕ}
    (H : DescendingGrowthHierarchy F depth)
    (i : Fin depth) :
    H.level i.succ ≤ F (H.level i.succ) := by
  exact (Nat.le_succ _).trans
    (F.above_diagonal (H.level i.succ))

theorem growth_eq_upper
    {F : NatGrowthFunction} {depth : ℕ}
    (H : DescendingGrowthHierarchy F depth)
    (i : Fin depth) :
    F (H.level i.succ) = H.level i.castSucc :=
  (H.step_eq i).symm

theorem lower_le_growth_le_upper
    {F : NatGrowthFunction} {depth : ℕ}
    (H : DescendingGrowthHierarchy F depth)
    (i : Fin depth) :
    H.level i.succ ≤ F (H.level i.succ) ∧
      F (H.level i.succ) ≤ H.level i.castSucc := by
  exact ⟨H.lower_le_growth i,
    (H.growth_eq_upper i).le⟩

theorem antitone
    {F : NatGrowthFunction} {depth : ℕ}
    (H : DescendingGrowthHierarchy F depth) :
    Antitone H.level := by
  rw [Fin.antitone_iff_succ_le]
  intro i
  exact (H.lower_le_growth i).trans_eq
    (H.growth_eq_upper i)

end DescendingGrowthHierarchy

def canonicalDescendingGrowthHierarchy
    (F : NatGrowthFunction) (depth bottom : ℕ) :
    DescendingGrowthHierarchy F depth where
  level q :=
    (F.toFun ^[depth - q.1]) bottom
  step_eq := by
    intro i
    have hexponent :
        depth - i.castSucc.1 =
          (depth - i.succ.1) + 1 := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [hexponent]
    exact Function.iterate_succ_apply'
      F.toFun (depth - i.succ.1) bottom

@[simp]
theorem canonicalDescendingGrowthHierarchy_last
    (F : NatGrowthFunction) (depth bottom : ℕ) :
    (canonicalDescendingGrowthHierarchy
      F depth bottom).level (Fin.last depth) =
        bottom := by
  simp [canonicalDescendingGrowthHierarchy]

@[simp]
theorem canonicalDescendingGrowthHierarchy_zero
    (F : NatGrowthFunction) (depth bottom : ℕ) :
    (canonicalDescendingGrowthHierarchy
      F depth bottom).level 0 =
        (F.toFun ^[depth]) bottom := by
  simp [canonicalDescendingGrowthHierarchy]

noncomputable def growthComplexRegularityTolerance
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction) :
    (j : Fin r) → ℕ → ℝ :=
  fun j =>
    growthRegularityTolerance
      k j.1 (initialBound j.castSucc) F

noncomputable def growthComplexRegularityBudget
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction) :
    (j : Fin r) → ℕ → ℕ :=
  fun j =>
    growthRegularityBudget
      k j.1 (initialBound j.castSucc) F

noncomputable def growthComplexRegularityLength
    (k r : ℕ) (γ : Fin r → ℝ) :
    Fin r → ℕ :=
  fun j =>
    growthRegularityLength k j.1 (γ j)

noncomputable def selectedGrowthCoarseComplexityBound
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (index : Fin r → ℕ)
    (j : Fin r) : ℕ :=
  growthRegularityComplexity
    k j.1 (initialBound j.castSucc) F (index j)

noncomputable def selectedGrowthFineComplexityBound
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (index : Fin r → ℕ)
    (j : Fin r) : ℕ :=
  growthRegularityComplexity
    k j.1 (initialBound j.castSucc) F (index j + 1)

noncomputable def selectedGrowthCoarseLayerComplexityBound
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (index : Fin r → ℕ) :
    Fin (r + 1) → ℕ :=
  Fin.lastCases
    (initialBound (Fin.last r))
    (fun j =>
      selectedGrowthCoarseComplexityBound
        k r initialBound F index j)

noncomputable def selectedGrowthFineLayerComplexityBound
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (index : Fin r → ℕ) :
    Fin (r + 1) → ℕ :=
  Fin.lastCases
    (initialBound (Fin.last r))
    (fun j =>
      selectedGrowthFineComplexityBound
        k r initialBound F index j)

theorem growthComplexRegularityTolerance_pos
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction) :
    ∀ j n,
      0 <
        growthComplexRegularityTolerance
          k r initialBound F j n := by
  intro j n
  exact growthRegularityTolerance_pos
    k j.1 (initialBound j.castSucc) F n

theorem growthComplexRegularityBudget_spec
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction) :
    ∀ j n,
      (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) <
        (growthComplexRegularityBudget
            k r initialBound F j n : ℝ) *
          (growthComplexRegularityTolerance
            k r initialBound F j n) ^ 2 := by
  intro j n
  exact growthRegularityBudget_spec
    k j.1 (initialBound j.castSucc) F n

theorem growthComplexRegularityLength_pos
    (k r : ℕ) (γ : Fin r → ℝ) :
    ∀ j,
      0 <
        growthComplexRegularityLength k r γ j := by
  intro j
  exact growthRegularityLength_pos k j.1 (γ j)

structure GrowthFunctionOrderedComplexRegularityCertificate
    (G : Type*) [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (γ : Fin r → ℝ) where
  index : Fin r → ℕ
  coarse : OrderedPartitionComplex G k r
  fine : OrderedPartitionComplex G k r
  refines : fine.Refines coarse
  coarse_refines_initial : coarse.Refines initial
  coarse_topLayer_eq :
    coarse.topLayer = initial.topLayer
  fine_topLayer_eq :
    fine.topLayer = initial.topLayer
  index_lt :
    ∀ j : Fin r,
      index j <
        growthRegularityLength k j.1 (γ j)
  regular :
    IsFullyPreliminaryOrderedRegular fine
      (fun j =>
        1 /
          (F (selectedGrowthCoarseComplexityBound
            k r initialBound F index j) : ℝ))
  gap_nonneg :
    ∀ j : Fin r,
      0 ≤
        orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (fine.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (fine.partition j.succ)
  gap_le :
    ∀ j : Fin r,
      orderedLayerAtomEnergy
            (fine.partition j.castSucc)
            (fine.partition j.succ) -
          orderedLayerAtomEnergy
            (coarse.partition j.castSucc)
            (fine.partition j.succ) ≤
        γ j
  coarse_complexity :
    ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
      FacePartition.complexity
          (coarse.partition q e) ≤
        selectedGrowthCoarseLayerComplexityBound
          k r initialBound F index q
  fine_complexity :
    ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
      FacePartition.complexity
          (fine.partition q e) ≤
        selectedGrowthFineLayerComplexityBound
          k r initialBound F index q

namespace GrowthFunctionOrderedComplexRegularityCertificate

def localCertificate
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound F γ)
    (j : Fin r) :
    GrowthFunctionFixedUpperCertificate
      G k j.1 (initialBound j.castSucc)
      (initial.partition j.castSucc)
      (R.fine.partition j.succ)
      F (γ j) where
  index := R.index j
  index_lt := R.index_lt j
  coarse := R.coarse.partition j.castSucc
  fine := R.fine.partition j.castSucc
  refines := R.refines j.castSucc
  coarse_refines_initial :=
    R.coarse_refines_initial j.castSucc
  fine_regular := by
    simpa [selectedGrowthCoarseComplexityBound] using
      R.regular j
  gap_nonneg := R.gap_nonneg j
  gap_le := R.gap_le j
  coarse_complexity := by
    intro e
    have h := R.coarse_complexity j.castSucc e
    simp only [selectedGrowthCoarseLayerComplexityBound,
      selectedGrowthCoarseComplexityBound,
      Fin.lastCases_castSucc] at h
    convert h using 1
  fine_complexity := by
    intro e
    have h := R.fine_complexity j.castSucc e
    simp only [selectedGrowthFineLayerComplexityBound,
      selectedGrowthFineComplexityBound,
      Fin.lastCases_castSucc] at h
    convert h using 1

theorem coarse_upper_complexity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound F γ)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    FacePartition.complexity
        (R.coarse.partition j.succ e) ≤
      selectedGrowthCoarseLayerComplexityBound
        k r initialBound F R.index j.succ :=
  R.coarse_complexity j.succ e

theorem fine_upper_complexity
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound F γ)
    (j : Fin r) (e : OrderedFace k (j.1 + 1)) :
    FacePartition.complexity
        (R.fine.partition j.succ e) ≤
      selectedGrowthFineLayerComplexityBound
        k r initialBound F R.index j.succ :=
  R.fine_complexity j.succ e

end GrowthFunctionOrderedComplexRegularityCertificate

theorem GrowthFunctionOrderedComplexRegularityCertificate.nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    (initial : OrderedPartitionComplex G k r)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (γ : Fin r → ℝ)
    (hγ : ∀ j, 0 < γ j)
    (hinitial :
      ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
        FacePartition.complexity
          (initial.partition q e) ≤ initialBound q) :
    Nonempty
      (GrowthFunctionOrderedComplexRegularityCertificate
        G k r initial initialBound F γ) := by
  let τ : (j : Fin r) → ℕ → ℝ :=
    growthComplexRegularityTolerance
      k r initialBound F
  let B : (j : Fin r) → ℕ → ℕ :=
    growthComplexRegularityBudget
      k r initialBound F
  let L : Fin r → ℕ :=
    growthComplexRegularityLength k r γ
  obtain ⟨R⟩ :=
    StrongOrderedComplexRegularityCertificate.nonempty
      initial τ B L
      (fun j n =>
        (growthComplexRegularityTolerance_pos
          k r initialBound F j n).le)
      (growthComplexRegularityBudget_spec
        k r initialBound F)
      (growthComplexRegularityLength_pos k r γ)
  refine ⟨{
    index := R.index
    coarse := R.coarse
    fine := R.fine
    refines := R.refines
    coarse_refines_initial :=
      R.coarse_refines_initial
    coarse_topLayer_eq := R.coarse_topLayer_eq
    fine_topLayer_eq := R.fine_topLayer_eq
    index_lt := ?_
    regular := ?_
    gap_nonneg := R.gap_nonneg
    gap_le := ?_
    coarse_complexity := ?_
    fine_complexity := ?_ }⟩
  · intro j
    simpa [L, growthComplexRegularityLength] using
      R.index_lt j
  · intro j
    have hregular := R.regular j
    simpa [τ, growthComplexRegularityTolerance,
      selectedOrderedComplexTolerance,
      selectedGrowthCoarseComplexityBound,
      growthRegularityTolerance_eq] using hregular
  · intro j
    exact (R.gap_le j).trans
      (by
        simpa [L, growthComplexRegularityLength] using
          (orderedFace_card_div_growthRegularityLength_lt
            (hγ j)).le)
  · intro q
    cases q using Fin.lastCases with
    | last =>
        intro e
        have htop := congrFun R.coarse_topLayer_eq e
        simp only [OrderedPartitionComplex.topLayer] at htop
        rw [htop]
        simpa [selectedGrowthCoarseLayerComplexityBound] using
          hinitial (Fin.last r) e
    | cast i =>
        intro e
        have hcomplexity := R.coarse_complexity i e
        calc
          FacePartition.complexity
              (R.coarse.partition i.castSucc e) ≤
              fixedUpperLayerComplexityFactor
                  i.1 (B i) (R.index i) *
                FacePartition.complexity
                  (initial.partition i.castSucc e) := by
            simpa [B, growthComplexRegularityBudget] using
              hcomplexity
          _ ≤
              fixedUpperLayerComplexityFactor
                  i.1 (B i) (R.index i) *
                initialBound i.castSucc :=
            Nat.mul_le_mul_left _
              (hinitial i.castSucc e)
          _ =
              selectedGrowthCoarseLayerComplexityBound
                k r initialBound F R.index i.castSucc := by
            simp only [
              selectedGrowthCoarseLayerComplexityBound,
              selectedGrowthCoarseComplexityBound,
              Fin.lastCases_castSucc]
            rw [growthRegularityComplexity_eq_factor_mul]
            rfl
  · intro q
    cases q using Fin.lastCases with
    | last =>
        intro e
        have htop := congrFun R.fine_topLayer_eq e
        simp only [OrderedPartitionComplex.topLayer] at htop
        rw [htop]
        simpa [selectedGrowthFineLayerComplexityBound] using
          hinitial (Fin.last r) e
    | cast i =>
        intro e
        have hcomplexity := R.fine_complexity i e
        calc
          FacePartition.complexity
              (R.fine.partition i.castSucc e) ≤
              fixedUpperLayerComplexityFactor
                  i.1 (B i) (R.index i + 1) *
                FacePartition.complexity
                  (initial.partition i.castSucc e) := by
            simpa [B, growthComplexRegularityBudget] using
              hcomplexity
          _ ≤
              fixedUpperLayerComplexityFactor
                  i.1 (B i) (R.index i + 1) *
                initialBound i.castSucc :=
            Nat.mul_le_mul_left _
              (hinitial i.castSucc e)
          _ =
              selectedGrowthFineLayerComplexityBound
                k r initialBound F R.index i.castSucc := by
            simp only [
              selectedGrowthFineLayerComplexityBound,
              selectedGrowthFineComplexityBound,
              Fin.lastCases_castSucc]
            rw [growthRegularityComplexity_eq_factor_mul]
            rfl

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

noncomputable def growthRegularityOneStep
    (k j : ℕ) (F : NatGrowthFunction) (M : ℕ) : ℕ :=
  (2 ^ (j + 1)) ^
      growthRegularityStepBudget k j F M * M

@[simp]
theorem growthRegularityComplexity_succ_eq_oneStep
    (k j initialBound n : ℕ) (F : NatGrowthFunction) :
    growthRegularityComplexity
        k j initialBound F (n + 1) =
      growthRegularityOneStep k j F
        (growthRegularityComplexity
          k j initialBound F n) :=
  rfl

noncomputable def boundedGrowthRegularityOneStepMaximum
    (k j : ℕ) (F : NatGrowthFunction) : ℕ → ℕ
  | 0 => growthRegularityOneStep k j F 0
  | M + 1 =>
      max
        (boundedGrowthRegularityOneStepMaximum k j F M)
        (growthRegularityOneStep k j F (M + 1))

theorem growthRegularityOneStep_le_boundedMaximum
    (k j : ℕ) (F : NatGrowthFunction)
    {m M : ℕ} (hm : m ≤ M) :
    growthRegularityOneStep k j F m ≤
      boundedGrowthRegularityOneStepMaximum k j F M := by
  induction M generalizing m with
  | zero =>
      have hmzero : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      rfl
  | succ M ih =>
      rw [boundedGrowthRegularityOneStepMaximum]
      by_cases hlast : m = M + 1
      · subst m
        exact le_max_right _ _
      · have hmM : m ≤ M := by omega
        exact (ih hmM).trans (le_max_left _ _)

theorem boundedGrowthRegularityOneStepMaximum_monotone
    (k j : ℕ) (F : NatGrowthFunction) :
    Monotone
      (boundedGrowthRegularityOneStepMaximum k j F) := by
  apply monotone_nat_of_le_succ
  intro M
  rw [boundedGrowthRegularityOneStepMaximum]
  exact le_max_left _ _

noncomputable def finiteRankGrowthRegularityOneStepMaximum
    (k : ℕ) (F : NatGrowthFunction) (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
      max
        (finiteRankGrowthRegularityOneStepMaximum k F M r)
        (boundedGrowthRegularityOneStepMaximum k r F M)

theorem growthRegularityOneStep_le_finiteRankMaximum
    (k : ℕ) (F : NatGrowthFunction)
    {j r m M : ℕ} (hj : j < r) (hm : m ≤ M) :
    growthRegularityOneStep k j F m ≤
      finiteRankGrowthRegularityOneStepMaximum k F M r := by
  induction r generalizing j with
  | zero =>
      omega
  | succ r ih =>
      rw [finiteRankGrowthRegularityOneStepMaximum]
      by_cases hjlast : j = r
      · subst j
        exact
          (growthRegularityOneStep_le_boundedMaximum
            k r F hm).trans (le_max_right _ _)
      · have hjr : j < r := by omega
        exact (ih hjr).trans (le_max_left _ _)

theorem finiteRankGrowthRegularityOneStepMaximum_monotone
    (k r : ℕ) (F : NatGrowthFunction) :
    Monotone
      (fun M =>
        finiteRankGrowthRegularityOneStepMaximum
          k F M r) := by
  intro a b hab
  induction r with
  | zero =>
      simp [finiteRankGrowthRegularityOneStepMaximum]
  | succ r ih =>
      simp only [finiteRankGrowthRegularityOneStepMaximum]
      exact max_le_max ih
        (boundedGrowthRegularityOneStepMaximum_monotone
          k r F hab)

noncomputable def towerDominatingGrowth
    (k r : ℕ) (F : NatGrowthFunction) :
    NatGrowthFunction where
  toFun M :=
    max (M + 1)
      (max (F M)
        (finiteRankGrowthRegularityOneStepMaximum
          k F M r))
  monotone' := by
    intro a b hab
    exact max_le_max
      (Nat.add_le_add_right hab 1)
      (max_le_max
        (F.monotone hab)
        (finiteRankGrowthRegularityOneStepMaximum_monotone
          k r F hab))
  above_diagonal := by
    intro M
    exact le_max_left _ _

@[simp]
theorem towerDominatingGrowth_apply
    (k r : ℕ) (F : NatGrowthFunction) (M : ℕ) :
    towerDominatingGrowth k r F M =
      max (M + 1)
        (max (F M)
          (finiteRankGrowthRegularityOneStepMaximum
            k F M r)) :=
  rfl

theorem le_towerDominatingGrowth
    (k r : ℕ) (F : NatGrowthFunction) (M : ℕ) :
    F M ≤ towerDominatingGrowth k r F M := by
  rw [towerDominatingGrowth_apply]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem growthFunction_le_towerDominatingGrowth_of_le
    (k r : ℕ) (F : NatGrowthFunction)
    {m M : ℕ} (hm : m ≤ M) :
    F m ≤ towerDominatingGrowth k r F M := by
  exact (F.monotone hm).trans
    (le_towerDominatingGrowth k r F M)

theorem growthRegularityOneStep_le_towerDominatingGrowth
    (k r : ℕ) (F : NatGrowthFunction)
    (j : Fin r) {m M : ℕ} (hm : m ≤ M) :
    growthRegularityOneStep k j.1 F m ≤
      towerDominatingGrowth k r F M := by
  rw [towerDominatingGrowth_apply]
  exact
    (growthRegularityOneStep_le_finiteRankMaximum
      k F j.isLt hm).trans
      ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def towerDominatingGrowthIteration
    (k r : ℕ) (F : NatGrowthFunction) :
    ℕ → NatGrowthFunction
  | 0 => F
  | stage + 1 =>
      towerDominatingGrowth k r
        (towerDominatingGrowthIteration k r F stage)

@[simp]
theorem towerDominatingGrowthIteration_zero
    (k r : ℕ) (F : NatGrowthFunction) :
    towerDominatingGrowthIteration k r F 0 = F :=
  rfl

@[simp]
theorem towerDominatingGrowthIteration_succ
    (k r : ℕ) (F : NatGrowthFunction) (stage : ℕ) :
    towerDominatingGrowthIteration k r F (stage + 1) =
      towerDominatingGrowth k r
        (towerDominatingGrowthIteration k r F stage) :=
  rfl

theorem le_towerDominatingGrowthIteration
    (k r : ℕ) (F : NatGrowthFunction) :
    ∀ stage M,
      F M ≤ towerDominatingGrowthIteration k r F stage M := by
  intro stage
  induction stage with
  | zero =>
      intro M
      exact le_rfl
  | succ stage ih =>
      intro M
      exact (ih M).trans
        (le_towerDominatingGrowth k r
          (towerDominatingGrowthIteration k r F stage) M)

theorem towerDominatingGrowthIteration_le_succ
    (k r : ℕ) (F : NatGrowthFunction)
    (stage M : ℕ) :
    towerDominatingGrowthIteration k r F stage M ≤
      towerDominatingGrowthIteration k r F (stage + 1) M := by
  exact le_towerDominatingGrowth k r
    (towerDominatingGrowthIteration k r F stage) M

theorem growthRegularityOneStep_le_nextGrowthIteration
    (k r : ℕ) (F : NatGrowthFunction)
    (stage : ℕ) (j : Fin r) {m M : ℕ} (hm : m ≤ M) :
    growthRegularityOneStep k j.1
        (towerDominatingGrowthIteration k r F stage) m ≤
      towerDominatingGrowthIteration k r F (stage + 1) M := by
  exact growthRegularityOneStep_le_towerDominatingGrowth
    k r
    (towerDominatingGrowthIteration k r F stage)
    j hm

theorem growthRegularityComplexity_succ_le_nextGrowthIteration
    (k r initialBound : ℕ) (F : NatGrowthFunction)
    (stage n : ℕ) (j : Fin r) :
    growthRegularityComplexity
        k j.1 initialBound
          (towerDominatingGrowthIteration k r F stage)
          (n + 1) ≤
      towerDominatingGrowthIteration k r F (stage + 1)
        (growthRegularityComplexity
          k j.1 initialBound
            (towerDominatingGrowthIteration k r F stage)
            n) := by
  rw [growthRegularityComplexity_succ_eq_oneStep]
  exact growthRegularityOneStep_le_nextGrowthIteration
    k r F stage j le_rfl

theorem towerDominatingGrowthIteration_reciprocal_le
    (k r : ℕ) (F : NatGrowthFunction)
    (stage M : ℕ) :
    1 /
        (towerDominatingGrowthIteration
          k r F stage M : ℝ) ≤
      1 / (F M : ℝ) := by
  apply one_div_le_one_div_of_le
  · exact_mod_cast F.positive M
  · exact_mod_cast
      le_towerDominatingGrowthIteration
        k r F stage M

def finiteMaximum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, value =>
      max
        (finiteMaximum n (fun i => value i.castSucc))
        (value (Fin.last n))

theorem le_finiteMaximum :
    ∀ {n : ℕ} (value : Fin n → ℕ) (i : Fin n),
      value i ≤ finiteMaximum n value
  | 0, _, i => Fin.elim0 i
  | n + 1, value, i => by
      cases i using Fin.lastCases with
      | last =>
          rw [finiteMaximum]
          exact le_max_right _ _
      | cast i =>
          rw [finiteMaximum]
          exact
            (le_finiteMaximum
              (fun q => value q.castSucc) i).trans
              (le_max_left _ _)

namespace GrowthFunctionOrderedComplexRegularityCertificate

theorem selectedFineComplexity_le_nextGrowthIteration
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) :
    selectedGrowthFineComplexityBound
        k r initialBound
          (towerDominatingGrowthIteration k r F stage)
          R.index j ≤
      towerDominatingGrowthIteration k r F (stage + 1)
        (selectedGrowthCoarseComplexityBound
          k r initialBound
            (towerDominatingGrowthIteration k r F stage)
            R.index j) := by
  exact growthRegularityComplexity_succ_le_nextGrowthIteration
    k r (initialBound j.castSucc) F stage (R.index j) j

theorem regular_with_requestedGrowth
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ) :
    IsFullyPreliminaryOrderedRegular R.fine
      (fun j =>
        1 /
          (F (selectedGrowthCoarseComplexityBound
            k r initialBound
              (towerDominatingGrowthIteration k r F stage)
              R.index j) : ℝ)) := by
  intro j e a b
  exact (R.regular j e a b).trans
    (towerDominatingGrowthIteration_reciprocal_le
      k r F stage
      (selectedGrowthCoarseComplexityBound
        k r initialBound
          (towerDominatingGrowthIteration k r F stage)
          R.index j))

noncomputable def selectedRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) :
    DescendingGrowthHierarchy
      (towerDominatingGrowthIteration k r F (stage + 1)) 1 :=
  canonicalDescendingGrowthHierarchy
    (towerDominatingGrowthIteration k r F (stage + 1)) 1
    (selectedGrowthCoarseComplexityBound
      k r initialBound
        (towerDominatingGrowthIteration k r F stage)
        R.index j)

@[simp]
theorem selectedRankTowerHierarchy_last
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) :
    (selectedRankTowerHierarchy R j).level (Fin.last 1) =
      selectedGrowthCoarseComplexityBound
        k r initialBound
          (towerDominatingGrowthIteration k r F stage)
          R.index j := by
  exact canonicalDescendingGrowthHierarchy_last
    (towerDominatingGrowthIteration k r F (stage + 1)) 1
    (selectedGrowthCoarseComplexityBound
      k r initialBound
        (towerDominatingGrowthIteration k r F stage)
        R.index j)

@[simp]
theorem selectedRankTowerHierarchy_zero
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) :
    (selectedRankTowerHierarchy R j).level 0 =
      towerDominatingGrowthIteration k r F (stage + 1)
        (selectedGrowthCoarseComplexityBound
          k r initialBound
            (towerDominatingGrowthIteration k r F stage)
            R.index j) := by
  simp [selectedRankTowerHierarchy]

theorem selectedFineComplexity_le_selectedRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) :
    selectedGrowthFineComplexityBound
        k r initialBound
          (towerDominatingGrowthIteration k r F stage)
          R.index j ≤
      (selectedRankTowerHierarchy R j).level 0 := by
  rw [selectedRankTowerHierarchy_zero]
  exact R.selectedFineComplexity_le_nextGrowthIteration j

theorem finePartitionComplexity_le_selectedRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (j : Fin r) (e : OrderedFace k j.1) :
    FacePartition.complexity
        (R.fine.partition j.castSucc e) ≤
      (selectedRankTowerHierarchy R j).level 0 := by
  exact
    ((R.localCertificate j).fine_complexity e).trans
      (R.selectedFineComplexity_le_selectedRankTowerHierarchy j)

noncomputable def selectedFineLayerMaximum
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ) : ℕ :=
  finiteMaximum (r + 1)
    (selectedGrowthFineLayerComplexityBound
      k r initialBound
        (towerDominatingGrowthIteration k r F stage)
        R.index)

noncomputable def selectedAllRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ) :
    DescendingGrowthHierarchy
      (towerDominatingGrowthIteration k r F (stage + 1)) r :=
  canonicalDescendingGrowthHierarchy
    (towerDominatingGrowthIteration k r F (stage + 1)) r
    (selectedFineLayerMaximum R)

@[simp]
theorem selectedAllRankTowerHierarchy_last
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ) :
    (selectedAllRankTowerHierarchy R).level (Fin.last r) =
      selectedFineLayerMaximum R := by
  exact canonicalDescendingGrowthHierarchy_last
    (towerDominatingGrowthIteration k r F (stage + 1)) r
    (selectedFineLayerMaximum R)

theorem selectedFineLayerComplexity_le_allRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (q : Fin (r + 1)) :
    selectedGrowthFineLayerComplexityBound
        k r initialBound
          (towerDominatingGrowthIteration k r F stage)
          R.index q ≤
      (selectedAllRankTowerHierarchy R).level q := by
  calc
    selectedGrowthFineLayerComplexityBound
          k r initialBound
            (towerDominatingGrowthIteration k r F stage)
            R.index q ≤
        selectedFineLayerMaximum R := by
          exact le_finiteMaximum _ q
    _ =
        (selectedAllRankTowerHierarchy R).level
          (Fin.last r) := by
          symm
          exact selectedAllRankTowerHierarchy_last R
    _ ≤
        (selectedAllRankTowerHierarchy R).level q := by
          exact (selectedAllRankTowerHierarchy R).antitone
            (Fin.le_last q)

theorem fineComplexity_le_allRankTowerHierarchy
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {γ : Fin r → ℝ}
    {stage : ℕ}
    (R : GrowthFunctionOrderedComplexRegularityCertificate
      G k r initial initialBound
        (towerDominatingGrowthIteration k r F stage) γ)
    (q : Fin (r + 1)) (e : OrderedFace k q.1) :
    FacePartition.complexity
        (R.fine.partition q e) ≤
      (selectedAllRankTowerHierarchy R).level q := by
  exact (R.fine_complexity q e).trans
    (R.selectedFineLayerComplexity_le_allRankTowerHierarchy q)

end GrowthFunctionOrderedComplexRegularityCertificate

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.SourceFullCoarseTargetRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

noncomputable def sourceFullCommonTolerance
    {r : ℕ} (F : NatGrowthFunction)
    (scale : Fin (r + 1) → ℕ) : ℝ :=
  1 / (F (scale 0) : ℝ)

noncomputable def sourceFullRankGap
    {r : ℕ} (F : NatGrowthFunction)
    (scale : Fin (r + 1) → ℕ)
    (j : Fin r) : ℝ :=
  1 / (F (scale j.succ) : ℝ) ^ 2

theorem sourceFullCommonTolerance_pos
    {r : ℕ} (F : NatGrowthFunction)
    (scale : Fin (r + 1) → ℕ) :
    0 < sourceFullCommonTolerance F scale := by
  unfold sourceFullCommonTolerance
  exact one_div_pos.mpr
    (by exact_mod_cast F.positive (scale 0))

theorem sourceFullRankGap_pos
    {r : ℕ} (F : NatGrowthFunction)
    (scale : Fin (r + 1) → ℕ)
    (j : Fin r) :
    0 < sourceFullRankGap F scale j := by
  unfold sourceFullRankGap
  exact one_div_pos.mpr
    (sq_pos_of_pos
      (by exact_mod_cast F.positive (scale j.succ)))

def adaptiveSelectedCoarseLayerBound
    {k r : ℕ}
    (initialBound : Fin (r + 1) → ℕ)
    {S : AdaptiveCoarseTargetSchedule k r}
    (P : S.Landing) :
    Fin (r + 1) → ℕ :=
  Fin.lastCases
    (initialBound (Fin.last r))
    (fun j =>
      fixedUpperLayerComplexityFactor
          j.1 (P.budget j) (P.index j) *
        initialBound j.castSucc)

structure SourceFullCoarseTargetSchedule
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) where
  schedule : AdaptiveCoarseTargetSchedule k r
  schedule_admissible : schedule.IsAdmissible
  scale : schedule.Landing → Fin (r + 1) → ℕ
  scaleFloor_le_deepest :
    ∀ P, scaleFloor ≤ scale P (Fin.last r)
  scale_hierarchy :
    ∀ P (j : Fin r),
      F (scale P j.succ) ≤ scale P j.castSucc
  selected_tolerance_le_common :
    ∀ P (j : Fin r),
      P.tolerance j (P.index j) ≤
        sourceFullCommonTolerance F (scale P)
  reciprocal_gap_le :
    ∀ P (j : Fin r),
      (Fintype.card
          (OrderedFace k (j.1 + 1)) : ℝ) /
            (P.length j : ℝ) ≤
        sourceFullRankGap F (scale P) j
  selected_coarse_bound :
    ∀ P q,
      adaptiveSelectedCoarseLayerBound initialBound P q ≤
        scale P q

namespace SourceFullCoarseTargetSchedule

theorem scale_antitone
    {k r : ℕ}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : SourceFullCoarseTargetSchedule
      k r initialBound F scaleFloor)
    (P : S.schedule.Landing) :
    Antitone (S.scale P) := by
  rw [Fin.antitone_iff_succ_le]
  intro j
  exact
    (Nat.le_succ _).trans
      ((F.above_diagonal (S.scale P j.succ)).trans
        (S.scale_hierarchy P j))

theorem scaleFloor_le
    {k r : ℕ}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : SourceFullCoarseTargetSchedule
      k r initialBound F scaleFloor)
    (P : S.schedule.Landing)
    (q : Fin (r + 1)) :
    scaleFloor ≤ S.scale P q := by
  exact (S.scaleFloor_le_deepest P).trans
    (S.scale_antitone P (Fin.le_last q))

structure Certificate
    {G : Type*} [Fintype G] [DecidableEq G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) where
  tolerance : (j : Fin r) → ℕ → ℝ
  budget : (j : Fin r) → ℕ → ℕ
  length : Fin r → ℕ
  regularity :
    CoarseTargetOrderedComplexRegularityCertificate
      G k r initial tolerance budget length
  scale : Fin (r + 1) → ℕ
  scaleFloor_le : ∀ q, scaleFloor ≤ scale q
  scale_hierarchy :
    ∀ j : Fin r,
      F (scale j.succ) ≤ scale j.castSucc
  selected_tolerance_nonneg :
    ∀ j : Fin r,
      0 ≤
        selectedOrderedComplexTolerance
          tolerance regularity.index j
  selected_tolerance_le_common :
    ∀ j : Fin r,
      selectedOrderedComplexTolerance
          tolerance regularity.index j ≤
        sourceFullCommonTolerance F scale
  rank_gap_le :
    ∀ j : Fin r,
      regularity.toCoarseFine.coarseUpperLayerAtomEnergyGap j ≤
        sourceFullRankGap F scale j
  coarse_complexity :
    ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
      FacePartition.complexity
          (regularity.coarse.partition q e) ≤
        scale q

theorem certificate_nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : SourceFullCoarseTargetSchedule
      k r initialBound F scaleFloor)
    (initial : OrderedPartitionComplex G k r)
    (hinitial :
      ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
        FacePartition.complexity
            (initial.partition q e) ≤
          initialBound q) :
    Nonempty
      (Certificate k r initial initialBound F scaleFloor) := by
  obtain ⟨P, R, hindex⟩ :=
    S.schedule.exists_landing_certificate
      initial S.schedule_admissible
  refine ⟨{
    tolerance := P.tolerance
    budget := P.budget
    length := P.length
    regularity := R
    scale := S.scale P
    scaleFloor_le := S.scaleFloor_le P
    scale_hierarchy := S.scale_hierarchy P
    selected_tolerance_nonneg := ?_
    selected_tolerance_le_common := ?_
    rank_gap_le := ?_
    coarse_complexity := ?_ }⟩
  · intro j
    simp only [selectedOrderedComplexTolerance]
    rw [congrFun hindex j]
    exact
      P.tolerance_nonneg S.schedule_admissible
        j (P.index j)
  · intro j
    simpa [selectedOrderedComplexTolerance, hindex] using
      S.selected_tolerance_le_common P j
  · intro j
    have hgap := R.gap_le j
    have hreciprocal := S.reciprocal_gap_le P j
    change
      orderedLayerAtomEnergy
            (R.fine.partition j.castSucc)
            (R.coarse.partition j.succ) -
          orderedLayerAtomEnergy
            (R.coarse.partition j.castSucc)
            (R.coarse.partition j.succ) ≤
        sourceFullRankGap F (S.scale P) j
    exact hgap.trans hreciprocal
  · intro q
    cases q using Fin.lastCases with
    | last =>
        intro e
        have htop := congrFun R.coarse_topLayer_eq e
        simp only [OrderedPartitionComplex.topLayer] at htop
        rw [htop]
        calc
          FacePartition.complexity
                (initial.partition (Fin.last r) e) ≤
              initialBound (Fin.last r) :=
            hinitial (Fin.last r) e
          _ =
              adaptiveSelectedCoarseLayerBound
                initialBound P (Fin.last r) := by
            simp [adaptiveSelectedCoarseLayerBound]
          _ ≤ S.scale P (Fin.last r) :=
            S.selected_coarse_bound P (Fin.last r)
    | cast j =>
        intro e
        calc
          FacePartition.complexity
                (R.coarse.partition j.castSucc e) ≤
              fixedUpperLayerComplexityFactor
                    j.1 (P.budget j) (P.index j) *
                FacePartition.complexity
                    (initial.partition j.castSucc e) := by
            rw [← congrFun hindex j]
            exact R.coarse_complexity j e
          _ ≤
              fixedUpperLayerComplexityFactor
                    j.1 (P.budget j) (P.index j) *
                initialBound j.castSucc :=
            Nat.mul_le_mul_left _
              (hinitial j.castSucc e)
          _ =
              adaptiveSelectedCoarseLayerBound
                initialBound P j.castSucc := by
            simp [adaptiveSelectedCoarseLayerBound]
          _ ≤ S.scale P j.castSucc :=
            S.selected_coarse_bound P j.castSucc

def zero
    (k : ℕ)
    (initialBound : Fin 1 → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) :
    SourceFullCoarseTargetSchedule
      k 0 initialBound F scaleFloor where
  schedule := .nil
  schedule_admissible := trivial
  scale := fun _ _ =>
    max scaleFloor (initialBound 0)
  scaleFloor_le_deepest := by
    intro P
    exact le_max_left _ _
  scale_hierarchy := by
    intro P j
    exact Fin.elim0 j
  selected_tolerance_le_common := by
    intro P j
    exact Fin.elim0 j
  reciprocal_gap_le := by
    intro P j
    exact Fin.elim0 j
  selected_coarse_bound := by
    intro P q
    have hq : q = 0 := Fin.eq_zero q
    subst q
    change initialBound 0 ≤
      max scaleFloor (initialBound 0)
    exact le_max_right _ _

theorem certificate_nonempty_zero
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (k : ℕ)
    (initial : OrderedPartitionComplex G k 0)
    (initialBound : Fin 1 → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ)
    (hinitial :
      ∀ (q : Fin 1) (e : OrderedFace k q.1),
        FacePartition.complexity
            (initial.partition q e) ≤
          initialBound q) :
    Nonempty
      (Certificate k 0 initial initialBound F scaleFloor) :=
  (zero k initialBound F scaleFloor).certificate_nonempty
    initial hinitial

def nodeScale
    {k r length : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (topScale : ℕ)
    (lowerScale :
      ∀ i : Fin length,
        (next i).Landing → Fin (r + 1) → ℕ)
    (P :
      (AdaptiveCoarseTargetSchedule.node
        tolerance budget length next).Landing) :
    Fin (r + 2) → ℕ :=
  match P with
  | .node chosen lower =>
      Fin.lastCases topScale
        (lowerScale chosen lower)

@[simp]
theorem nodeScale_node
    {k r length : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (topScale : ℕ)
    (lowerScale :
      ∀ i : Fin length,
        (next i).Landing → Fin (r + 1) → ℕ)
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    nodeScale (tolerance := tolerance) (budget := budget)
        topScale lowerScale
        (AdaptiveCoarseTargetSchedule.Landing.node
          (tolerance := tolerance) (budget := budget)
          chosen lower) =
      Fin.lastCases topScale
        (lowerScale chosen lower) :=
  rfl

@[simp]
theorem nodeScale_node_last
    {k r length : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (topScale : ℕ)
    (lowerScale :
      ∀ i : Fin length,
        (next i).Landing → Fin (r + 1) → ℕ)
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    nodeScale (tolerance := tolerance) (budget := budget)
        topScale lowerScale
        (AdaptiveCoarseTargetSchedule.Landing.node
          (tolerance := tolerance) (budget := budget)
          chosen lower)
        (Fin.last (r + 1)) =
      topScale := by
  simp [nodeScale]

@[simp]
theorem nodeScale_node_castSucc
    {k r length : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (topScale : ℕ)
    (lowerScale :
      ∀ i : Fin length,
        (next i).Landing → Fin (r + 1) → ℕ)
    (chosen : Fin length)
    (lower : (next chosen).Landing)
    (q : Fin (r + 1)) :
    nodeScale (tolerance := tolerance) (budget := budget)
        topScale lowerScale
        (AdaptiveCoarseTargetSchedule.Landing.node
          (tolerance := tolerance) (budget := budget)
          chosen lower)
        q.castSucc =
      lowerScale chosen lower q := by
  simp [nodeScale]

@[simp]
theorem sourceFullCommonTolerance_nodeScale
    {k r length : ℕ}
    {tolerance : ℕ → ℝ}
    {budget : ℕ → ℕ}
    {next : Fin length → AdaptiveCoarseTargetSchedule k r}
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerScale :
      ∀ i : Fin length,
        (next i).Landing → Fin (r + 1) → ℕ)
    (chosen : Fin length)
    (lower : (next chosen).Landing) :
    sourceFullCommonTolerance F
        (nodeScale (tolerance := tolerance) (budget := budget)
          topScale lowerScale
          (AdaptiveCoarseTargetSchedule.Landing.node
            (tolerance := tolerance) (budget := budget)
            chosen lower)) =
      sourceFullCommonTolerance F
        (lowerScale chosen lower) := by
  unfold sourceFullCommonTolerance
  rw [show
    (0 : Fin (r + 2)) =
      (0 : Fin (r + 1)).castSucc by rfl]
  rw [nodeScale_node_castSucc]

def lowerInitialBound
    {r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (budget : ℕ → ℕ)
    {length : ℕ}
    (i : Fin length) :
    Fin (r + 1) → ℕ :=
  Fin.lastCases
    (fixedUpperLayerComplexityFactor r budget i.1 *
      initialBound (Fin.last r).castSucc)
    (fun q => initialBound q.castSucc.castSucc)

def node
    {k r : ℕ}
    {initialBound : Fin (r + 2) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (topScale : ℕ)
    (tolerance : ℕ → ℝ)
    (budget : ℕ → ℕ)
    (length : ℕ)
    (next :
      (i : Fin length) →
        SourceFullCoarseTargetSchedule
          k r (lowerInitialBound initialBound budget i)
            F (F topScale))
    (htolerance : ∀ n, 0 ≤ tolerance n)
    (hbudget :
      ∀ n,
        (Fintype.card
            (OrderedFace k (r + 1)) : ℝ) <
          (budget n : ℝ) * (tolerance n) ^ 2)
    (hlength : 0 < length)
    (hscaleFloor : scaleFloor ≤ topScale)
    (hinitialTop :
      initialBound (Fin.last (r + 1)) ≤ topScale)
    (htopTolerance :
      ∀ (i : Fin length)
          (P : (next i).schedule.Landing),
        tolerance i.1 ≤
          sourceFullCommonTolerance F ((next i).scale P))
    (htopGap :
      (Fintype.card
          (OrderedFace k (r + 1)) : ℝ) /
            (length : ℝ) ≤
        1 / (F topScale : ℝ) ^ 2) :
    SourceFullCoarseTargetSchedule
      k (r + 1) initialBound F scaleFloor where
  schedule :=
    .node tolerance budget length
      (fun i => (next i).schedule)
  schedule_admissible := by
    exact ⟨htolerance, hbudget, hlength,
      fun i => (next i).schedule_admissible⟩
  scale :=
    nodeScale topScale
      (fun i => (next i).scale)
  scaleFloor_le_deepest := by
    intro P
    cases P with
    | node chosen lower =>
        simpa only [nodeScale_node_last] using
          hscaleFloor
  scale_hierarchy := by
    intro P j
    cases P with
    | node chosen lower =>
        cases j using Fin.lastCases with
        | last =>
            simpa only [Fin.succ_last,
              nodeScale_node_last,
              nodeScale_node_castSucc] using
              (next chosen).scaleFloor_le_deepest lower
        | cast q =>
            simpa only [Fin.succ_castSucc,
              nodeScale_node_castSucc] using
              (next chosen).scale_hierarchy lower q
  selected_tolerance_le_common := by
    intro P j
    cases P with
    | node chosen lower =>
        cases j using Fin.lastCases with
        | last =>
            simpa only [
              AdaptiveCoarseTargetSchedule.Landing.tolerance_node_last,
              AdaptiveCoarseTargetSchedule.Landing.index_node_last,
              sourceFullCommonTolerance_nodeScale] using
              htopTolerance chosen lower
        | cast q =>
            simpa only [
              AdaptiveCoarseTargetSchedule.Landing.tolerance_node_castSucc,
              AdaptiveCoarseTargetSchedule.Landing.index_node_castSucc,
              sourceFullCommonTolerance_nodeScale] using
              (next chosen).selected_tolerance_le_common
                lower q
  reciprocal_gap_le := by
    intro P j
    cases P with
    | node chosen lower =>
        cases j using Fin.lastCases with
        | last =>
            simp only [
              AdaptiveCoarseTargetSchedule.Landing.length_node_last,
              sourceFullRankGap, Fin.succ_last,
              nodeScale_node_last, Fin.val_last]
            convert htopGap using 1
        | cast q =>
            simp only [
              AdaptiveCoarseTargetSchedule.Landing.length_node_castSucc,
              sourceFullRankGap, Fin.succ_castSucc,
              nodeScale_node_castSucc,
              Fin.val_castSucc]
            convert
              (next chosen).reciprocal_gap_le lower q using 1
            · congr 1
  selected_coarse_bound := by
    intro P q
    cases P with
    | node chosen lower =>
        cases q using Fin.lastCases with
        | last =>
            simpa [adaptiveSelectedCoarseLayerBound,
              nodeScale_node_last] using
              hinitialTop
        | cast q =>
            cases q using Fin.lastCases with
            | last =>
                simpa [adaptiveSelectedCoarseLayerBound,
                  lowerInitialBound,
                  nodeScale_node_castSucc] using
                  (next chosen).selected_coarse_bound
                    lower (Fin.last r)
            | cast j =>
                simpa [adaptiveSelectedCoarseLayerBound,
                  lowerInitialBound,
                  nodeScale_node_castSucc] using
                  (next chosen).selected_coarse_bound
                    lower j.castSucc

structure Bounded
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) where
  plan :
    SourceFullCoarseTargetSchedule
      k r initialBound F scaleFloor
  ceiling : ℕ
  scale_zero_le :
    ∀ P : plan.schedule.Landing,
      plan.scale P 0 ≤ ceiling

namespace Bounded

def castInitialBound
    {k r : ℕ}
    {initialBound newInitialBound :
      Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : Bounded k r initialBound F scaleFloor)
    (h : initialBound = newInitialBound) :
    Bounded k r newInitialBound F scaleFloor where
  plan := h ▸ S.plan
  ceiling := S.ceiling
  scale_zero_le := by
    subst newInitialBound
    exact S.scale_zero_le

theorem castInitialBound_ceiling
    {k r : ℕ} {initialBound newInitialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction} {scaleFloor : ℕ}
    (S : Bounded k r initialBound F scaleFloor)
    (h : initialBound = newInitialBound) :
    (S.castInitialBound h).ceiling = S.ceiling := rfl

end Bounded

def boundedZero
    (k : ℕ)
    (initialBound : Fin 1 → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) :
    Bounded k 0 initialBound F scaleFloor where
  plan := zero k initialBound F scaleFloor
  ceiling := max scaleFloor (initialBound 0)
  scale_zero_le := by
    intro P
    change
      max scaleFloor (initialBound 0) ≤
        max scaleFloor (initialBound 0)
    exact le_rfl

def factorLowerInitialBound
    {r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (factor : ℕ) :
    Fin (r + 1) → ℕ :=
  Fin.lastCases
    (factor * initialBound (Fin.last r).castSucc)
    (fun q => initialBound q.castSucc.castSucc)

noncomputable def sourceFullStageFactor
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale)) :
    ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      let previous :=
        sourceFullStageFactor
          initialBound F topScale lowerBuilder n
      let lower :=
        lowerBuilder
          (factorLowerInitialBound
            initialBound previous)
      let tolerance :=
        growthRegularityStepTolerance
          F lower.ceiling
      let budget :=
        orderedRemovalRegularityBudget
          k r tolerance
      (2 ^ (r + 1)) ^ budget * previous

noncomputable def sourceFullStageBound
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) :
    Fin (r + 1) → ℕ :=
  factorLowerInitialBound initialBound
    (sourceFullStageFactor
      initialBound F topScale lowerBuilder n)

noncomputable def sourceFullStagePlan
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) :
    Bounded k r
      (sourceFullStageBound
        initialBound F topScale lowerBuilder n)
      F (F topScale) :=
  lowerBuilder
    (sourceFullStageBound
      initialBound F topScale lowerBuilder n)

noncomputable def sourceFullStageTolerance
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) : ℝ :=
  growthRegularityStepTolerance F
    (sourceFullStagePlan
      initialBound F topScale lowerBuilder n).ceiling

noncomputable def sourceFullStageBudget
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) : ℕ :=
  orderedRemovalRegularityBudget k r
    (sourceFullStageTolerance
      initialBound F topScale lowerBuilder n)

@[simp]
theorem sourceFullStageFactor_zero
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale)) :
    sourceFullStageFactor
      initialBound F topScale lowerBuilder 0 = 1 :=
  rfl

@[simp]
theorem sourceFullStageFactor_succ
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) :
    sourceFullStageFactor
        initialBound F topScale lowerBuilder (n + 1) =
      (2 ^ (r + 1)) ^
          sourceFullStageBudget
            initialBound F topScale lowerBuilder n *
        sourceFullStageFactor
          initialBound F topScale lowerBuilder n :=
  rfl

theorem fixedUpperLayerComplexityFactor_sourceFullStageBudget
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale)) :
    ∀ n,
      fixedUpperLayerComplexityFactor r
          (sourceFullStageBudget
            initialBound F topScale lowerBuilder) n =
        sourceFullStageFactor
          initialBound F topScale lowerBuilder n := by
  intro n
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      change
        (2 ^ (r + 1)) ^
              sourceFullStageBudget
                initialBound F topScale lowerBuilder n *
            fixedUpperLayerComplexityFactor r
              (sourceFullStageBudget
                initialBound F topScale lowerBuilder) n =
          (2 ^ (r + 1)) ^
              sourceFullStageBudget
                initialBound F topScale lowerBuilder n *
            sourceFullStageFactor
              initialBound F topScale lowerBuilder n
      rw [ih]

theorem lowerInitialBound_sourceFullStageBudget
    {k r length : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (i : Fin length) :
    lowerInitialBound initialBound
        (sourceFullStageBudget
          initialBound F topScale lowerBuilder) i =
      sourceFullStageBound
        initialBound F topScale lowerBuilder i.1 := by
  funext q
  cases q using Fin.lastCases with
  | last =>
      simp [lowerInitialBound, sourceFullStageBound,
        factorLowerInitialBound,
        fixedUpperLayerComplexityFactor_sourceFullStageBudget]
  | cast q =>
      simp [lowerInitialBound, sourceFullStageBound,
        factorLowerInitialBound]

noncomputable def sourceFullStageNext
    {k r length : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (i : Fin length) :
    Bounded k r
      (lowerInitialBound initialBound
        (sourceFullStageBudget
          initialBound F topScale lowerBuilder) i)
      F (F topScale) :=
  (sourceFullStagePlan
      initialBound F topScale lowerBuilder i.1).castInitialBound
    (lowerInitialBound_sourceFullStageBudget
      initialBound F topScale lowerBuilder i).symm

@[simp]
theorem sourceFullStageNext_ceiling
    {k r length : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (i : Fin length) :
    (sourceFullStageNext
      initialBound F topScale lowerBuilder i).ceiling =
      (sourceFullStagePlan
        initialBound F topScale lowerBuilder i.1).ceiling :=
  Bounded.castInitialBound_ceiling
    (sourceFullStagePlan initialBound F topScale lowerBuilder i.1)
    (lowerInitialBound_sourceFullStageBudget initialBound F topScale lowerBuilder i).symm

theorem sourceFullStageTolerance_pos
    {k r : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (n : ℕ) :
    0 <
      sourceFullStageTolerance
        initialBound F topScale lowerBuilder n := by
  exact growthRegularityStepTolerance_pos F
    (sourceFullStagePlan
      initialBound F topScale lowerBuilder n).ceiling

private theorem boundedNode
    {k r : ℕ}
    {initialBound : Fin (r + 2) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (topScale : ℕ)
    (tolerance : ℕ → ℝ)
    (budget : ℕ → ℕ)
    (length : ℕ)
    (next :
      (i : Fin length) →
        Bounded
          k r (lowerInitialBound initialBound budget i)
            F (F topScale))
    (htolerance : ∀ n, 0 ≤ tolerance n)
    (hbudget :
      ∀ n,
        (Fintype.card
            (OrderedFace k (r + 1)) : ℝ) <
          (budget n : ℝ) * (tolerance n) ^ 2)
    (hlength : 0 < length)
    (hscaleFloor : scaleFloor ≤ topScale)
    (hinitialTop :
      initialBound (Fin.last (r + 1)) ≤ topScale)
    (htopTolerance :
      ∀ (i : Fin length)
          (P : (next i).plan.schedule.Landing),
        tolerance i.1 ≤
          sourceFullCommonTolerance F ((next i).plan.scale P))
    (htopGap :
      (Fintype.card
          (OrderedFace k (r + 1)) : ℝ) /
            (length : ℝ) ≤
        1 / (F topScale : ℝ) ^ 2) :
    Nonempty (Bounded k (r + 1) initialBound F scaleFloor) := by
  let plan : SourceFullCoarseTargetSchedule k (r + 1) initialBound F scaleFloor :=
    node topScale tolerance budget length (fun i => (next i).plan)
      htolerance hbudget hlength hscaleFloor hinitialTop htopTolerance htopGap
  let ceiling : ℕ :=
    finiteMaximum length
      (fun i => (next i).ceiling)
  refine ⟨{
    plan := plan
    ceiling := ceiling
    scale_zero_le := ?_ }⟩
  intro P
  cases P with
  | node chosen lower =>
      dsimp only [plan, ceiling, node]
      change
        nodeScale topScale
            (fun i => (next i).plan.scale)
            (AdaptiveCoarseTargetSchedule.Landing.node
              chosen lower) 0 ≤
          finiteMaximum length
            (fun i => (next i).ceiling)
      rw [show
        (0 : Fin (r + 2)) =
          (0 : Fin (r + 1)).castSucc by rfl]
      rw [nodeScale_node_castSucc]
      exact
        ((next chosen).scale_zero_le lower).trans
          (le_finiteMaximum
            (fun i => (next i).ceiling) chosen)

private theorem next_tolerance
    {r k : ℕ} {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction} {scaleFloor : ℕ}
    (S : Bounded k r initialBound F scaleFloor)
    (c : ℕ) (he : S.ceiling = c)
    (P : S.plan.schedule.Landing) :
    growthRegularityStepTolerance F c ≤ sourceFullCommonTolerance F (S.plan.scale P) := by
  have hscale := (S.scale_zero_le P).trans_eq he
  unfold growthRegularityStepTolerance sourceFullCommonTolerance
  apply one_div_le_one_div_of_le
  · exact_mod_cast F.positive (S.plan.scale P 0)
  · exact_mod_cast F.monotone hscale

private theorem stage_tolerance
    {k r length : ℕ}
    (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder :
      (bound : Fin (r + 1) → ℕ) →
        Bounded k r bound F (F topScale))
    (i : Fin length) :
    ∀ P : (sourceFullStageNext initialBound F topScale lowerBuilder i).plan.schedule.Landing,
      sourceFullStageTolerance initialBound F topScale lowerBuilder i.1 ≤
        sourceFullCommonTolerance F
          ((sourceFullStageNext initialBound F topScale lowerBuilder i).plan.scale P) :=
  next_tolerance
    (sourceFullStageNext initialBound F topScale lowerBuilder i)
    (sourceFullStagePlan initialBound F topScale lowerBuilder i.1).ceiling
    (sourceFullStageNext_ceiling initialBound F topScale lowerBuilder i)

private theorem stage_budget
    {k r : ℕ} (initialBound : Fin (r + 2) → ℕ) (F : NatGrowthFunction)
    (topScale : ℕ)
    (lowerBuilder : (bound : Fin (r + 1) → ℕ) → Bounded k r bound F (F topScale))
    (n : ℕ) :
    (Fintype.card (OrderedFace k (r + 1)) : ℝ) <
      (sourceFullStageBudget initialBound F topScale lowerBuilder n : ℝ) *
      (sourceFullStageTolerance initialBound F topScale lowerBuilder n) ^ 2 := by
  unfold sourceFullStageBudget
  exact orderedRemovalRegularityBudget_spec
    (sourceFullStageTolerance_pos initialBound F topScale lowerBuilder n)

private theorem bounded_stage
    {k r scaleFloor : ℕ} (initialBound : Fin (r + 2) → ℕ)
    (F : NatGrowthFunction) (topScale length : ℕ)
    (lowerBuilder : (bound : Fin (r + 1) → ℕ) → Bounded k r bound F (F topScale))
    (hlength : 0 < length)
    (hle : scaleFloor ≤ topScale)
    (hinit : initialBound (Fin.last (r + 1)) ≤ topScale)
    (hgap : (Fintype.card (OrderedFace k (r + 1)) : ℝ) / (length : ℝ) ≤
      1 / (F topScale : ℝ) ^ 2) :
    Nonempty (Bounded k (r + 1) initialBound F scaleFloor) :=
  boundedNode topScale
    (sourceFullStageTolerance initialBound F topScale lowerBuilder)
    (sourceFullStageBudget initialBound F topScale lowerBuilder)
    length (sourceFullStageNext initialBound F topScale lowerBuilder)
    (fun n => (sourceFullStageTolerance_pos initialBound F topScale lowerBuilder n).le)
    (stage_budget initialBound F topScale lowerBuilder)
    hlength hle hinit
    (stage_tolerance initialBound F topScale lowerBuilder)
    hgap

theorem bounded_nonempty
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) :
    Nonempty
      (Bounded k r initialBound F scaleFloor) := by
  induction r generalizing scaleFloor with
  | zero =>
      exact
        ⟨boundedZero
          k initialBound F scaleFloor⟩
  | succ r ih =>
      let topScale : ℕ :=
        max scaleFloor
          (initialBound (Fin.last (r + 1)))
      let gap : ℝ :=
        1 / (F topScale : ℝ) ^ 2
      let length : ℕ :=
        growthRegularityLength k r gap
      let lowerBuilder :
          (bound : Fin (r + 1) → ℕ) →
            Bounded k r bound F (F topScale) :=
        fun bound =>
          Classical.choice
            (ih bound (F topScale))
      have hgap_pos : 0 < gap := by
        dsimp only [gap]
        exact one_div_pos.mpr
          (sq_pos_of_pos
            (by exact_mod_cast F.positive topScale))
      exact bounded_stage initialBound F topScale length lowerBuilder
        (growthRegularityLength_pos k r gap) (le_max_left _ _) (le_max_right _ _)
        (orderedFace_card_div_growthRegularityLength_lt (k := k) (j := r) hgap_pos).le

theorem nonempty
    (k r : ℕ)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ) :
    Nonempty
      (SourceFullCoarseTargetSchedule
        k r initialBound F scaleFloor) := by
  obtain ⟨S⟩ :=
    bounded_nonempty
      k r initialBound F scaleFloor
  exact ⟨S.plan⟩

theorem certificate_nonempty_full
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    (k r : ℕ)
    (initial : OrderedPartitionComplex G k r)
    (initialBound : Fin (r + 1) → ℕ)
    (F : NatGrowthFunction)
    (scaleFloor : ℕ)
    (hinitial :
      ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
        FacePartition.complexity
            (initial.partition q e) ≤
          initialBound q) :
    Nonempty
      (Certificate
        k r initial initialBound F scaleFloor) := by
  obtain ⟨S⟩ :=
    nonempty k r initialBound F scaleFloor
  exact S.certificate_nonempty initial hinitial

end SourceFullCoarseTargetSchedule

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.SourceFullBundleRemovalParameters
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def sourceBundleDensity (δ : ℝ) (m : ℕ) : ℝ :=
  δ / (m + 1 : ℕ)

noncomputable def sourceBundleDefectScale
    (δ η : ℝ) (N m : ℕ) : ℝ :=
  η * sourceBundleDensity δ m ^ N

theorem sourceBundleDensity_pos
    {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    0 < sourceBundleDensity δ m := by
  unfold sourceBundleDensity
  positivity

theorem sourceBundleDensity_nonneg
    {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    0 ≤ sourceBundleDensity δ m := by
  unfold sourceBundleDensity
  positivity

theorem sourceBundleDensity_le_one
    {δ : ℝ} (hδ : δ ≤ 1) (hδ0 : 0 ≤ δ) (m : ℕ) :
    sourceBundleDensity δ m ≤ 1 := by
  unfold sourceBundleDensity
  have hden : (1 : ℝ) ≤ (m + 1 : ℕ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  exact (div_le_self hδ0 hden).trans hδ

theorem sourceBundleDensity_antitone
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Antitone (sourceBundleDensity δ) := by
  intro a b hab
  unfold sourceBundleDensity
  apply div_le_div_of_nonneg_left hδ
  · positivity
  · exact_mod_cast Nat.add_le_add_right hab 1

theorem mul_sourceBundleDensity_le
    {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (m : ℝ) * sourceBundleDensity δ m ≤ δ := by
  unfold sourceBundleDensity
  have hden : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  calc
    (m : ℝ) * (δ / (m + 1 : ℕ)) =
        δ * ((m : ℝ) / (m + 1 : ℕ)) := by ring
    _ ≤ δ * 1 := by
      apply mul_le_mul_of_nonneg_left _ hδ
      exact (div_le_one hden).2 (by norm_num)
    _ = δ := mul_one δ

theorem sourceBundleDefectScale_pos
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (N m : ℕ) :
    0 < sourceBundleDefectScale δ η N m := by
  unfold sourceBundleDefectScale
  exact mul_pos hη (pow_pos (sourceBundleDensity_pos hδ m) N)

theorem sourceBundleDefectScale_nonneg
    {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (N m : ℕ) :
    0 ≤ sourceBundleDefectScale δ η N m := by
  unfold sourceBundleDefectScale
  exact mul_nonneg hη
    (pow_nonneg (sourceBundleDensity_nonneg hδ m) N)

def sourceBundleSelectedScale
    {r : ℕ} (scale : Fin (r + 1) → ℕ) (d : ℕ) : ℕ :=
  scale ⟨min d r, Nat.lt_succ_iff.mpr (Nat.min_le_right d r)⟩

@[simp]
theorem sourceBundleSelectedScale_zero
    {r : ℕ} (scale : Fin (r + 1) → ℕ) :
    sourceBundleSelectedScale scale 0 = scale 0 := by
  simp [sourceBundleSelectedScale]

theorem sourceBundleSelectedScale_of_le
    {r d : ℕ} (scale : Fin (r + 1) → ℕ) (hd : d ≤ r) :
    sourceBundleSelectedScale scale d =
      scale ⟨d, Nat.lt_succ_iff.mpr hd⟩ := by
  simp [sourceBundleSelectedScale, Nat.min_eq_left hd]

noncomputable def sourceBundleRankwiseDensity
    {r : ℕ} (δ : ℝ) (scale : Fin (r + 1) → ℕ) (d : ℕ) : ℝ :=
  sourceBundleDensity δ (sourceBundleSelectedScale scale d)

noncomputable def sourceBundleRankwiseDefect
    {r : ℕ} (δ κ : ℝ) (N : ℕ)
    (scale : Fin (r + 1) → ℕ) (d : ℕ) : ℝ :=
  sourceBundleDefectScale δ κ N
      (sourceBundleSelectedScale scale d) ^ 2

theorem sourceBundleRankwiseDensity_pos
    {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (scale : Fin (r + 1) → ℕ) (d : ℕ) :
    0 < sourceBundleRankwiseDensity δ scale d :=
  sourceBundleDensity_pos hδ _

theorem sourceBundleRankwiseDensity_le_one
    {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hδ_one : δ ≤ 1)
    (scale : Fin (r + 1) → ℕ) (d : ℕ) :
    sourceBundleRankwiseDensity δ scale d ≤ 1 :=
  sourceBundleDensity_le_one hδ_one hδ _

theorem sourceBundleRankwiseDefect_nonneg
    {r : ℕ} (δ κ : ℝ) (N : ℕ)
    (scale : Fin (r + 1) → ℕ) (d : ℕ) :
    0 ≤ sourceBundleRankwiseDefect δ κ N scale d :=
  sq_nonneg _

theorem sourceBundleRankwiseDensity_zero_le
    {r : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {scale : Fin (r + 1) → ℕ} (hscale : Antitone scale)
    (d : ℕ) :
    sourceBundleRankwiseDensity δ scale 0 ≤
      sourceBundleRankwiseDensity δ scale d := by
  apply sourceBundleDensity_antitone hδ
  exact hscale (Fin.zero_le _)

theorem le_bundleRankwiseDensityFloor_of_zero_le
    {α : ℕ → ℝ} (hα : ∀ d, α 0 ≤ α d) :
    ∀ d, α 0 ≤ bundleRankwiseDensityFloor α d := by
  intro d
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      rw [bundleRankwiseDensityFloor_succ]
      exact le_min ih (hα (d + 1))

def sourceBundleRemovalGrowth (Q N : ℕ) : NatGrowthFunction where
  toFun m := Q * (m + 1) ^ N + (m + 1)
  monotone' := by
    intro a b hab
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left Q
        (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) N)
    · exact Nat.add_le_add_right hab 1
  above_diagonal := by
    intro m
    exact (Nat.le_add_left (m + 1) (Q * (m + 1) ^ N))

@[simp]
theorem sourceBundleRemovalGrowth_apply
    (Q N m : ℕ) :
    sourceBundleRemovalGrowth Q N m =
      Q * (m + 1) ^ N + (m + 1) :=
  rfl

theorem sourceBundleRemovalGrowth_polynomial_le
    (Q N m : ℕ) :
    Q * (m + 1) ^ N ≤ sourceBundleRemovalGrowth Q N m := by
  rw [sourceBundleRemovalGrowth_apply]
  exact Nat.le_add_right _ _

structure SourceBundleRemovalGrowthConditions
    (δ η : ℝ) (N Q : ℕ) : Prop where
  uniform :
    1 ≤ (Q : ℝ) * η ^ 2 * δ ^ N
  gap :
    1 ≤ δ * (Q : ℝ) ^ 2 * η ^ 2 * δ ^ (2 * N)

theorem exists_sourceBundleRemovalGrowthCoefficient
    {δ η : ℝ} (hδ : 0 < δ) (hδ_one : δ ≤ 1)
    (hη : 0 < η) (_hη_one : η ≤ 1) (N : ℕ) :
    ∃ Q : ℕ,
      SourceBundleRemovalGrowthConditions δ η N Q := by
  let x : ℝ := η ^ 2 * δ ^ (2 * N + 1)
  have hx : 0 < x := by
    dsimp [x]
    positivity
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / x)
  have hQpos : 0 < (Q : ℝ) := (div_pos one_pos hx).trans hQ
  have hQone : (1 : ℝ) ≤ Q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
      (by exact_mod_cast ne_of_gt hQpos))
  have hQx : 1 < (Q : ℝ) * x := by
    calc
      1 = (1 / x) * x := by field_simp
      _ < (Q : ℝ) * x := mul_lt_mul_of_pos_right hQ hx
  refine ⟨Q, ?_, ?_⟩
  · have hpow : δ ^ (2 * N + 1) ≤ δ ^ N := by
      exact pow_le_pow_of_le_one hδ.le hδ_one (by omega)
    calc
      1 ≤ (Q : ℝ) * x := hQx.le
      _ ≤ (Q : ℝ) * η ^ 2 * δ ^ N := by
        dsimp [x]
        simpa [mul_assoc] using
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (sq_nonneg η))
            hQpos.le)
  · calc
      1 ≤ (Q : ℝ) * x := hQx.le
      _ ≤ (Q : ℝ) * ((Q : ℝ) * x) := by
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hQone
            (mul_nonneg hQpos.le hx.le))
      _ = δ * (Q : ℝ) ^ 2 * η ^ 2 * δ ^ (2 * N) := by
        dsimp [x]
        ring

theorem one_div_sourceBundleRemovalGrowth_le
    {δ η : ℝ} {N Q : ℕ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hQ : SourceBundleRemovalGrowthConditions δ η N Q)
    (m : ℕ) :
    1 / (sourceBundleRemovalGrowth Q N m : ℝ) ≤
      η ^ 2 * sourceBundleDensity δ m ^ N := by
  have hx : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hF : (0 : ℝ) < sourceBundleRemovalGrowth Q N m := by
    exact_mod_cast (sourceBundleRemovalGrowth Q N).positive m
  apply (div_le_iff₀ hF).2
  have hpoly :
      (Q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ N ≤
        (sourceBundleRemovalGrowth Q N m : ℕ) := by
    exact_mod_cast sourceBundleRemovalGrowth_polynomial_le Q N m
  calc
    1 ≤ (Q : ℝ) * η ^ 2 * δ ^ N := hQ.uniform
    _ =
        (η ^ 2 * sourceBundleDensity δ m ^ N) *
          ((Q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ N) := by
      unfold sourceBundleDensity
      rw [div_pow]
      field_simp
    _ ≤
        (η ^ 2 * sourceBundleDensity δ m ^ N) *
          (sourceBundleRemovalGrowth Q N m : ℕ) := by
      apply mul_le_mul_of_nonneg_left hpoly
      exact mul_nonneg (sq_nonneg η)
        (pow_nonneg (sourceBundleDensity_nonneg hδ.le m) N)

theorem sourceFullRankGap_div_sourceBundleDefectScale_sq_le
    {δ η : ℝ} {N Q : ℕ}
    (hδ : 0 < δ) (hη : 0 < η)
    (hQ : SourceBundleRemovalGrowthConditions δ η N Q)
    (m : ℕ) :
    (1 / (sourceBundleRemovalGrowth Q N m : ℝ) ^ 2) /
          sourceBundleDefectScale δ η N m ^ 2 ≤
      δ := by
  have hx : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hF : (0 : ℝ) < sourceBundleRemovalGrowth Q N m := by
    exact_mod_cast (sourceBundleRemovalGrowth Q N).positive m
  have ht : 0 < sourceBundleDefectScale δ η N m :=
    sourceBundleDefectScale_pos hδ hη N m
  rw [div_le_iff₀ (sq_pos_of_pos ht)]
  rw [div_le_iff₀ (sq_pos_of_pos hF)]
  have hpoly :
      (Q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ N ≤
        (sourceBundleRemovalGrowth Q N m : ℕ) := by
    exact_mod_cast sourceBundleRemovalGrowth_polynomial_le Q N m
  have hpolySq :
      ((Q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ N) ^ 2 ≤
        (sourceBundleRemovalGrowth Q N m : ℝ) ^ 2 := by
    exact
      (sq_le_sq₀
        (mul_nonneg (Nat.cast_nonneg Q) (pow_nonneg hx.le N))
        hF.le).2 hpoly
  calc
    1 ≤ δ * (Q : ℝ) ^ 2 * η ^ 2 * δ ^ (2 * N) := hQ.gap
    _ =
        δ * (((Q : ℝ) * ((m + 1 : ℕ) : ℝ) ^ N) ^ 2 *
          sourceBundleDefectScale δ η N m ^ 2) := by
      unfold sourceBundleDefectScale sourceBundleDensity
      rw [div_pow]
      field_simp
      ring
    _ ≤
        δ * ((sourceBundleRemovalGrowth Q N m : ℝ) ^ 2 *
          sourceBundleDefectScale δ η N m ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      exact mul_le_mul_of_nonneg_right hpolySq (sq_nonneg _)
    _ =
        δ * sourceBundleDefectScale δ η N m ^ 2 *
          (sourceBundleRemovalGrowth Q N m : ℝ) ^ 2 := by
      ring

theorem sqrt_sourceBundleDefectScale_sq_four_div_pow_le
    {δ κ step : ℝ} {N p m : ℕ}
    (hδ : 0 < δ) (hδ_one : δ ≤ 1)
    (hκ : 0 ≤ κ) (hκ_step : 4 * κ ≤ step)
    (hp : p ≤ N) :
    Real.sqrt
          (sourceBundleDefectScale δ κ N m ^ 2 *
            (1 + (1 : ℝ)) * (1 + (1 : ℝ))) /
        sourceBundleDensity δ m ^ p ≤
      step / 2 := by
  let a := sourceBundleDensity δ m
  let t := sourceBundleDefectScale δ κ N m
  have ha : 0 < a := sourceBundleDensity_pos hδ m
  have ha_one : a ≤ 1 :=
    sourceBundleDensity_le_one hδ_one hδ.le m
  have ht : 0 ≤ t :=
    sourceBundleDefectScale_nonneg hδ.le hκ N m
  have hpow : a ^ N ≤ a ^ p :=
    pow_le_pow_of_le_one ha.le ha_one hp
  have hsqrt :
      Real.sqrt (t ^ 2 * (1 + (1 : ℝ)) * (1 + (1 : ℝ))) =
        2 * t := by
    rw [show
      t ^ 2 * (1 + (1 : ℝ)) * (1 + (1 : ℝ)) =
        (2 * t) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (by norm_num) ht)
  rw [show sourceBundleDefectScale δ κ N m = t by rfl,
    show sourceBundleDensity δ m = a by rfl, hsqrt]
  have hnormalized : 2 * t / a ^ p ≤ 2 * κ := by
    apply (div_le_iff₀ (pow_pos ha p)).2
    calc
      2 * t = (2 * κ) * a ^ N := by
        dsimp [t, a, sourceBundleDefectScale]
        ring
      _ ≤ (2 * κ) * a ^ p :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  exact hnormalized.trans (by linarith)

theorem div_pow_le_sq_of_le_scaled_pow
    {τ κ a μ : ℝ} {p N : ℕ}
    (ha : 0 < a) (ha_one : a ≤ 1) (haμ : a ≤ μ)
    (hτ : τ ≤ κ ^ 2 * a ^ N) (hp : p ≤ N) :
    τ / μ ^ p ≤ κ ^ 2 := by
  have hμ : 0 < μ := ha.trans_le haμ
  have hpow₁ : a ^ N ≤ a ^ p :=
    pow_le_pow_of_le_one ha.le ha_one hp
  have hpow₂ : a ^ p ≤ μ ^ p :=
    pow_le_pow_left₀ ha.le haμ p
  apply (div_le_iff₀ (pow_pos hμ p)).2
  exact hτ.trans
    (mul_le_mul_of_nonneg_left (hpow₁.trans hpow₂) (sq_nonneg κ))

theorem sourceBundleRankwiseEnvelope_and_error_lt_half
    {r edgeBound Q : ℕ} {δ κ step : ℝ}
    (hδ : 0 < δ) (hδ_one : δ ≤ 1)
    (hκ : 0 < κ) (hstep : 0 ≤ step)
    (hκ_step : 4 * κ ≤ step)
    (hκ_sq : κ ^ 2 ≤ step / 2)
    (hcap :
      (r : ℝ) *
          (bundleReverseDoublingHorizon r edgeBound 0 : ℝ) * step ≤ 1)
    (hfinal :
      (r : ℝ) *
          (bundleReverseDoublingHorizon r edgeBound 0 : ℝ) * step < 1 / 2)
    (hQ : SourceBundleRemovalGrowthConditions δ κ
      (bundleReverseDoublingHorizon r edgeBound 0) Q)
    (scale : Fin (r + 1) → ℕ) (hscale : Antitone scale) :
    IsBundleCountingEnvelope
        (sourceBundleRankwiseDensity δ scale)
        (sourceBundleRankwiseDefect δ κ
          (bundleReverseDoublingHorizon r edgeBound 0) scale)
        (bundleRankwiseDensityFloor
          (sourceBundleRankwiseDensity δ scale))
        (sourceFullCommonTolerance
          (sourceBundleRemovalGrowth Q
            (bundleReverseDoublingHorizon r edgeBound 0)) scale)
        (bundleRankwiseEnvelopeError
          (sourceBundleRankwiseDensity δ scale)
          (sourceBundleRankwiseDefect δ κ
            (bundleReverseDoublingHorizon r edgeBound 0) scale)
          (bundleRankwiseDensityFloor
            (sourceBundleRankwiseDensity δ scale))
          (sourceFullCommonTolerance
            (sourceBundleRemovalGrowth Q
              (bundleReverseDoublingHorizon r edgeBound 0)) scale)) ∧
      bundleRankwiseEnvelopeError
          (sourceBundleRankwiseDensity δ scale)
          (sourceBundleRankwiseDefect δ κ
            (bundleReverseDoublingHorizon r edgeBound 0) scale)
          (bundleRankwiseDensityFloor
            (sourceBundleRankwiseDensity δ scale))
          (sourceFullCommonTolerance
            (sourceBundleRemovalGrowth Q
              (bundleReverseDoublingHorizon r edgeBound 0)) scale)
          r edgeBound < 1 / 2 := by
  let N := bundleReverseDoublingHorizon r edgeBound 0
  let α := sourceBundleRankwiseDensity δ scale
  let β := sourceBundleRankwiseDefect δ κ N scale
  let μ := bundleRankwiseDensityFloor α
  let τ := sourceFullCommonTolerance
    (sourceBundleRemovalGrowth Q N) scale
  have hα : ∀ d, 0 < α d := by
    intro d
    exact sourceBundleRankwiseDensity_pos hδ scale d
  have hα_one : ∀ d, α d ≤ 1 := by
    intro d
    exact sourceBundleRankwiseDensity_le_one hδ.le hδ_one scale d
  have hβ : ∀ d, 0 ≤ β d := by
    intro d
    exact sourceBundleRankwiseDefect_nonneg δ κ N scale d
  have hτ : 0 ≤ τ := by
    exact (sourceFullCommonTolerance_pos
      (sourceBundleRemovalGrowth Q N) scale).le
  have hαzero : ∀ d, α 0 ≤ α d := by
    intro d
    exact sourceBundleRankwiseDensity_zero_le hδ.le hscale d
  have hfinitePower :
      ∀ d, d < r → ∀ n,
        n < bundleReverseDoublingHorizon r edgeBound (d + 1) →
          n + 1 ≤ N := by
    intro d _hd n hn
    have hhorizon :=
      bundleReverseDoublingHorizon_le_zero r edgeBound (d + 1)
    dsimp only [N]
    omega
  apply
    (bundleRankwiseEnvelope_and_error_lt_half_of_reverseDoublingBudget
      hα hα_one hβ hτ hstep r edgeBound hcap hfinal)
  · intro d hd n hn
    have hp := hfinitePower d hd n hn
    simpa only [α, β, N, sourceBundleRankwiseDefect,
      sourceBundleRankwiseDensity] using
      (sqrt_sourceBundleDefectScale_sq_four_div_pow_le
        hδ hδ_one hκ.le hκ_step hp)
  · intro d hd n hn
    have hp := hfinitePower d hd n hn
    have ha0 : 0 < α 0 := hα 0
    have ha0_one : α 0 ≤ 1 := hα_one 0
    have ha0μ : α 0 ≤ μ (d + 1) :=
      le_bundleRankwiseDensityFloor_of_zero_le hαzero (d + 1)
    have hτscaled : τ ≤ κ ^ 2 * (α 0) ^ N := by
      simpa only [τ, α, N, sourceFullCommonTolerance,
        sourceBundleRankwiseDensity, sourceBundleSelectedScale_zero] using
        (one_div_sourceBundleRemovalGrowth_le hδ hκ hQ (scale 0))
    exact
      (div_pow_le_sq_of_le_scaled_pow
        ha0 ha0_one ha0μ hτscaled hp).trans hκ_sq

namespace SourceFullCoarseTargetSchedule.Certificate

theorem scale_antitone
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initial : OrderedPartitionComplex G k r}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (C : SourceFullCoarseTargetSchedule.Certificate
      k r initial initialBound F scaleFloor) :
    Antitone C.scale := by
  rw [Fin.antitone_iff_succ_le]
  intro j
  exact
    (Nat.le_succ _).trans
      ((F.above_diagonal (C.scale j.succ)).trans
        (C.scale_hierarchy j))

end SourceFullCoarseTargetSchedule.Certificate

namespace SourceFullCoarseTargetSchedule.Bounded

structure Certificate
    {G : Type*} [Fintype G] [DecidableEq G]
    {k r : ℕ}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : SourceFullCoarseTargetSchedule.Bounded
      k r initialBound F scaleFloor)
    (initial : OrderedPartitionComplex G k r) where
  toSourceFull :
    SourceFullCoarseTargetSchedule.Certificate
      k r initial initialBound F scaleFloor
  scale_zero_le_ceiling : toSourceFull.scale 0 ≤ S.ceiling

theorem certificate_nonempty
    {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {k r : ℕ}
    {initialBound : Fin (r + 1) → ℕ}
    {F : NatGrowthFunction}
    {scaleFloor : ℕ}
    (S : SourceFullCoarseTargetSchedule.Bounded
      k r initialBound F scaleFloor)
    (initial : OrderedPartitionComplex G k r)
    (hinitial :
      ∀ (q : Fin (r + 1)) (e : OrderedFace k q.1),
        FacePartition.complexity
            (initial.partition q e) ≤
          initialBound q) :
    Nonempty (Certificate S initial) := by
  obtain ⟨P, R, hindex⟩ :=
    S.plan.schedule.exists_landing_certificate
      initial S.plan.schedule_admissible
  let C : SourceFullCoarseTargetSchedule.Certificate
      k r initial initialBound F scaleFloor :=
    { tolerance := P.tolerance
      budget := P.budget
      length := P.length
      regularity := R
      scale := S.plan.scale P
      scaleFloor_le := S.plan.scaleFloor_le P
      scale_hierarchy := S.plan.scale_hierarchy P
      selected_tolerance_nonneg := by
        intro j
        simp only [selectedOrderedComplexTolerance]
        rw [congrFun hindex j]
        exact
          P.tolerance_nonneg S.plan.schedule_admissible
            j (P.index j)
      selected_tolerance_le_common := by
        intro j
        simpa [selectedOrderedComplexTolerance, hindex] using
          S.plan.selected_tolerance_le_common P j
      rank_gap_le := by
        intro j
        have hgap := R.gap_le j
        have hreciprocal := S.plan.reciprocal_gap_le P j
        change
          orderedLayerAtomEnergy
                (R.fine.partition j.castSucc)
                (R.coarse.partition j.succ) -
              orderedLayerAtomEnergy
                (R.coarse.partition j.castSucc)
                (R.coarse.partition j.succ) ≤
            sourceFullRankGap F (S.plan.scale P) j
        exact hgap.trans hreciprocal
      coarse_complexity := by
        intro q
        cases q using Fin.lastCases with
        | last =>
            intro e
            have htop := congrFun R.coarse_topLayer_eq e
            simp only [OrderedPartitionComplex.topLayer] at htop
            rw [htop]
            calc
              FacePartition.complexity
                    (initial.partition (Fin.last r) e) ≤
                  initialBound (Fin.last r) :=
                hinitial (Fin.last r) e
              _ = adaptiveSelectedCoarseLayerBound
                    initialBound P (Fin.last r) := by
                simp [adaptiveSelectedCoarseLayerBound]
              _ ≤ S.plan.scale P (Fin.last r) :=
                S.plan.selected_coarse_bound P (Fin.last r)
        | cast j =>
            intro e
            calc
              FacePartition.complexity
                    (R.coarse.partition j.castSucc e) ≤
                  fixedUpperLayerComplexityFactor
                        j.1 (P.budget j) (P.index j) *
                    FacePartition.complexity
                        (initial.partition j.castSucc e) := by
                rw [← congrFun hindex j]
                exact R.coarse_complexity j e
              _ ≤ fixedUpperLayerComplexityFactor
                        j.1 (P.budget j) (P.index j) *
                    initialBound j.castSucc :=
                Nat.mul_le_mul_left _ (hinitial j.castSucc e)
              _ = adaptiveSelectedCoarseLayerBound
                    initialBound P j.castSucc := by
                simp [adaptiveSelectedCoarseLayerBound]
              _ ≤ S.plan.scale P j.castSucc :=
                S.plan.selected_coarse_bound P j.castSucc }
  exact ⟨⟨C, S.scale_zero_le P⟩⟩

end SourceFullCoarseTargetSchedule.Bounded

end Erdos3.FixedDensity

end

end OAI
end

