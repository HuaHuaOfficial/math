import AstraIdealCount

/-! Removing finitely many small or summably many large prime divisors.
    All sums are over actual nonzero integral ideals in a finite norm ball. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
abbrev Ideals (K : Type*) [Field K] [NumberField K] := Ideal (𝓞 K)

def total (s : Finset (Ideals K)) : ℝ := ∑ I ∈ s, weight I

def ClosedUnderDiv (s : Finset (Ideals K)) : Prop :=
  ∀ I ∈ s, ∀ J, J ∣ I → J ∈ s

def avoid (s t : Finset (Ideals K)) : Finset (Ideals K) :=
  s.filter fun I ↦ ∀ P ∈ t, ¬ P ∣ I

@[simp] theorem mem_avoid {s t : Finset (Ideals K)} {I : Ideals K} :
    I ∈ avoid s t ↔ I ∈ s ∧ ∀ P ∈ t, ¬ P ∣ I := Finset.mem_filter

@[simp] theorem avoid_empty (s : Finset (Ideals K)) : avoid s ∅ = s := by
  ext
  simp

theorem avoid_insert (s t : Finset (Ideals K)) (P : Ideals K) :
    avoid s (insert P t) = (avoid s t).filter fun I ↦ ¬ P ∣ I := by
  ext
  simp [and_assoc, and_left_comm, and_comm]

theorem total_nonneg (s : Finset (Ideals K)) : 0 ≤ total s :=
  Finset.sum_nonneg fun I _ ↦ weight_nonneg I

theorem total_mono {s t : Finset (Ideals K)} (h : s ⊆ t) : total s ≤ total t :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun I _ _ ↦ weight_nonneg I

theorem ball_closed (X : ℝ) : ClosedUnderDiv (ball K X) := by
  intro I hi J hj
  obtain ⟨h0,hb⟩ := (mem_ball K).mp hi
  exact (mem_ball K).mpr ⟨ne_zero_of_dvd_ne_zero h0 hj, (norm_le_of_dvd hj h0).trans hb⟩

theorem avoid_closed {s : Finset (Ideals K)} (hs : ClosedUnderDiv s)
    (t : Finset (Ideals K)) : ClosedUnderDiv (avoid s t) := by
  intro I hi J hj
  obtain ⟨h0,hb⟩ := mem_avoid.mp hi
  exact mem_avoid.mpr ⟨hs I h0 J hj, fun P hp hd ↦ hb P hp (hd.trans hj)⟩

theorem divisor_loss {s : Finset (Ideals K)} (hs : ClosedUnderDiv s)
    {P : Ideals K} (hp : Prime P) :
    total s - total (s.filter fun I ↦ ¬ P ∣ I) ≤ weight P * total s := by
  have hsub : (s.filter fun I ↦ P ∣ I) ⊆ s.image (P * ·) := by
    intro I hi
    obtain ⟨h0,J,rfl⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_image.mpr ⟨J,hs _ h0 J (dvd_mul_left _ _),rfl⟩
  have him : total (s.image (P * ·)) = weight P * total s := by
    unfold total
    rw [Finset.sum_image, Finset.mul_sum]
    · exact Finset.sum_congr rfl fun _ _ ↦ weight_mul _ _
    · exact fun _ _ _ _ h ↦ mul_left_cancel₀ hp.ne_zero h
  rw [← him]
  apply le_trans _ (total_mono hsub)
  have h := Finset.sum_filter_add_sum_filter_not s (fun I ↦ P ∣ I) weight
  unfold total
  linarith

theorem loss_small {s t : Finset (Ideals K)} (hs : ClosedUnderDiv s)
    (ht : ∀ P ∈ t, Prime P) : total s ≤ (2:ℝ) ^ t.card * total (avoid s t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert P t hp ih =>
    have hP := ht P (Finset.mem_insert_self _ _)
    have h1 := divisor_loss (avoid_closed hs t) hP
    have h2 := mul_le_mul_of_nonneg_right (weight_prime_le hP) (total_nonneg (avoid s t))
    rw [Finset.card_insert_of_notMem hp, avoid_insert, pow_succ, mul_assoc]
    exact le_trans (ih fun Q hq ↦ ht Q (Finset.mem_insert_of_mem hq))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem loss_large {s t : Finset (Ideals K)} (hs : ClosedUnderDiv s)
    (ht : ∀ P ∈ t, Prime P) :
    total s - total (avoid s t) ≤ total t * total s := by
  induction t using Finset.induction_on with
  | empty => simp [total]
  | @insert P t hp ih =>
    have hP := ht P (Finset.mem_insert_self _ _)
    have h1 := divisor_loss (avoid_closed hs t) hP
    have h2 := mul_le_mul_of_nonneg_left
      (show total (avoid s t) ≤ total s from total_mono (Finset.filter_subset _ _))
      (weight_nonneg P)
    have h3 := ih fun Q hq ↦ ht Q (Finset.mem_insert_of_mem hq)
    have hi : total (insert P t) = weight P + total t := Finset.sum_insert hp
    rw [hi, avoid_insert]
    linarith

end G5.AstraFrob
#print axioms G5.AstraFrob.loss_small
#print axioms G5.AstraFrob.loss_large

