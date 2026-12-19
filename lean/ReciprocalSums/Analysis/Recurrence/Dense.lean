import ReciprocalSums.Analysis.Recurrence.Fibres
open ReciprocalSums.Analysis.DyadicTails ReciprocalSums.Analysis.Nilmanifolds Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Analysis.BilinearSums ReciprocalSums.Analysis.ShortIntervals ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical TensorProduct
noncomputable section
namespace ReciprocalSums.StrictRecurrence
set_option autoImplicit false
set_option maxHeartbeats 2000000
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
attribute [local instance] NativeCyclicModel.lie NativeCyclicModel.algebra
  NativeCyclicModel.topology NativeCyclicModel.topologicalAdd
  NativeCyclicModel.continuousSMul NativeCyclicModel.hausdorff


def denom (θ : ℝ) : ℕ := ⌈4/θ⌉₊

theorem nat_dense {θ : ℝ} (ht : 0 < θ) {H j n : ℕ}
    (hn : θ/4*((H:ℝ)/2^j) < n) :
    H / 2^j ≤ denom θ * n := by
  have hv : (↑(H/2^j:ℕ):ℝ) ≤ (H:ℝ)/2^j := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self H (2^j)
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul]
  refine hv.trans ?_
  calc
    (H:ℝ)/2^j = 4/θ * (θ/4*((H:ℝ)/2^j)) := by field_simp
    _ ≤ 4/θ * n := mul_le_mul_of_nonneg_left hn.le (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

def Many (H j : ℕ) (θ : ℝ) (B : Pairs) : Prop :=
  let N := H/2^j
  let d := denom θ
  ∃ R : Finset ℤ, R ⊆ Icc 1 (N:ℤ) ∧ N ≤ d*R.card ∧ R.Nonempty ∧
    ∀ a ∈ R, cut H < a.toNat ∧ ∃ A : Finset ℤ,
      A ⊆ Icc 1 (N:ℤ) ∧ N ≤ d*A.card ∧ A.Nonempty ∧
      ∀ b ∈ A, cut H < b.toNat ∧ (a.toNat,b.toNat) ∈ B

def swapped (B : Pairs) : Pairs := B.image Prod.swap

theorem cast_Icc {H j : ℕ} {S : Finset ℕ} (hs : S ⊆ window H j) :
    S.image (fun n : ℕ => (n:ℤ)) ⊆ Icc 1 ((H/2^j:ℕ):ℤ) := by
  intro x hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨h1,h2⟩ := mem_Ioc.mp (hs hb)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem many_one {H j : ℕ} {θ : ℝ} (ht : 0 < θ) {B : Pairs}
    (hs : B ⊆ window H j ×ˢ window H j)
    (hc : θ/2*((H:ℝ)/2^j)^2 < (B.card:ℝ)) :
    Many H j θ B := by
  let I := window H j
  let t := θ/4*((H:ℝ)/2^j)
  let R := heavy I B t
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hR : t < (R.card:ℝ) := by
    by_contra! hn
    exact (not_le_of_gt hc) ((heavy_le I B hs ht0 (window_size H j) hn).trans_eq
      (by unfold t; ring))
  have hco (S : Finset ℕ) : (S.image (fun n : ℕ => (n:ℤ))).card = S.card :=
    card_image_of_injective _ Nat.cast_injective
  have hne (S : Finset ℕ) (h : t < (S.card:ℝ)) :
      (S.image (fun n : ℕ => (n:ℤ))).Nonempty :=
    (card_pos.mp (Nat.cast_pos.mp (ht0.trans_lt h))).image _
  refine ⟨R.image (fun n : ℕ => (n:ℤ)),cast_Icc (filter_subset _ _),
    by rw [hco]; exact nat_dense ht hR,hne R hR,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have ha1 := (mem_filter.mp ha).1
  have ha2 : t < ((row I B a).card:ℝ) := (mem_filter.mp ha).2
  rw [Int.toNat_natCast]
  refine ⟨(mem_Ioc.mp ha1).1,(row I B a).image (fun n : ℕ => (n:ℤ)),cast_Icc (filter_subset _ _),
    by rw [hco]; exact nat_dense ht ha2,hne _ ha2,?_⟩
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  rw [Int.toNat_natCast]
  exact ⟨(mem_Ioc.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩

theorem many_both {H j : ℕ} {θ : ℝ} (ht : 0 < θ) {B : Pairs}
    (hs : B ⊆ window H j ×ˢ window H j)
    (hc : θ/2*((H:ℝ)/2^j)^2 < (B.card:ℝ)) :
    Many H j θ B ∧ Many H j θ (swapped B) := by
  refine ⟨many_one ht hs hc,many_one ht ?_ ?_⟩
  · intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have hh := mem_product.mp (hs hb)
    exact mem_product.mpr ⟨hh.2,hh.1⟩
  · rwa [swapped,card_image_of_injective _ Prod.swap_injective]

theorem retain {H j : ℕ} {θ ρ : ℝ} (ht : 0 < θ) (hr : 0 < ρ) {B F : Pairs}
    (hs : B ⊆ window H j ×ˢ window H j)
    (hc : θ/2*((H:ℝ)/2^j)^2 < (B.card:ℝ))
    (hf : F ⊆ B) (hm : ρ * B.card ≤ (F.card:ℝ)) :
    Many H j (ρ*θ) F ∧ Many H j (ρ*θ) (swapped F) := by
  apply many_both (by positivity) (hf.trans hs)
  exact lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_left hc hr).trans_le hm)

end ReciprocalSums.StrictRecurrence
