import ReciprocalSums.Diophantine.ProfileBridge
import ReciprocalSums.GowersNorms.Physical

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile

open ReciprocalSums.Diophantine.IntervalCube

variable {X D r k H : ℕ}

def cubeAverage (k H : ℕ) (f : ℤ → ℝ) :=
  (∑ z ∈ valid k H, cubeProd f z)/((valid k H).card:ℝ)

theorem valid_nonempty (k : ℕ) (h : 1 ≤ H) : (valid k H).Nonempty := by
  refine ⟨(1,0),mem_valid.mpr ?_⟩
  intro S
  simp [atVertex,h]

theorem valid_eq_int_card (k H : ℕ) :
    (valid k H).card = Nat.card (IntCube (Fin k) H) := by
  let e : ((valid k H : Finset _) : Type) ≃ IntCube (Fin k) H :=
    { toFun := fun z => ⟨z.1,mem_valid.mp z.2⟩
      invFun := fun z => ⟨z.1,mem_valid.mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e

theorem transfer_native (D X r : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (ReciprocalSums.CramerModel.positive f) =
      profileMoment D X r (support (2*D*X) f) := by
  have he : clip (2*D*X) (support (2*D*X) f) = support (2*D*X) f := by
    funext x
    by_cases hx : x.natAbs ≤ 2*D*X
    · simp [clip,hx]
    · have hn : ¬(1 ≤ x ∧ x ≤ ((2*D*X:ℕ):ℤ)) := by omega
      push_cast at hn
      simp [clip,support,realWeight,ReciprocalSums.MeanValues.Cube.restrict,hn,hx]
  rw [profileMoment,profileMoment,he,ReciprocalSums.CramerModel.positive_clip]
  rfl

theorem paper_profile (h : 1 ≤ H) (hd : H ≤ 2*D*X) (r : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (support H f) =
      (((valid (r+1) H).card:ℝ) / (X:ℝ)^(r+2)) * cubeAverage (r+1) H f := by
  have hc : (0:ℝ) < (valid (r+1) H).card := by exact_mod_cast card_pos.mpr (valid_nonempty _ h)
  rw [supported_profile hd,cubeAverage,div_mul_div_comm,mul_comm ((valid (r+1) H).card:ℝ),
      mul_div_mul_right _ _ hc.ne']

theorem paper_nonneg (r H : ℕ) (f : ℤ → ℝ) : 0 ≤ cubeAverage (r+1) H f := by
  unfold cubeAverage
  rw [← moment_valid (le_refl H) r f]
  exact div_nonneg (integerMoment_nonneg ..) (Nat.cast_nonneg _)

def above (D r : ℕ) := (8*(D:ℝ)+1)^(r+2)
def below (r : ℕ) : ℝ := 15*(10*((r:ℝ)+1))^(r+1)

theorem paper_to_profile (hx : 1 ≤ X) (h : 1 ≤ H) (hd : H ≤ 2*D*X)
    (r : ℕ) (f : ℤ → ℝ) :
    profileMoment D X r (support H f) ≤ above D r * cubeAverage (r+1) H f := by
  rw [paper_profile h hd]
  apply mul_le_mul_of_nonneg_right _ (paper_nonneg ..)
  rw [div_le_iff₀ (by positivity),above,←mul_pow]
  have h1 : 4*H+1 ≤ (8*D+1)*X := by nlinarith
  have h2 : (2*H+1)*(4*H+1)^(r+1) ≤ ((8*D+1)*X)^(r+2) := by
    rw [pow_succ' _ (r+1)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h1 _)
  exact_mod_cast (valid_card (r+1) H).trans h2

theorem profile_to_paper (hx : 1 ≤ X) (h : 2 ≤ H) (hd : H ≤ 2*D*X)
    (hb : X ≤ H) (r : ℕ) (f : ℤ → ℝ) :
    cubeAverage (r+1) H f ≤ below r * profileMoment D X r (support H f) := by
  rw [paper_profile (by omega) hd, ←mul_assoc]
  apply le_mul_of_one_le_left (paper_nonneg ..)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  have hh := cyclic_normalization_cost (Fin (r+1)) h (by simp)
  simp only [Fintype.card_fin,←valid_eq_int_card] at hh
  have ht := (Nat.pow_le_pow_left (by omega : X ≤ 4*H+1) (r+2)).trans hh
  unfold below
  exact_mod_cast ht

def RapidPaper (r : ℕ) (H : ℕ → ℕ) (F : ℕ → ℤ → ℝ) :=
  ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, cubeAverage (r+1) (H X) (F X) ≤ 1/(Real.log X)^A

theorem absorb_fixed {f g : ℕ → ℝ} (C : ℝ) (hC : 0 ≤ C)
    (hfg : ∀ᶠ X : ℕ in atTop, f X ≤ C * g X)
    (h : ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, g X ≤ 1 / (Real.log X)^A) :
    ∀ A : ℕ, ∀ᶠ X : ℕ in atTop, f X ≤ 1 / (Real.log X)^A := by
  intro A
  filter_upwards [hfg,h (A+1),log_eventually C,log_eventually 1] with X hf hg hc hl
  have hx : 0 < Real.log X := by linarith
  refine hf.trans ((mul_le_mul_of_nonneg_left hg hC).trans ?_)
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem rapid_iff_interval (D r : ℕ) (hD : 1 ≤ D) (F : ℕ → ℤ → ℝ) :
    (∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
      profileMoment D X r (ReciprocalSums.CramerModel.positive (F X)) ≤ 1/(Real.log X)^A)
      ↔ RapidPaper r (fun X => 2*D*X) F := by
  have hx (X : ℕ) : X ≤ 2*D*X := Nat.le_mul_of_pos_left X (by positivity)
  constructor
  · intro hs
    apply absorb_fixed (below r) (by unfold below;positivity) _ hs
    filter_upwards [eventually_ge_atTop 2] with X hX
    rw [transfer_native]
    exact profile_to_paper (by omega) (hX.trans (hx X)) le_rfl (hx X) r _
  · intro hs
    apply absorb_fixed (above D r) (by unfold above;positivity) _ hs
    filter_upwards [eventually_ge_atTop 1] with X hX
    rw [transfer_native]
    exact paper_to_profile hX (hX.trans (hx X)) le_rfl r _

theorem prime_power_original (D r : ℕ) (hD : 1 ≤ D) (Q : ℕ → ℕ) :
    (∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
      profileMoment D X r (ReciprocalSums.CramerModel.positive (mangoldt - ReciprocalSums.CramerModel.model (Q X))) ≤
      1 / (Real.log X)^A) ↔
    (∀ A : ℕ, ∀ᶠ X : ℕ in atTop,
      profileMoment D X r (ReciprocalSums.CramerModel.positive (theta - ReciprocalSums.CramerModel.model (Q X))) ≤
      1 / (Real.log X)^A) := by
  have hh : ∀ᶠ X : ℕ in atTop, 1 ≤ 2*D*X ∧ 2*D*X ≤ 2*D*X := by
    filter_upwards [eventually_ge_atTop 1] with X hx
    exact ⟨hx.trans (Nat.le_mul_of_pos_left X (by positivity)),le_rfl⟩
  simp_rw [transfer_native]
  exact prime_power_iff D r hh (fun X => ReciprocalSums.CramerModel.model (Q X))

end ReciprocalSums.Diophantine.PrimeProfile
