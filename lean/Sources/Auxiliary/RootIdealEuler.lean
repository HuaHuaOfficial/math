import RootIdealLog
import AstraIdealRemoval

/-! Actual finite Euler products over prime ideals, obtained by exact divisor removal. -/
noncomputable section
namespace G5.RootIdealEuler
open Ideal NumberField
open scoped Classical
open G5.AstraFrob
variable {K : Type*} [Field K] [NumberField K]

theorem product_total_le {s t : Finset (Ideals K)} (hs : ClosedUnderDiv s)
    (ht : ∀ P ∈ t, Prime P) :
    (∏ P ∈ t, (1 - weight P)) * total s ≤ total (avoid s t) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert P t hp ih =>
    have hP := ht P (Finset.mem_insert_self _ _)
    have ht' : ∀ Q ∈ t, Prime Q := fun Q hq ↦ ht Q (Finset.mem_insert_of_mem hq)
    have hf : 0 ≤ 1 - weight P := by linarith [weight_prime_le hP]
    have h1 := divisor_loss (avoid_closed hs t) hP
    rw [Finset.prod_insert hp, avoid_insert, mul_assoc]
    calc
      (1 - weight P) * ((∏ Q ∈ t, (1 - weight Q)) * total s)
          ≤ (1 - weight P) * total (avoid s t) :=
        mul_le_mul_of_nonneg_left (ih ht') hf
      _ ≤ total ((avoid s t).filter fun I ↦ ¬ P ∣ I) := by linarith

def primes (K : Type*) [Field K] [NumberField K] (X : ℝ) : Finset (Ideals K) :=
  (ball K X).filter Prime

def euler (K : Type*) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  ∏ P ∈ primes K X, (1 - weight P)

theorem factor_exists {I : Ideals K} (h0 : I ≠ 0) (h1 : I ≠ 1) :
    ∃ P : Ideals K, Prime P ∧ P ∣ I := by
  have ht : I ≠ ⊤ := by rw [← Ideal.one_eq_top]; exact h1
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I ht
  have hp0 : P ≠ ⊥ := by
    intro he
    rw [he] at hIP
    exact h0 (le_bot_iff.mp hIP)
  exact ⟨P,(Ideal.prime_iff_isPrime hp0).mpr hP.isPrime,Ideal.dvd_iff_le.mpr hIP⟩

theorem avoid_subset_one (X : ℝ) :
    avoid (ball K X) (primes K X) ⊆ ({1} : Finset (Ideals K)) := by
  intro I hi
  obtain ⟨hb,ha⟩ := mem_avoid.mp hi
  apply Finset.mem_singleton.mpr
  by_contra h1
  obtain ⟨P,hP,hd⟩ := factor_exists ((mem_ball K).mp hb).1 h1
  have hp : P ∈ primes K X :=
    Finset.mem_filter.mpr ⟨ball_closed X I hb P hd,hP⟩
  exact ha P hp hd

theorem euler_nonneg (X : ℝ) : 0 ≤ euler K X :=
  Finset.prod_nonneg fun P hp ↦ by
    have hP := (Finset.mem_filter.mp hp).2
    linarith [weight_prime_le hP]

theorem euler_mass_le_one (X : ℝ) : euler K X * mass K X ≤ 1 := by
  have h := product_total_le (ball_closed X)
    (t := primes K X) (fun P hp ↦ (Finset.mem_filter.mp hp).2)
  have h' := total_mono (avoid_subset_one (K := K) X)
  have ho : total ({1} : Finset (Ideals K)) = 1 := by simp [total,weight]
  rw [ho] at h'
  exact h.trans h'

theorem logarithmic_upper (K : Type*) [Field K] [NumberField K] :
    ∃ C L : ℝ, 0 < C ∧ 1 < L ∧
      ∀ X ≥ L, euler K X ≤ C / Real.log X := by
  obtain ⟨c,L,hc,hL,h⟩ := RootIdealLog.logarithmic_lower K
  refine ⟨1/c,L,by positivity,hL,?_⟩
  intro X hX
  have hl : 0 < Real.log X := Real.log_pos (hL.trans_le hX)
  have hm := mul_le_mul_of_nonneg_left (h X hX) (euler_nonneg (K := K) X)
  have hh := hm.trans (euler_mass_le_one (K := K) X)
  calc
    euler K X ≤ 1 / (c * Real.log X) := (le_div_iff₀ (by positivity)).mpr hh
    _ = (1 / c) / Real.log X := by rw [div_div]

end G5.RootIdealEuler
#print axioms G5.RootIdealEuler.product_total_le
#print axioms G5.RootIdealEuler.euler_mass_le_one
#print axioms G5.RootIdealEuler.logarithmic_upper
