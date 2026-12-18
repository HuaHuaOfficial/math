import AstraLocalDensity

/-!
Quantitative cancellation of the four Cramér normalization factors.
All densities below are defined by cardinalities of actual residue sets.
-/
open Finset
open scoped Classical
noncomputable section
namespace AstraLocal

def good (K : ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ 19 ≤ p ∧ ¬(p : ℤ) ∣ 2*K*(K-1)*discZ K

def density (K : ℤ) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    ((lineBad (K : ZMod p) univ).card : ℝ) / (normUnit (K : ZMod p)).card
  else 0

def semiDensity (K : ℤ) (s : Finset (Fin 4)) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    ((semiBad (K : ZMod p) s).card : ℝ) / (p:ℝ)^2
  else 0

def correctionLoss (p : ℕ) : ℝ := 14 / ((p:ℝ)*((p:ℝ)-1))
def normalizer (p : ℕ) : ℝ := (p:ℝ)/((p:ℝ)-1)

theorem char_cases {K : ℤ} {p : ℕ} [Fact p.Prime]
    (hg : good K p) :
    (legendreSym p (discZ K) : ℝ) = 1 ∨ (legendreSym p (discZ K) : ℝ) = -1 := by
  have hd := (good_prime_data p K hg.2.2).2.2.2
  have h0 : (discZ K : ZMod p) ≠ 0 := by simpa [discZ,delta] using hd
  by_cases hs : IsSquare (discZ K : ZMod p)
  · left
    exact_mod_cast (legendreSym.eq_one_iff p h0).mpr hs
  · right
    exact_mod_cast (legendreSym.eq_neg_one_iff p).mpr hs

theorem density_exact {K : ℤ} {p : ℕ} [Fact p.Prime] (hg : good K p) :
    density K p = 4/((p:ℝ) - legendreSym p (discZ K)) := by
  rw [density,dite_eq_left hg.1]
  exact four_prime_density p K hg.2.2

theorem semiDensity_exact {K : ℤ} {p : ℕ} [Fact p.Prime] (hg : good K p)
    (s : Finset (Fin 4)) :
    semiDensity K s p =
      (1 + ((s.card:ℝ)+1+legendreSym p (discZ K))*((p:ℝ)-1)) / (p:ℝ)^2 := by
  rw [semiDensity,dite_eq_left hg.1]
  exact congrArg (fun t : ℝ => t / (p:ℝ)^2) (prime_local_densities p K hg.2.2 s).2

theorem density_upper {K : ℤ} {p : ℕ} (hg : good K p) :
    0 ≤ density K p ∧ density K p ≤ 4/((p:ℝ)-1) := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp : 19 ≤ (p:ℝ) := by exact_mod_cast hg.2.1
  rw [density_exact hg]
  rcases char_cases hg with h|h <;> rw [h]
  · have hp' : 0 < (p:ℝ)-1 := by linarith
    exact ⟨by positivity,le_rfl⟩
  · have hp' : 0 < (p:ℝ)-(-1) := by linarith
    exact ⟨by positivity,div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩

theorem density_bound {K : ℤ} {p : ℕ} (hg : good K p) :
    0 ≤ density K p ∧ density K p ≤ 6/(p:ℝ) ∧ density K p ≤ 1/2 := by
  have hp : 19 ≤ (p:ℝ) := by exact_mod_cast hg.2.1
  obtain ⟨hl,hr⟩ := density_upper hg
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  exact ⟨hl,hr.trans (by field_simp; linarith),hr.trans (by field_simp; linarith)⟩

theorem semiDensity_bound {K : ℤ} {p : ℕ} (hg : good K p) (s : Finset (Fin 4)) :
    0 ≤ semiDensity K s p ∧ semiDensity K s p ≤ 6/(p:ℝ) ∧ semiDensity K s p ≤ 1/2 := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp : 19 ≤ (p:ℝ) := by exact_mod_cast hg.2.1
  have h0 : (0:ℝ) < p := by linarith
  have hs : (s.card:ℝ) ≤ 4 := by exact_mod_cast (show s.card ≤ 4 by simpa using card_le_univ s)
  have hl : 0 ≤ semiDensity K s p := by
    rw [semiDensity,dite_eq_left hg.1]
    positivity
  have hu : semiDensity K s p ≤ 6/(p:ℝ) := by
    rw [semiDensity_exact hg]
    have h1 : 0 ≤ (p:ℝ)-1 := by linarith
    have hc := char_cases hg
    have hh : (s.card:ℝ) + 1 + (legendreSym p (discZ K):ℝ) ≤ 6 := by
      rcases hc with h|h <;> linarith
    field_simp
    linarith [mul_le_mul_of_nonneg_right hh h1]
  exact ⟨hl,hu,hu.trans (by field_simp; linarith)⟩

theorem loss_bounds {p : ℕ} (hp : 19 ≤ p) :
    0 ≤ correctionLoss p ∧ correctionLoss p ≤ 1 := by
  have h : (19:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  unfold correctionLoss
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩

theorem cramer_local_lower {K : ℤ} {p : ℕ} (hg : good K p) :
    1 - correctionLoss p ≤ (1 - density K p) * normalizer p ^ 4 := by
  have h : (19:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (density_upper hg).2 1) (by positivity : 0 ≤ normalizer p ^ 4))
  unfold correctionLoss normalizer
  have hpos : 0 ≤ (p:ℝ)^3 * (4*p - 46) + p*(79*p - 55) + 14 := by
    have ha : 0 < 4*(p:ℝ) - 46 := by linarith
    have hb : 0 < 79*(p:ℝ) - 55 := by linarith
    positivity
  field_simp
  linarith

theorem correctionLoss_Ico (n : ℕ) (hn : 19 ≤ n) :
    ∑ p ∈ Ico 19 n, correctionLoss p = 14/18 - 14/((n:ℝ)-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 19 ≤ (n:ℝ) := by exact_mod_cast hn
    have h0 : (0:ℝ) < n := by linarith
    have h1 : 0 < (n:ℝ)-1 := by linarith
    rw [sum_Ico_succ_top hn,ih,correctionLoss,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    ring

theorem correctionLoss_sum (S : Finset ℕ) (hS : ∀ p ∈ S, 19 ≤ p) :
    ∑ p ∈ S, correctionLoss p ≤ 14/18 := by
  let n := S.sup id + 19
  have hn : 19 ≤ n := by unfold n; omega
  have ht : S ⊆ Ico 19 n := by
    intro p hp
    have h : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hS p hp,by unfold n; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ => (loss_bounds (mem_Ico.mp hp).1).1)).trans ?_
  rw [correctionLoss_Ico n hn]
  have hh : (19:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  exact sub_le_self _ (by positivity)

theorem correctionLoss_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 19 ≤ p) :
    1 - ∑ p ∈ S, correctionLoss p ≤ ∏ p ∈ S, (1 - correctionLoss p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have ht : ∀ q ∈ S, 19 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨hl,hr⟩ := loss_bounds (hS p (mem_insert_self _ _))
    have hs : 0 ≤ ∑ q ∈ S, correctionLoss q :=
      sum_nonneg fun q hq => (loss_bounds (ht q hq)).1
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hr))
    nlinarith [mul_nonneg hl hs]

/-- Positive absolute lower bound, independent of the finite Cramér cutoff. -/
theorem cramer_euler_lower {K : ℤ} (S : Finset ℕ) (hS : ∀ p ∈ S, good K p) :
    (2:ℝ)/9 ≤ (∏ p ∈ S, (1 - density K p)) * (∏ p ∈ S, normalizer p)^4 := by
  have ht : ∀ p ∈ S, 19 ≤ p := fun p hp => (hS p hp).2.1
  rw [← prod_pow, ← prod_mul_distrib]
  calc
    (2:ℝ)/9 ≤ 1 - ∑ p ∈ S, correctionLoss p := by linarith [correctionLoss_sum S ht]
    _ ≤ ∏ p ∈ S, (1 - correctionLoss p) := correctionLoss_prod S ht
    _ ≤ _ := prod_le_prod₀ (fun p hp => sub_nonneg.mpr (loss_bounds (ht p hp)).2)
      (fun p hp => cramer_local_lower (hS p hp))

end AstraLocal

#check AstraLocal.density_exact
#check AstraLocal.semiDensity_exact
#check AstraLocal.density_bound
#check AstraLocal.semiDensity_bound
#check AstraLocal.cramer_euler_lower
#print axioms AstraLocal.density_exact
#print axioms AstraLocal.semiDensity_exact
#print axioms AstraLocal.density_bound
#print axioms AstraLocal.semiDensity_bound
#print axioms AstraLocal.cramer_local_lower
#print axioms AstraLocal.cramer_euler_lower
