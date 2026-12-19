import ReciprocalSums.Sieve.RootCompleteSieve
import ReciprocalSums.Sieve.RootBoxMoment
import ReciprocalSums.Sieve.RootOldEuler

/-! Sieve bounds for the actual original box, with no unproved moment estimate. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootBoxSieve
open ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Count ReciprocalSums.Transference
open G5.RootBoxMoment G5.RootSubsetMoment G5.RootCompleteSieve G5.RootAggregateError
open G5.RootMixedEuler
variable {K N L A B C a b : ℕ} {t η : ℚ} {H : ℝ}

def count (L a b : ℕ) (t η : ℚ) (H : ℝ) (K A B C : ℕ)
    (S : Finset ℕ) (s : ℕ → Finset (Fin 4)) : ℕ :=
  ((box L a b t η H).filter (fun z ↦ ∀ p ∈ S, ¬bad K A B C s p z)).card

def remainder (L : ℕ) (η : ℚ) (H z : ℝ) : ℝ :=
  errConst L η*(H*(⌊z^sieveExponent⌋₊:ℝ)^2+(⌊z^sieveExponent⌋₊:ℝ)^3)

def normalizing (S : Finset ℕ) (s : ℕ → Finset (Fin 4)) (j : ℕ) : ℝ :=
  ∏ p ∈ S, ReciprocalSums.Arithmetic.Local.normalizer p^((s p).card-j)

theorem actual_bounds (h : RawLocal K N L A B C a b) (ht : Strict K t η)
    (hH : 0<H) (z : ℝ) (hz : 2≤z) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19≤p ∧ (p:ℝ)≤z ∧ ¬p∣N)
    (s : ℕ → Finset (Fin 4)) :
    (2*(η:ℝ)*H/L)^2/2*(∏ p ∈ S,(1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)) -
        remainder L η H z ≤ (count L a b t η H K A B C S s:ℝ) ∧
    (count L a b t η H K A B C S s:ℝ) ≤
      2*(2*(η:ℝ)*H/L)^2*(∏ p ∈ S,(1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)) +
        remainder L η H z := by
  let F : ℕ → ℝ := fun d ↦ errConst L η*(H*d+(d:ℝ)^2)
  have hg : ∀ p ∈ S, 0≤ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p ∧
      ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p≤1/2 ∧ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p≤6/(p:ℝ) := by
    intro p hp
    have hd := ReciprocalSums.Arithmetic.Local.semiDensity_bound
      (fresh_good h (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.2) (s p)
    exact ⟨hd.1,hd.2.2,hd.2.1⟩
  have hb := sieve_bounds (box L a b t η H) (fun _ ↦ 1) (bad K A B C s) S
    (fun p ↦ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p) z ((2*(η:ℝ)*H/L)^2) F hz
    (fun p hp ↦ ⟨(hS p hp).1,(hS p hp).2.1,(hS p hp).2.2.1⟩) hg
    (sq_nonneg _) (by intros; norm_num)
    (fun d _ ↦ mul_nonneg (errConst_pos L η).le (by positivity))
    (by
      intro T hT _
      simpa only [F,Nat.cast_prod] using subset_moment h ht hH T
        (fun p hp ↦ (hS p (hT hp)).1) (fun p hp ↦ (hS p (hT hp)).2.2.2) s)
  have he := polynomial_sum_bound ⌊z^sieveExponent⌋₊ (errConst L η) H
    (errConst_pos L η).le hH.le
  have hc : sifted (box L a b t η H) (fun _ ↦ 1) (bad K A B C s) S =
      (count L a b t η H K A B C S s:ℝ) := by
    simp only [sifted,count,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact ⟨(sub_le_sub_left he _).trans (hb.1.trans_eq hc),
    (hc.symm.trans_le hb.2).trans (add_le_add le_rfl he)⟩

theorem normalized_upper (h : RawLocal K N L A B C a b) (ht : Strict K t η)
    (hH : 0<H) (z : ℝ) (hz : 2≤z) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 19≤p ∧ (p:ℝ)≤z ∧ ¬p∣N)
    (s : ℕ → Finset (Fin 4)) (j : ℕ) :
    (count L a b t η H K A B C S s:ℝ)*normalizing S s j ≤
      2*(2*(η:ℝ)*H/L)^2*mixed K S s j + remainder L η H z*normalizing S s j := by
  have hn : 0≤normalizing S s j := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (19:ℝ)≤p := by exact_mod_cast (hS p hp).2.1
    unfold ReciprocalSums.Arithmetic.Local.normalizer
    apply pow_nonneg
    exact div_nonneg (by positivity) (by linarith)
  have hh := mul_le_mul_of_nonneg_right (actual_bounds h ht hH z hz S hS s).2 hn
  have he : (∏ p ∈ S,(1-ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p))*normalizing S s j = mixed K S s j := by
    exact (Finset.prod_mul_distrib).symm
  simpa only [add_mul,mul_assoc,he] using hh

end G5.RootBoxSieve
