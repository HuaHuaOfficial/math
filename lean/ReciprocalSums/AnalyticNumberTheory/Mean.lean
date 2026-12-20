import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation
import ReciprocalSums.GowersNorms.Adjust
import Mathlib.Data.Nat.Factorization.Basic

/-! Prefix mass on [1,N]. The empty intersection counts N. Every other
intersection has modulus the product of its distinct primes, with no size restriction. -/
open Finset ReciprocalSums.CramerModel ReciprocalSums.Diophantine.Literature
open ReciprocalSums.Arithmetic.Local (normalizer)
open scoped Classical
noncomputable section
namespace ReciprocalSums.MeanEstimates

abbrev Pr (Q : ℕ) := ↥Q.primesLE
variable {Q : ℕ}
def bad (i : Pr Q) (n : ℕ) : Prop := i.val ∣ n
def g (i : Pr Q) : ℝ := 1 / (i.val:ℝ)
def weight (Q : ℕ) : ℝ := ∏ p ∈ Q.primesLE, normalizer p

theorem prime (i : Pr Q) : i.val.Prime := (Nat.mem_primesLE.mp i.property).2

theorem all_iff (T : Finset (Pr Q)) (n : ℕ) :
    (∀ i ∈ T, bad i n) ↔ (∏ i ∈ T, i.val) ∣ n := by
  constructor
  · intro h
    have e : ∏ i ∈ T.image Subtype.val, i = ∏ i ∈ T, i.val :=
      prod_image (fun _ _ _ _ he => Subtype.ext he)
    rw [← e]
    apply prod_primes_dvd
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (prime i).prime
    · intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      exact h i hi
  · exact fun h i hi => (dvd_prod_of_mem (fun j : Pr Q => j.val) hi).trans h

theorem count (N : ℕ) (T : Finset (Pr Q)) :
    |intersection (Ioc 0 N) bad T - ((Ioc 0 N).card:ℝ) * ∏ i ∈ T, g i| ≤ 1 := by
  let d := ∏ i ∈ T, i.val
  have e : intersection (Ioc 0 N) bad T = ((N / d : ℕ):ℝ) := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div, ← sum_boole]
    apply sum_congr rfl
    intro n _
    simp only [all_iff, d]
  have eg : ∏ i ∈ T, g i = (d:ℝ)⁻¹ := by
    simp only [g,one_div,prod_inv_distrib,d,Nat.cast_prod]
  rw [e, eg, Nat.card_Ioc, Nat.sub_zero, ← div_eq_mul_inv, ← Nat.floor_div_eq_div (K:=ℝ)]
  have h := Nat.floor_le (show 0 ≤ (N:ℝ)/d by positivity)
  have h' := Nat.lt_floor_add_one ((N:ℝ)/d)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem mass (N Q : ℕ) :
    ∑ n ∈ Ioc 0 N, rawCramer Q n = weight Q * avoid (Ioc 0 N) (bad (Q:=Q)) := by
  rw [raw_eq, avoid, mul_sum]
  apply sum_congr rfl
  intro n _
  unfold model cramer weight
  split_ifs with h
  · rw [mul_one]
    apply prod_congr rfl
    intro p hp
    exact ite_eq_right fun hd => h ⟨p,hp⟩ (by exact_mod_cast hd)
  · rw [mul_zero]
    obtain ⟨p,hp⟩ := not_forall.mp h
    have hd : p.val ∣ n := not_not.mp hp
    exact prod_eq_zero p.property (ite_eq_left (by exact_mod_cast hd))

theorem cancel (Q : ℕ) : weight Q * ∏ i : Pr Q, (1 - g i) = 1 := by
  unfold weight
  rw [← subtype_prod, ← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  have hp : 1 < (i.val:ℝ) := by exact_mod_cast (prime i).one_lt
  rw [normalizer_eq (prime i).pos,g]
  exact inv_mul_cancel₀ (sub_pos.mpr ((div_lt_one (by linarith)).mpr hp)).ne'

theorem weight_bounds (hq : 0 < Q) : 0 ≤ weight Q ∧ weight Q ≤ (Q:ℝ) := by
  have hn (p) (h : p ∈ Q.primesLE) : 0 ≤ normalizer p :=
    zero_le_one.trans (normalizer_one (Nat.mem_primesLE.mp h).2.two_le)
  refine ⟨prod_nonneg hn, ?_⟩
  rw [← telescoping Q hq]
  exact prod_le_prod_of_subset_of_one_le₀
    (fun p h => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.two_le,(Nat.mem_primesLE.mp h).1⟩)
    hn (fun p h _ => normalizer_one (mem_Icc.mp h).1)

theorem g_lt (i : Pr Q) : g i < 1 := by
  have h : 1 < (i.val:ℝ) := by exact_mod_cast (prime i).one_lt
  exact (div_lt_one (by linarith : 0 < (i.val:ℝ))).mpr h

theorem tail (hq : 0 < Q) :
    Real.exp (2 * ∑ i : Pr Q, g i) ≤ (Q:ℝ)^2 := by
  rw [two_mul,Real.exp_add,← sq]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  refine le_trans ?_ (weight_bounds hq).2
  unfold weight
  rw [← subtype_prod,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_
  intro i _
  rw [normalizer_eq (prime i).pos,← one_div (1-1/(i.val:ℝ))]
  exact Real.exp_bound_div_one_sub_of_interval (by unfold g; positivity) (g_lt i)

theorem main (N Q m : ℕ) (hq : 0<Q) :
    |(∑ n ∈ Ioc 0 N, ReciprocalSums.Diophantine.Literature.rawCramer Q n) - (N:ℝ)| ≤
      (Q:ℝ)*(ReciprocalSums.CramerModel.truncCost Q (2*m+1) + (N:ℝ)*((Q:ℝ)^2 / (2:ℝ)^(2*m+1))) := by
  have hn : Fintype.card (Pr Q) ≤ Q := by
    have hs : Q.primesLE ⊆ Ioc 0 Q := fun p h =>
      mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,(Nat.mem_primesLE.mp h).1⟩
    simpa only [Pr,Fintype.card_coe,Nat.card_Ioc,Nat.sub_zero] using card_le_card hs
  have h := bonferroni_error (Ioc 0 N) bad (g (Q:=Q)) m
    (fun i => by unfold g; positivity) (fun i => (g_lt i).le) zero_le_one
    (fun T _ => count N T)
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  obtain ⟨hw,hq'⟩ := weight_bounds hq
  have eq : weight Q * ((N:ℝ) * ∏ i : Pr Q, (1-g i)) = N := by
    rw [mul_left_comm,cancel,mul_one]
  rw [mass,← eq,← mul_sub,abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left h hw).trans ?_
  have he := tail hq
  unfold transferCost truncCost
  rw [mul_one,eq]
  gcongr

end ReciprocalSums.MeanEstimates

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
