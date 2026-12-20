import ReciprocalSums.SimultaneousPrimes.CrossComplete
import ReciprocalSums.SimultaneousPrimes.CrossCompare
import ReciprocalSums.NumberFields.Lower

/-! Necessary uniform lower estimate on any six-ray local density. For p ≥ 64
we pay at most 42/(p*(p-1)) relative to the sixth power of the Cramér factor. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace ReciprocalSums.CrossSieve
set_option autoImplicit false
set_option maxHeartbeats 800000

def Regular (J : ℕ → ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ 64 ≤ p ∧ 0 ≤ J p ∧ J p ≤ 6/((p:ℝ)-1)

def correctionLoss (p : ℕ) : ℝ := 42/((p:ℝ)*((p:ℝ)-1))

theorem density_bound {J : ℕ → ℝ} {p : ℕ} (hg : Regular J p) :
    0 ≤ J p ∧ J p ≤ 9/(p:ℝ) ∧ J p ≤ 1/2 := by
  have h : (64:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  exact ⟨hg.2.2.1,hg.2.2.2.trans ((div_le_div_iff₀ h1 h0).mpr (by linarith)),
    hg.2.2.2.trans ((div_le_iff₀ h1).mpr (by linarith))⟩

theorem loss_bounds {p : ℕ} (hp : 64 ≤ p) :
    0 ≤ correctionLoss p ∧ correctionLoss p ≤ 1 := by
  have h : (64:ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ) - 1 := by linarith
  unfold correctionLoss
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by nlinarith)⟩


theorem cramer_local_lower {J : ℕ → ℝ} {p : ℕ} (hg : Regular J p) :
    1 - correctionLoss p ≤ (1-J p) * ((p:ℝ)/((p:ℝ)-1))^6 := by
  have h : (64:ℝ) ≤ p := by exact_mod_cast hg.2.1
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 ≤ 1 - 6/((p:ℝ)-1) := sub_nonneg.mpr
    ((div_le_iff₀ h1).mpr (by linarith))
  have h3 : 1 + 6/((p:ℝ)-1) ≤ ((p:ℝ)/((p:ℝ)-1))^6 := by
    have ha : -2 ≤ 1/((p:ℝ)-1) := by exact (by norm_num : (-2:ℝ) ≤ 0).trans (by positivity)
    have hb := one_add_mul_le_pow ha 6
    rw [show 1 + 1/((p:ℝ)-1) = (p:ℝ)/((p:ℝ)-1) by field_simp <;> ring] at hb
    simp only [Nat.cast_ofNat] at hb
    exact le_trans (show 1 + 6/((p:ℝ)-1) ≤ 1 + 6*(1/((p:ℝ)-1)) from le_of_eq (by ring)) hb
  refine le_trans ?_ (mul_le_mul (sub_le_sub_left hg.2.2.2 1) h3 (by positivity)
    (h2.trans (sub_le_sub_left hg.2.2.2 1)))
  unfold correctionLoss
  have hr : 36/((p:ℝ)-1)^2 ≤ 42/((p:ℝ)*((p:ℝ)-1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show (0:ℝ)≤p-7 by linarith) h1.le]
  linarith only [hr,show (1-6/((p:ℝ)-1))*(1+6/((p:ℝ)-1)) = 1-36/((p:ℝ)-1)^2 by field_simp <;> ring]

theorem correctionLoss_Ico (n : ℕ) (hn : 64 ≤ n) :
    ∑ p ∈ Ico 64 n, correctionLoss p = 42/63 - 42/((n:ℝ)-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
    have h0 : (0:ℝ) < n := by linarith
    have h1 : 0 < (n:ℝ)-1 := by linarith
    rw [sum_Ico_succ_top hn,ih,correctionLoss,Nat.cast_succ,add_sub_cancel_right]
    field_simp
    ring

theorem correctionLoss_sum (S : Finset ℕ) (hS : ∀ p ∈ S, 64 ≤ p) :
    ∑ p ∈ S, correctionLoss p ≤ 42/63 := by
  let n := S.sup id + 64
  have hn : 64 ≤ n := by unfold n; omega
  have ht : S ⊆ Ico 64 n := by
    intro p hp
    have h : p ≤ S.sup id := Finset.le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hS p hp,by unfold n; omega⟩
  refine (sum_le_sum_of_subset_of_nonneg ht (fun p hp _ => (loss_bounds (mem_Ico.mp hp).1).1)).trans ?_
  rw [correctionLoss_Ico n hn]
  have hh : (64:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n:ℝ)-1 := by linarith
  exact sub_le_self _ (by positivity)

theorem correctionLoss_prod (S : Finset ℕ) (hS : ∀ p ∈ S, 64 ≤ p) :
    1 - ∑ p ∈ S, correctionLoss p ≤ ∏ p ∈ S, (1 - correctionLoss p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have ht : ∀ q ∈ S, 64 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨hl,hr⟩ := loss_bounds (hS p (mem_insert_self _ _))
    have hs : 0 ≤ ∑ q ∈ S, correctionLoss q :=
      sum_nonneg fun q hq => (loss_bounds (ht q hq)).1
    rw [sum_insert hp,prod_insert hp]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih ht) (sub_nonneg.mpr hr))
    nlinarith [mul_nonneg hl hs]

theorem cramer_euler_lower {J : ℕ → ℝ} (S : Finset ℕ) (hS : ∀ p ∈ S, Regular J p) :
    (2:ℝ)/9 ≤ (∏ p ∈ S, (1 - J p)) * ReciprocalSums.Transference.normalizer S ^6 := by
  unfold ReciprocalSums.Transference.normalizer
  have ht : ∀ p ∈ S, 64 ≤ p := fun p hp => (hS p hp).2.1
  rw [← prod_pow, ← prod_mul_distrib]
  calc
    (2:ℝ)/9 ≤ 1 - ∑ p ∈ S, correctionLoss p := by linarith [correctionLoss_sum S ht]
    _ ≤ ∏ p ∈ S, (1 - correctionLoss p) := correctionLoss_prod S ht
    _ ≤ _ := prod_le_prod₀ (fun p hp => sub_nonneg.mpr (loss_bounds (ht p hp)).2)
      (fun p hp => cramer_local_lower (hS p hp))

end ReciprocalSums.CrossSieve

open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter

namespace ReciprocalSums.CrossKai
open ReciprocalSums.PrimesInNumberFields (cr_nonneg norm_order)
open ReciprocalSums.CrossSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 6 → Plane} {d : Fin 6 → ℕ}
variable {u v : Fin 6 → ℤ → ℝ}

variable {J : ℕ → ℝ}
variable {Q R : Finset ℕ} {g : Fin 6 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

/-!
  The positive model uses true prime ideals (with their generators)
  and the actual density of six bad directions.  Q consists of good
  primes. R includes also the finitely many old and exceptional primes.
  Ω may be a single *fixed* auxiliary-class subsum. It is not allowed
  to count a generator twice.
-/

def atom (d : Fin 6 → ℕ) (g : Fin 6 → ℤ → Prop) (ρ : ℝ)
    (F : ℕ → ℝ) (i : Fin 6) (n : ℤ) : ℝ :=
  if g i n then F (n.toNat / d i) / ρ else 0

def valAt (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane) (d : Fin 6 → ℕ)
    (α : 𝓞 E) (i : Fin 6) : ℕ := (entries e r α i).toNat / d i

def hit (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane) (d : Fin 6 → ℕ)
    (p : ℕ) (a : Ideal (𝓞 E) × 𝓞 E) :=
  ∃ i : Fin 6, p ∣ valAt e r d a.2 i

def lnWt (a : Ideal (𝓞 E) × 𝓞 E) := Real.log (Ideal.absNorm a.1 : ℝ)

theorem hot_prime (hd : ∀ i, 0 < d i) (i : Fin 6) (n : ℕ)
    (h : atom d g ρ theta i (↑(d i * n) : ℤ) ≠ 0) : n.Prime := by
  by_contra hn
  apply h
  simp only [atom,Int.toNat_natCast,Nat.mul_div_cancel_left _ (hd i),theta,ite_eq_right hn,
    zero_div,ite_self]

/-- Log-norm Kai remainder on the genuine prime-ideal pairs. -/
structure PrimeInput (J : ℕ → ℝ) (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane)
    (d : Fin 6 → ℕ) (g : Fin 6 → ℤ → Prop) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (M : ℕ) (Q R : Finset ℕ) (ρ V w : ℝ) (F₀ : ℕ → ℝ)
    (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)) : Prop where
  normForm : ∀ a ∈ Ω, a.1 ∈ ReciprocalSums.Buchstab.box (𝓞 E) M ∧ a.2 ∈ S ∧
    gen a.2 = c*a.1 ∧ Prime a.1
  gate : ∀ a ∈ Ω, ∀ i, g i (entries e r a.2 i)
  smallUnits : ∀ a ∈ Ω, ∀ p ∈ R, p ∉ Q → ¬hit e r d p a
  usual : ∀ p ∈ Q, Regular J p ∧ (p : ℝ) ≤ w
  subset : Q ⊆ R
  primes : ∀ p ∈ R, p.Prime
  width : 2 ≤ w
  base : 0 ≤ V
  scale : 0 < ρ
  scaleBound : normalizer R ≤ ρ
  error : ∀ d₀ ∈ Finset.Icc 1 ⌊w^sieveExponent⌋₊, 0 ≤ F₀ d₀
  totalError : (∑ d₀ ∈ Finset.Icc 1 ⌊w^sieveExponent⌋₊, F₀ d₀) * ρ ^ 6 ≤ V / 18
  kai : ∀ T ⊆ Q, (∏ p ∈ T,p) ≤ ⌊w^sieveExponent⌋₊ →
    |subsetMoment Ω lnWt (hit e r d) T - V*(∏ p ∈ T,J p)| ≤ F₀ (∏ p ∈ T,p)

theorem lnWt_nonneg (a : Ideal (𝓞 E) × 𝓞 E) (hm : a.1 ∈ ReciprocalSums.Buchstab.box (𝓞 E) M) :
    0 ≤ lnWt a := by
  have h0 := (ReciprocalSums.Buchstab.mem_box.mp hm).1
  have h1 : 0 < Ideal.absNorm a.1 := Nat.pos_of_ne_zero
    (fun hz => h0 (Ideal.absNorm_eq_zero_iff.mp hz))
  exact Real.log_nonneg (by exact_mod_cast h1)

/-- Uniform positive lower after normalization, including all old
    primes in R; the congruence error is charged once, not per term. -/
theorem normalized_lower (h : PrimeInput J e r d g c S M Q R ρ V w F₀ Ω) :
    V / 18 ≤ sifted Ω lnWt (hit e r d) Q * normalizer R ^ 6 := by
  have hg (p : ℕ) (hp : p ∈ Q) := (h.usual p hp).1
  have hs := (sieve_bounds Ω lnWt (hit e r d) Q (J) w V F₀
    h.width (fun p hp => ⟨(hg p hp).1,(by have := (hg p hp).2.1;omega),(h.usual p hp).2⟩)
    (fun p hp => by
      obtain ⟨h1,h2,h3⟩ := density_bound (hg p hp)
      exact ⟨h1,h3,h2⟩)
    h.base (fun a ha => lnWt_nonneg a (h.normForm a ha).1) h.error h.kai).1
  obtain ⟨h0,hN⟩ := norm_order h.subset h.primes
  have hor := h0.trans hN
  have he := cramer_euler_lower Q hg
  have hp : 0 ≤ ∏ p ∈ Q, (1 - J p) :=
    Finset.prod_nonneg fun p hq => sub_nonneg.mpr
      ((density_bound (hg p hq)).2.2.trans (by norm_num))
  have h1 := mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hN 6) hp)) h.base
  have h2 := mul_le_mul_of_nonneg_right hs (pow_nonneg hor 6)
  have h3 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hor h.scaleBound 6)
    (Finset.sum_nonneg h.error)).trans h.totalError
  linarith only [h1,h2,h3]

/-- All generator contributions in the original prime-plus-semiprime
    target, including generators in nonprincipal classes. -/
def entryTerm (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane) (c : Ideal (𝓞 E))
    (z : ℕ) (v : Fin 6 → ℤ → ℝ) (a : Ideal (𝓞 E) × 𝓞 E) : ℝ :=
  if gen a.2 = c*a.1 ∧ (Prime a.1 ∨ semi z a.1)
  then ∏ i, v i (entries e r a.2 i) else 0

theorem total_re (M z : ℕ) (v : Fin 6 → ℤ → ℝ) :
    (total M z S c (block e r v)).re =
    ∑ a ∈ (ReciprocalSums.Buchstab.box (𝓞 E) M) ×ˢ S, entryTerm e r c z v a := by
  unfold total target targetWeight
  rw [Complex.re_sum,Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_filter,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hi : gen α = c*I <;> by_cases hj : Prime I ∨ semi z I <;>
    simp [entryTerm,block,ReciprocalSums.Buchstab.mainWeight,hi,hj, -Complex.ofReal_prod]

theorem charge_log (h : PrimeInput J e r d g c S M Q R ρ V w F₀ Ω)
    (hX : 1 < X) (hM : M ≤ X^3) (z : ℕ) :
    sifted Ω lnWt (hit e r d) Q * normalizer R ^ 6 ≤
    3 * Real.log X * ρ^6 * (total M z S c (block e r (atom d g ρ (cramer R)))).re := by
  let U := Ω.filter fun a => ∀ p ∈ Q, ¬hit e r d p a
  let Y := (ReciprocalSums.Buchstab.box (𝓞 E) M) ×ˢ S
  have hsub : U ⊆ Y := by
    intro a ha
    have H := h.normForm a (Finset.mem_filter.mp ha).1
    exact Finset.mem_product.mpr ⟨H.1,H.2.1⟩
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hlog := Real.log_pos hx
  have hρ := h.scale
  rw [total_re,sifted,Finset.sum_mul,Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro a ha
    obtain ⟨haΩ,hu⟩ := Finset.mem_filter.mp ha
    obtain ⟨haM,-,hgen,hpr⟩ := h.normForm a haΩ
    have hc (i : Fin 6) :
        atom d g ρ (cramer R) i (entries e r a.2 i) = normalizer R / ρ := by
      have hcr : ∀ p ∈ R, ¬p∣valAt e r d a.2 i := by
        intro p hp hpi
        by_cases hpQ : p ∈ Q
        · exact hu p hpQ ⟨i,hpi⟩
        · exact h.smallUnits a haΩ p hp hpQ ⟨i,hpi⟩
      unfold valAt at hcr
      rw [atom,ite_eq_left (h.gate a haΩ i),cramer,ite_eq_left hcr]
    have hw : lnWt a ≤ 3 * Real.log X := by
      let n := Ideal.absNorm a.1
      have hn : n ≠ 0 := fun hg => hpr.ne_zero (Ideal.absNorm_eq_zero_iff.mp hg)
      have hb : n ≤ X^3 := (ReciprocalSums.Buchstab.mem_box.mp haM).2.trans hM
      have hlog' := Real.log_le_log (show (0:ℝ)<n by positivity)
        (show (n:ℝ) ≤ (X:ℝ)^3 by exact_mod_cast hb)
      rw [Real.log_pow,Nat.cast_ofNat] at hlog'
      exact hlog'
    change _ ≤ _ * entryTerm e r c z (atom d g ρ (cramer R)) a
    rw [entryTerm,ite_eq_left ⟨hgen,Or.inl hpr⟩]
    simp only [hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin,div_pow]
    rw [mul_assoc (3 * Real.log X),mul_div_cancel₀ _ (pow_ne_zero _ hρ.ne')]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  · intro a _ _
    apply mul_nonneg (by positivity)
    unfold entryTerm
    split
    · apply Finset.prod_nonneg
      intro i _
      unfold atom
      split
      · exact div_nonneg (cr_nonneg _ _) hρ.le
      · exact le_rfl
    · exact le_rfl

theorem model_lower (h : PrimeInput J e r d g c S M Q R ρ V w F₀ Ω)
    (hX : 1 < X) (hM : M ≤ X^3) (z : ℕ) :
    V / 18 ≤ 3 * Real.log X * ρ^6 *
      (total M z S c (block e r (atom d g ρ (cramer R)))).re :=
  (normalized_lower h).trans (charge_log h hX hM z)

end ReciprocalSums.CrossKai
