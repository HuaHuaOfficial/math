import ReciprocalSums.NumberFields.Compare
import ReciprocalSums.Sieve.RootCompleteSieve
import ReciprocalSums.Arithmetic.Euler
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

/-!
  The positive model uses true prime ideals (with their generators)
  and the actual density of four bad directions.  Q consists of good
  primes. R includes also the finitely many old and exceptional primes.
  Ω may be a single *fixed* auxiliary-class subsum. It is not allowed
  to count a generator twice.
-/

def atom (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (ρ : ℝ)
    (F : ℕ → ℝ) (i : Fin 4) (n : ℤ) : ℝ :=
  if g i n then F (n.toNat / d i) / ρ else 0

def valAt (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (d : Fin 4 → ℕ)
    (α : 𝓞 E) (i : Fin 4) : ℕ := (entries e r α i).toNat / d i

def hit (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (d : Fin 4 → ℕ)
    (p : ℕ) (a : Ideal (𝓞 E) × 𝓞 E) :=
  ReciprocalSums.Transference.bad (valAt e r d a.2) p

def lnWt (a : Ideal (𝓞 E) × 𝓞 E) := Real.log (Ideal.absNorm a.1 : ℝ)

theorem hot_prime (hd : ∀ i, 0 < d i) (i : Fin 4) (n : ℕ)
    (h : atom d g ρ theta i (↑(d i * n) : ℤ) ≠ 0) : n.Prime := by
  by_contra hn
  apply h
  simp only [atom,Int.toNat_natCast,Nat.mul_div_cancel_left _ (hd i),theta,ite_eq_right hn,
    zero_div,ite_self]

theorem cr_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ cramer R n := by
  unfold cramer normalizer
  split
  · apply Finset.prod_nonneg
    intro p _
    by_cases hp : p = 0
    · simp [hp]
    · exact div_nonneg (by positivity) (sub_nonneg.mpr
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp))
  · exact le_rfl

theorem norm_order (hQR : Q ⊆ R) (hR : ∀ p ∈ R, p.Prime) :
    (0 ≤ normalizer Q) ∧ normalizer Q ≤ normalizer R := by
  have h1 (p : ℕ) (hp : p ∈ R) : 1 ≤ (p:ℝ)/((p:ℝ)-1) := by
    have h : (1:ℝ) < p := by exact_mod_cast (hR p hp).one_lt
    exact (one_le_div (by linarith)).mpr (by linarith)
  constructor
  · exact Finset.prod_nonneg fun p hp => zero_le_one.trans (h1 p (hQR hp))
  · have hsd : (1:ℝ) ≤ normalizer (R \ Q) := by
      unfold normalizer
      nth_rw 1 [← Finset.prod_const_one (s:=R \ Q) (M:=ℝ)]
      exact Finset.prod_le_prod₀ (fun p _ => zero_le_one) (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1)
    have hnr : 0 ≤ normalizer Q := Finset.prod_nonneg fun p hp => zero_le_one.trans (h1 p (hQR hp))
    calc
      _ = 1 * normalizer Q := (one_mul _).symm
      _ ≤ normalizer (R \ Q) * normalizer Q := mul_le_mul_of_nonneg_right hsd hnr
      _ = _ := Finset.prod_sdiff hQR

/-- Log-norm Kai remainder on the genuine prime-ideal pairs. -/
structure PrimeInput (K : ℕ) (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane)
    (d : Fin 4 → ℕ) (g : Fin 4 → ℤ → Prop) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (M : ℕ) (Q R : Finset ℕ) (ρ V w : ℝ) (F₀ : ℕ → ℝ)
    (Ω : Finset (Ideal (𝓞 E) × 𝓞 E)) : Prop where
  normForm : ∀ a ∈ Ω, a.1 ∈ ReciprocalSums.Buchstab.box (𝓞 E) M ∧ a.2 ∈ S ∧
    gen a.2 = c*a.1 ∧ Prime a.1
  gate : ∀ a ∈ Ω, ∀ i, g i (entries e r a.2 i)
  smallUnits : ∀ a ∈ Ω, ∀ p ∈ R, p ∉ Q → ¬hit e r d p a
  usual : ∀ p ∈ Q, ReciprocalSums.Arithmetic.Local.good K p ∧ (p : ℝ) ≤ w
  subset : Q ⊆ R
  primes : ∀ p ∈ R, p.Prime
  width : 2 ≤ w
  base : 0 ≤ V
  scale : 0 < ρ
  scaleBound : normalizer R ≤ ρ
  error : ∀ d₀ ∈ Finset.Icc 1 ⌊w^sieveExponent⌋₊, 0 ≤ F₀ d₀
  totalError : (∑ d₀ ∈ Finset.Icc 1 ⌊w^sieveExponent⌋₊, F₀ d₀) * ρ ^ 4 ≤ V / 18
  kai : ∀ T ⊆ Q, (∏ p ∈ T,p) ≤ ⌊w^sieveExponent⌋₊ →
    |subsetMoment Ω lnWt (hit e r d) T - V*(∏ p ∈ T,ReciprocalSums.Arithmetic.Local.density K p)| ≤ F₀ (∏ p ∈ T,p)

theorem lnWt_nonneg (a : Ideal (𝓞 E) × 𝓞 E) (hm : a.1 ∈ ReciprocalSums.Buchstab.box (𝓞 E) M) :
    0 ≤ lnWt a := by
  have h0 := (ReciprocalSums.Buchstab.mem_box.mp hm).1
  have h1 : 0 < Ideal.absNorm a.1 := Nat.pos_of_ne_zero
    (fun hz => h0 (Ideal.absNorm_eq_zero_iff.mp hz))
  exact Real.log_nonneg (by exact_mod_cast h1)

/-- Uniform positive lower after normalization, including all old
    primes in R; the congruence error is charged once, not per term. -/
theorem normalized_lower (h : PrimeInput K e r d g c S M Q R ρ V w F₀ Ω) :
    V / 18 ≤ sifted Ω lnWt (hit e r d) Q * normalizer R ^ 4 := by
  have hg (p : ℕ) (hp : p ∈ Q) := (h.usual p hp).1
  have hs := (sieve_bounds Ω lnWt (hit e r d) Q (ReciprocalSums.Arithmetic.Local.density K) w V F₀
    h.width (fun p hp => ⟨(hg p hp).1,(hg p hp).2.1,(h.usual p hp).2⟩)
    (fun p hp => by
      obtain ⟨h1,h2,h3⟩ := ReciprocalSums.Arithmetic.Local.density_bound (hg p hp)
      exact ⟨h1,h3,h2⟩)
    h.base (fun a ha => lnWt_nonneg a (h.normForm a ha).1) h.error h.kai).1
  obtain ⟨h0,hN⟩ := norm_order h.subset h.primes
  have hor := h0.trans hN
  have he := ReciprocalSums.Arithmetic.Local.cramer_euler_lower Q hg
  have hp : 0 ≤ ∏ p ∈ Q, (1 - ReciprocalSums.Arithmetic.Local.density K p) :=
    Finset.prod_nonneg fun p hq => sub_nonneg.mpr
      ((ReciprocalSums.Arithmetic.Local.density_bound (hg p hq)).2.2.trans (by norm_num))
  have h1 := mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hN 4) hp)) h.base
  have h2 := mul_le_mul_of_nonneg_right hs (pow_nonneg hor 4)
  have h3 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hor h.scaleBound 4)
    (Finset.sum_nonneg h.error)).trans h.totalError
  linarith only [h1,h2,h3]

/-- All generator contributions in the original prime-plus-semiprime
    target, including generators in nonprincipal classes. -/
def entryTerm (e : ZBasis (𝓞 E)) (r : Fin 4 → Plane) (c : Ideal (𝓞 E))
    (z : ℕ) (v : Fin 4 → ℤ → ℝ) (a : Ideal (𝓞 E) × 𝓞 E) : ℝ :=
  if gen a.2 = c*a.1 ∧ (Prime a.1 ∨ semi z a.1)
  then ∏ i, v i (entries e r a.2 i) else 0

theorem total_re (M z : ℕ) (v : Fin 4 → ℤ → ℝ) :
    (total M z S c (block e r v)).re =
    ∑ a ∈ (ReciprocalSums.Buchstab.box (𝓞 E) M) ×ˢ S, entryTerm e r c z v a := by
  unfold total target targetWeight
  rw [Complex.re_sum,Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_filter,Finset.sum_mul,Complex.re_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hi : gen α = c*I <;> by_cases hj : Prime I ∨ semi z I <;>
    simp [entryTerm,block,ReciprocalSums.Buchstab.mainWeight,hi,hj, -Complex.ofReal_prod]

theorem charge_log (h : PrimeInput K e r d g c S M Q R ρ V w F₀ Ω)
    (hX : 1 < X) (hM : M ≤ X^3) (z : ℕ) :
    sifted Ω lnWt (hit e r d) Q * normalizer R ^ 4 ≤
    3 * Real.log X * ρ^4 * (total M z S c (block e r (atom d g ρ (cramer R)))).re := by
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
    have hc (i : Fin 4) :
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

theorem model_lower (h : PrimeInput K e r d g c S M Q R ρ V w F₀ Ω)
    (hX : 1 < X) (hM : M ≤ X^3) (z : ℕ) :
    V / 18 ≤ 3 * Real.log X * ρ^4 *
      (total M z S c (block e r (atom d g ρ (cramer R)))).re :=
  (normalized_lower h).trans (charge_log h hX hM z)

end ReciprocalSums.PrimesInNumberFields
