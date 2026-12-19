import ReciprocalSums.Sieve.RootQuadratic
import ReciprocalSums.Sieve.RootIdealEuler
import ReciprocalSums.IdealSieve.IdealFiber

/-! One-sided comparison suffices: a nonsquare residue cannot have a norm-p prime ideal. -/
noncomputable section
namespace G5.RootQuadraticFiber
open Ideal NumberField Finset
open scoped Classical
open ReciprocalSums.Frobenius G5.RootQuadratic

variable {F : Type*} [Field F] [NumberField F]

theorem below_le_norm {P : Ideal (𝓞 F)} (hP : Prime P) : below P ≤ absNorm P := by
  have : P.IsPrime := isPrime_of_prime hP
  rw [← below_pow hP]
  exact Nat.le_self_pow (inertiaDeg_pos P ℤ).ne' _

theorem below_mem (P : Ideal (𝓞 F)) : (below P : 𝓞 F) ∈ P := Int.absNorm_under_mem P

theorem norm_cases (hF : Module.finrank ℚ F = 2) {P : Ideal (𝓞 F)}
    (hP : Prime P) : absNorm P = below P ∨ absNorm P = (below P)^2 := by
  have : P.IsPrime := isPrime_of_prime hP
  have hf : 0 < P.inertiaDeg ℤ := inertiaDeg_pos P ℤ
  have hpow := below_pow hP
  have hh := ReciprocalSums.Buchstab.norm_le_pow_of_mem (below_prime hP) (below_mem P)
  rw [(RingOfIntegers.rank F).trans hF, ← hpow] at hh
  have hle := (Nat.pow_le_pow_iff_right (below_prime hP).one_lt).mp hh
  have he : P.inertiaDeg ℤ = 1 ∨ P.inertiaDeg ℤ = 2 := by omega
  rcases he with he|he
  · exact Or.inl (by simpa [he] using hpow.symm)
  · exact Or.inr (by simpa [he] using hpow.symm)

theorem norm_square_scalar (hF : Module.finrank ℚ F = 2) {P : Ideal (𝓞 F)}
    {p : ℕ} (hp : p.Prime) (hP : Prime P) (hb : below P = p)
    (hn : absNorm P = p^2) : P = Ideal.span ({(p : 𝓞 F)} : Set (𝓞 F)) := by
  have hm : (p:𝓞 F) ∈ P := by simpa [hb] using below_mem P
  have hd : P ∣ Ideal.span ({(p:𝓞 F)} : Set (𝓞 F)) :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  obtain ⟨J,hJ⟩ := hd
  have he := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_natCast,(RingOfIntegers.rank F).trans hF,map_mul,hn] at he
  have hj : Ideal.absNorm J = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [mul_one,← he]
  rw [Ideal.absNorm_eq_one_iff.mp hj,← Ideal.one_eq_top,mul_one] at hJ
  exact hJ.symm

def fiber (S : Finset (Ideal (𝓞 F))) (p : ℕ) := S.filter fun P ↦ below P = p

theorem fiber_weight_lower {S : Finset (Ideal (𝓞 F))} {p : ℕ}
    (hS : ∀ P ∈ S, Prime P) (hp : p.Prime) :
    ∀ P ∈ fiber S p, 1 - 1/(p:ℝ) ≤ 1-weight P := by
  intro P hP
  obtain ⟨hs,hb⟩ := mem_filter.mp hP
  have hh : (p:ℝ) ≤ absNorm P := by exact_mod_cast (hb ▸ below_le_norm (hS P hs))
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  unfold weight
  rw [← one_div]
  exact sub_le_sub_left (one_div_le_one_div_of_le hp0 hh) _

theorem square_le_fiber (hF : Module.finrank ℚ F = 2)
    {S : Finset (Ideal (𝓞 F))} {p : ℕ} (hS : ∀ P ∈ S, Prime P) (hp : p.Prime) :
    (1 - 1/(p:ℝ))^2 ≤ ∏ P ∈ fiber S p, (1-weight P) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have ha : 0 ≤ 1 - 1/(p:ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr hp1)
  have ha1 : 1 - 1/(p:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have hc : (fiber S p).card ≤ 2 := by
    have hh := card_fiber (s := fiber S p) (p := p) (fun P hP ↦
      ⟨hS P (mem_filter.mp hP).1,(mem_filter.mp hP).2⟩)
    simpa [(RingOfIntegers.rank F).trans hF] using hh
  have he : (fiber S p).card = 0 ∨ (fiber S p).card = 1 ∨ (fiber S p).card = 2 := by omega
  have hpow : (1-1/(p:ℝ))^2 ≤ (1-1/(p:ℝ))^(fiber S p).card := by
    rcases he with he|he|he
    · rw [he,pow_zero]; nlinarith
    · rw [he,pow_one]; nlinarith
    · rw [he]
  refine hpow.trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ ↦ ha) (fiber_weight_lower hS hp)

variable {K : ℤ} [Fact (¬ IsSquare (ReciprocalSums.Arithmetic.Local.discZ K : ℚ))]

theorem normFactor_le_fiber (S : Finset (Ideal (𝓞 (QField (ReciprocalSums.Arithmetic.Local.discZ K)))))
    (hS : ∀ P ∈ S, Prime P) {p : ℕ} (hg : ReciprocalSums.Arithmetic.Local.good K p) :
    RootSemiEuler.normFactor K p ≤ ∏ P ∈ fiber S p, (1-weight P) := by
  let _ : Fact p.Prime := ⟨hg.1⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hg.1.pos
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hg.1.one_le
  unfold RootSemiEuler.normFactor
  rw [dite_eq_left hg.1]
  dsimp only
  rcases ReciprocalSums.Arithmetic.Local.char_cases hg with hc|hc
  · rw [hc]
    simpa [sq] using square_le_fiber (degree (ReciprocalSums.Arithmetic.Local.discZ K)) hS hg.1
  · rw [hc]
    have hn : ∀ P ∈ fiber S p, absNorm P = p^2 := by
      intro P hP
      obtain ⟨hs,hb⟩ := mem_filter.mp hP
      rcases norm_cases (degree (ReciprocalSums.Arithmetic.Local.discZ K)) (hS P hs) with hn|hn
      · have he : absNorm P = p := hn.trans hb
        have hq := norm_prime_square (ReciprocalSums.Arithmetic.Local.discZ K) P (hS P hs) hg.1 he
        have hc' : legendreSym p (ReciprocalSums.Arithmetic.Local.discZ K) = -1 := by exact_mod_cast hc
        exact False.elim (((legendreSym.eq_neg_one_iff p).mp hc') hq)
      · simpa [hb] using hn
    have hs : fiber S p ⊆ {Ideal.span ({(p : 𝓞 (QField (ReciprocalSums.Arithmetic.Local.discZ K)))} : Set _)} := by
      intro P hP
      exact mem_singleton.mpr (norm_square_scalar (degree (ReciprocalSums.Arithmetic.Local.discZ K)) hg.1
        (hS P (mem_filter.mp hP).1) (mem_filter.mp hP).2 (hn P hP))
    have hcard : (fiber S p).card ≤ 1 := (card_le_card hs).trans (by simp)
    have he : (∏ P ∈ fiber S p, (1-weight P)) = (1-1/(p:ℝ)^2)^(fiber S p).card := by
      rw [← prod_const]
      exact prod_congr rfl fun P hP ↦ by simp [weight,hn P hP,one_div]
    rw [he]
    have ha : 1-1/(p:ℝ)^2 ≤ 1 := sub_le_self _ (by positivity)
    have heq : (1-1/(p:ℝ))*(1-(-1)/(p:ℝ)) = 1-1/(p:ℝ)^2 := by field_simp; ring
    rw [heq]
    have hcase : (fiber S p).card = 0 ∨ (fiber S p).card = 1 := by omega
    rcases hcase with h|h <;> simp [h,ha]

end G5.RootQuadraticFiber
