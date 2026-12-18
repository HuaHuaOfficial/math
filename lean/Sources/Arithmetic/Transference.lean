import AstraCount
import RootBonferroni

/-! Finite four-direction transference on the precise bounded lattice.
There is one defect sum per linear form. The norm form keeps a prime
indicator in both the main mass and the four defect sums. -/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
namespace G5.AstraTransference
open DotsRaw DotsRectangle G5.AstraCount G5.RootBonferroni
variable {K N L A B C a b x y X U V W : ℕ} {t η : ℚ} {H : ℝ}

def primesThrough (w : ℕ) : Finset ℕ := (Finset.range (w+1)).filter Nat.Prime

def normalizer (s : Finset ℕ) : ℝ := ∏ p ∈ s, (p:ℝ)/((p:ℝ)-1)

def cramer (s : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ s, ¬ p ∣ n then normalizer s else 0

def linearQ (K A B : ℕ) (z : ℕ × ℕ) : Fin 4 → ℕ :=
  ![z.1/A, z.2, ((z.1:ℤ)-z.2).toNat, ((K:ℤ)*z.2-z.1).toNat/B]

def normQ (K C : ℕ) (z : ℕ × ℕ) : ℕ := (F K z.1 z.2).toNat/C

def bad (l : Fin 4 → ℕ) (p : ℕ) : Prop := ∃ i, p ∣ l i

def replaceTerm (u v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (u i-v i) * ∏ j : Fin 4, if j < i then u j else if i < j then v j else 1

theorem telescope (u v : Fin 4 → ℝ) :
    (∏ i, u i) = (∏ i, v i) + ∑ i, replaceTerm u v i := by
  simp [replaceTerm,Fin.prod_univ_four,Fin.sum_univ_four,show (0 : Fin 4) < 1 by decide,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show (2 : Fin 4) < 3 by decide, show ¬ (1 : Fin 4) < 0 by decide,
    show ¬ (2 : Fin 4) < 0 by decide, show ¬ (2 : Fin 4) < 1 by decide,
    show ¬ (3 : Fin 4) < 0 by decide, show ¬ (3 : Fin 4) < 1 by decide,
    show ¬ (3 : Fin 4) < 2 by decide]
  ring

theorem cramer_product (s : Finset ℕ) (l : Fin 4 → ℕ) :
    (∏ i, cramer s (l i)) = normalizer s ^ 4 * avoidance (hitCount s (bad l)) := by
  by_cases h : ∀ p ∈ s, ¬ bad l p
  · have hu (i : Fin 4) : cramer s (l i) = normalizer s :=
      ite_eq_left (fun p hp he => h p hp ⟨i,he⟩)
    rw [(hitCount_eq_zero_iff s _).mpr h]
    simp [hu,avoidance]
  · have he := (hitCount_eq_zero_iff s _).not.mpr h
    push Not at h
    obtain ⟨p,hp,i,hi⟩ := h
    have hi0 : cramer s (l i) = 0 := ite_eq_right (fun ha => ha p hp hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi0]
    simp [avoidance,he]

def mainWeight (K A B C : ℕ) (s : Finset ℕ) (z : ℕ × ℕ) : ℝ :=
  normPrime (normQ K C z) * ∏ i, cramer s (linearQ K A B z i)

def defectWeight (K A B C : ℕ) (s : Finset ℕ) (i : Fin 4) (z : ℕ × ℕ) : ℝ :=
  normPrime (normQ K C z) *
    replaceTerm (theta ∘ linearQ K A B z) (cramer s ∘ linearQ K A B z) i

def main (K A B C : ℕ) (s : Finset ℕ) (Ω : Finset (ℕ × ℕ)) : ℝ :=
  ∑ z ∈ Ω, mainWeight K A B C s z

def defect (K A B C : ℕ) (s : Finset ℕ) (Ω : Finset (ℕ × ℕ)) (i : Fin 4) : ℝ :=
  ∑ z ∈ Ω, defectWeight K A B C s i z

theorem weight_equation (K A B C : ℕ) (z : ℕ × ℕ) :
    wt K A B C z = normPrime (normQ K C z) * ∏ i, theta (linearQ K A B z i) := by
  simp [wt,normQ,linearQ,Fin.prod_univ_succ]
  ring

theorem mass_equation (K L A B C a b : ℕ) (t η : ℚ) (H : ℝ) (s : Finset ℕ) :
    mass K L A B C a b t η H =
      main K A B C s (box L a b t η H) + ∑ i, defect K A B C s (box L a b t η H) i := by
  unfold mass main defect
  rw [Finset.sum_comm (s:=Finset.univ) (t:=box L a b t η H), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [weight_equation]
  have he := telescope (theta ∘ linearQ K A B z) (cramer s ∘ linearQ K A B z)
  change normPrime (normQ K C z) * (∏ i,(theta ∘ linearQ K A B z) i) = _
  rw [he,mul_add,Finset.mul_sum]
  rfl

theorem main_equation (K A B C : ℕ) (s : Finset ℕ) (Ω : Finset (ℕ × ℕ)) :
    main K A B C s Ω =
      normalizer s ^ 4 * ∑ z ∈ Ω, normPrime (normQ K C z) *
        avoidance (hitCount s (bad (linearQ K A B z))) := by
  unfold main
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  unfold mainWeight
  rw [cramer_product]
  ring

theorem main_bonferroni (K A B C : ℕ) (s : Finset ℕ) (Ω : Finset (ℕ × ℕ)) (m : ℕ) :
    normalizer s ^ 4 * (∑ z ∈ Ω, normPrime (normQ K C z) *
      subsetTruncation s (bad (linearQ K A B z)) (2*m+1)) ≤ main K A B C s Ω ∧
    main K A B C s Ω ≤ normalizer s ^ 4 * (∑ z ∈ Ω, normPrime (normQ K C z) *
      subsetTruncation s (bad (linearQ K A B z)) (2*m)) := by
  have h := weighted_subset_bounds Ω (fun z => normPrime (normQ K C z)) s
    (fun p z => bad (linearQ K A B z) p) m (by
      intro z hz
      unfold normPrime
      split <;> norm_num)
  rw [main_equation]
  have hn : 0≤normalizer s^4 := by positivity
  exact ⟨mul_le_mul_of_nonneg_left h.1 hn,mul_le_mul_of_nonneg_left h.2 hn⟩

theorem main_minus_sum_abs (K L A B C a b : ℕ) (t η : ℚ) (H : ℝ) (s : Finset ℕ) :
    main K A B C s (box L a b t η H) -
      ∑ i, |defect K A B C s (box L a b t η H) i| ≤ mass K L A B C a b t η H := by
  rw [mass_equation K L A B C a b t η H s,sub_eq_add_neg,← Finset.sum_neg_distrib]
  exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => neg_abs_le _)

/-- The four errors can be bounded independently. -/
theorem mass_lower {s : Finset ℕ} {c D T : ℝ}
    (hm : c*T ≤ main K A B C s (box L a b t η H))
    (hd : ∀ i, |defect K A B C s (box L a b t η H) i| ≤ D*T) :
    (c-4*D)*T ≤ mass K L A B C a b t η H := by
  have hu : (∑ i, |defect K A B C s (box L a b t η H) i|) ≤ 4*(D*T) := by
    calc
      _ ≤ ∑ _ : Fin 4, D*T := Finset.sum_le_sum (fun i _ => hd i)
      _ = _ := by simp
  have he := main_minus_sum_abs K L A B C a b t η H s
  linarith

end G5.AstraTransference
end
#print axioms G5.AstraTransference.telescope
#print axioms G5.AstraTransference.cramer_product
#print axioms G5.AstraTransference.mass_equation
#print axioms G5.AstraTransference.main_equation
#print axioms G5.AstraTransference.main_bonferroni
#print axioms G5.AstraTransference.mass_lower
