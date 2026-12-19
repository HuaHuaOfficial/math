import ReciprocalSums.PrimeValues.PrimeExceptional

noncomputable section
open Finset Filter ReciprocalSums.MeanValues.Lattice ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity ReciprocalSums.Diophantine.PrimePower
open scoped Classical BigOperators
namespace ReciprocalSums.Diophantine.PrimeProfile
open ReciprocalSums.CramerModel

/-- The real `U^(r+1)[H]` norm, with its actual root and integer normalizer. -/
def intervalU (r H : ℕ) (f : ℤ → ℝ) :=
  (cubeAverage (r+1) H f)^((2^((r+1):ℕ):ℝ)⁻¹)

theorem intervalU_pow (r H : ℕ) (f : ℤ → ℝ) :
    intervalU r H f ^ (2^(r+1):ℕ) = cubeAverage (r+1) H f := by
  rw [intervalU,←Real.rpow_mul_natCast (paper_nonneg r H f)]
  push_cast
  rw [inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem moment_of_interval {r H : ℕ} {f : ℤ → ℝ} {B : ℝ}
    (hu : intervalU r H f ≤ B) (hb : B ≤ 1) :
    cubeAverage (r+1) H f ≤ B := by
  rw [← intervalU_pow]
  have h0 : 0 ≤ intervalU r H f := Real.rpow_nonneg (paper_nonneg ..) _
  rw [show (2^(r+1):ℕ) = (2^(r+1)-1)+1 by
        have : 0 < (2^(r+1):ℕ) := by positivity
        omega,pow_succ]
  exact (mul_le_of_le_one_left h0 (pow_le_one₀ h0 (hu.trans hb))).trans hu

theorem zero_interval (r H : ℕ) : cubeAverage (r+1) H (0 : ℤ → ℝ) = 0 := by
  have hz (z : Point (r+1) ℤ) : cubeProd 0 z = 0 :=
    prod_eq_zero (mem_univ ((fun _ => false) : Vertex (r+1))) (by simp)
  simp only [cubeAverage,hz,sum_const_zero,zero_div]

variable {D r : ℕ} {E : ℕ → Option RealZero}

/-- The upper zero-gap constraint on the actual candidate chosen at each length.
The two high-order inputs below must use precisely the same choice E. -/
def Admissible (D : ℕ) (E : ℕ → Option RealZero) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ z, E X = some z → exceptional c (spanN D X) z

/-- The precise high-order analytic input of Leng Theorem 7 at these lengths. -/
def Leng (D r : ℕ) (E : ℕ → Option RealZero) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    intervalU r (spanN D X) (mangoldt - sModel D X (E X)) ≤
      C * Real.exp (-((Real.log (spanN D X))^a))

/-- Exceptional branch of the Tao–Teräväinen power saving. -/
def CharacterPower (D r : ℕ) (E : ℕ → Option RealZero) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ z, E X = some z →
    intervalU r (spanN D X) (sModel D X (some z) - openModel D X) ≤ C * (z.q:ℝ)^(-a)

theorem leng_saving (hD : 1 ≤ D) (h : Leng D r E) :
    RapidPaper r (spanN D) (fun X => mangoldt - sModel D X (E X)) := by
  obtain ⟨a,C,ha,hC,hh⟩ := h
  intro A
  filter_upwards [log_exp_growth ha hC A,log_eventually 1,eventually_ge_atTop 1,hh]
    with X hct hl hx hleng
  have hmono := Real.log_le_log (show (0:ℝ)<X by positivity) (Nat.cast_le.mpr (span_le hD X))
  have hL : 0 < Real.log X := by linarith
  apply moment_of_interval
  · refine hleng.trans ?_
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
    exact hct.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow hL.le hmono ha.le))
  · exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hl) |>.trans (by norm_num)

theorem character_saving (hD : 1 ≤ D) (he : Admissible D E)
    (hs : SiegelLower) (h : CharacterPower D r E) :
    RapidPaper r (spanN D) (fun X => sModel D X (E X) - openModel D X) := by
  obtain ⟨a,C,ha,hC,hh⟩ := h
  obtain ⟨c,hc,hec⟩ := he
  intro A
  filter_upwards [exceptional_saving hs hc ha hC A,hec,hh,log_eventually 1]
    with X hg hz hq hl
  cases hE : E X with
  | none =>
     rw [sModel,sub_self,zero_interval]
     positivity
  | some z =>
     apply moment_of_interval ((hq z hE).trans (hg _ (span_le hD X) z (hz z hE)))
     exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hl)).trans (by norm_num)

/-- Conditional only on the displayed upstream results, no profile
estimate, comparison assumption, or chosen-prime oracle for the original task. -/
theorem gs44 (hD : 1 ≤ D) (he : Admissible D E)
    (hs : SiegelLower) (hl : Leng D r E) (ht : CharacterPower D r E) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, profileMoment D X r
      (positive (fun z => theta z - model (upper (2*D*X)) z)) ≤ 1/(Real.log X)^A := by
  suffices h : RapidPaper r (spanN D) (fun X => mangoldt - openModel D X) from
    (leng_to_original_iff D r hD).mp h A
  refine (rapid_paper D r hD _).mp ?_
  have h1 := (rapid_paper D r hD _).mpr (leng_saving hD hl)
  have h2 := (rapid_paper D r hD _).mpr (character_saving hD he hs ht)
  convert h1.add h2 using 1
  funext X z
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

end ReciprocalSums.Diophantine.PrimeProfile
