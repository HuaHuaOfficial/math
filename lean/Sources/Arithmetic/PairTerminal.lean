import AstraScaledBudget
import AstraGPRestriction

/-! Uniform Gowers control after normalization by the ambient scale R.
There is no lower bound on the cardinality of the retained support. -/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP

variable {ι : Type} {K : Type*} [Field K] [NumberField K]
variable {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
  {q : ι → Ideal (𝓞 K)} {J L d A : ℕ}
variable {P : ℕ} [NeZero P] {R : ℝ}

theorem scaled_count (s : ℕ) {T : Finset (ι × ι)}
    (ht : T.Nonempty) (hR : 0 < R) (hu : (U.card:ℝ) ≤ R) {D : ℝ} (hD : 0 ≤ D) :
    proportion T R * ((s:ℝ) * (U.card * D) / T.card) ≤ s * D / R := by
  have h0 : (T.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
  unfold proportion
  rw [div_mul_div_comm,mul_comm (R^2),mul_div_mul_left _ _ h0,sq]
  rw [div_le_div_iff₀ (by positivity) hR]
  have hs := mul_le_mul_of_nonneg_left hu (show 0 ≤ s * D * R by positivity)
  nlinarith only [hs]

theorem Geometry.mixed_terminal (g : Geometry U a B q J L d)
    (H k A : ℕ) (hP : 2 * (2*J^2*(2*H)) < P)
    (hR : 0 < R) (hu : (U.card:ℝ) ≤ R)
    {M : ℝ} (hM : 0 < M) (f : ZMod P → ℂ) (hf : OneBound f) :
    (proportion (goodPairs U a B A) R *
      (𝔼 z ∈ goodPairs U a B A, mixedPair H a B f z))^(2^(finalDepth k (2*B.length+1))) ≤
      terminal (2*B.length+1) H (2*J^2*(2*H)) k
        (((2*B.length+1:ℕ):ℝ) * detFactor A L d / R) M f := by
  let T := goodPairs U a B A
  let s := 2*B.length+1
  by_cases ht : T.Nonempty
  · have hs : ∀ i, (evalList T (detList a B) i).length = s := by
      intro i
      rw [evalList,List.length_map,detList_length]
    have hD := det_factor_nonneg A L d
    have h0 : 0 ≤ (s:ℝ)*((U.card:ℝ)*detFactor A L d)/T.card := by positivity
    have h := slopes_to_gowers (sample T ht) (evalList T (detList a B)) k hs
      (g.valid A H) hP h0 (fun _ hr => g.freq ht hr) hM f hf
    have he :
        (sample T ht).avg (fun i => mixed (short H) 1 ((evalList T (detList a B) i).map
          (dir P)) f) = (𝔼 z ∈ T, mixedPair H a B f z) :=
      sample_avg T ht (mixedPair H a B f)
    rw [he] at h
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (proportion_nonneg _ _) _)).trans ?_
    exact terminal_scale (show 0 < s by unfold s; omega) _ _ _ hM h0
      (proportion_nonneg _ _) (proportion_le (good_sub _ _ _ _) hR hu)
      (scaled_count s ht hR hu hD) f
  · have he : goodPairs U a B A = ∅ := not_nonempty_iff_eq_empty.mp ht
    rw [he,proportion,card_empty,Nat.cast_zero,zero_div,zero_mul,zero_pow (by positivity)]
    exact terminal_nonneg _ _ _ _ _ hM f

end AstraMean.GP
#check AstraMean.GP.Geometry.mixed_terminal
#print axioms AstraMean.GP.scaled_count
#print axioms AstraMean.GP.Geometry.mixed_terminal
