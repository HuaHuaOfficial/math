import ReciprocalSums.NumberFields.Compare
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.CrossKai
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 6 → Plane} {d : Fin 6 → ℕ}
variable {u v : Fin 6 → ℤ → ℝ}

/-! Six genuinely different linear forms, all evaluated on the very same ideal target.
The Type I/II estimate is invoked with five companions. -/

def entries (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane) (α : 𝓞 E) (i : Fin 6) :=
  dot (r i) (coord e α)

def block (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane)
    (f : Fin 6 → ℤ → ℝ) (α : 𝓞 E) : ℂ :=
  ↑(∏ i, f i (entries e r α i))
def replaceTerm (u v : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  (u i-v i) * ∏ j : Fin 6, if j < i then u j else if i < j then v j else 1

theorem telescope (u v : Fin 6 → ℝ) :
    (∏ i, u i) = (∏ i, v i) + ∑ i, replaceTerm u v i := by
  simp [replaceTerm,Fin.prod_univ_six,Fin.sum_univ_six,
    show (0 : Fin 6) < 1 by decide,
    show (0 : Fin 6) < 2 by decide,
    show (0 : Fin 6) < 3 by decide,
    show (0 : Fin 6) < 4 by decide,
    show (0 : Fin 6) < 5 by decide,
    show ¬ (1 : Fin 6) < 0 by decide,
    show (1 : Fin 6) < 2 by decide,
    show (1 : Fin 6) < 3 by decide,
    show (1 : Fin 6) < 4 by decide,
    show (1 : Fin 6) < 5 by decide,
    show ¬ (2 : Fin 6) < 0 by decide,
    show ¬ (2 : Fin 6) < 1 by decide,
    show (2 : Fin 6) < 3 by decide,
    show (2 : Fin 6) < 4 by decide,
    show (2 : Fin 6) < 5 by decide,
    show ¬ (3 : Fin 6) < 0 by decide,
    show ¬ (3 : Fin 6) < 1 by decide,
    show ¬ (3 : Fin 6) < 2 by decide,
    show (3 : Fin 6) < 4 by decide,
    show (3 : Fin 6) < 5 by decide,
    show ¬ (4 : Fin 6) < 0 by decide,
    show ¬ (4 : Fin 6) < 1 by decide,
    show ¬ (4 : Fin 6) < 2 by decide,
    show ¬ (4 : Fin 6) < 3 by decide,
    show (4 : Fin 6) < 5 by decide,
    show ¬ (5 : Fin 6) < 0 by decide,
    show ¬ (5 : Fin 6) < 1 by decide,
    show ¬ (5 : Fin 6) < 2 by decide,
    show ¬ (5 : Fin 6) < 3 by decide,
    show ¬ (5 : Fin 6) < 4 by decide]
  ring

/-- All five mixed companions in the i-th telescoping summand. -/
def other (r : Fin 6 → Plane) (i : Fin 6) : List Plane :=
  ((univ.erase i).toList.map r)

def assign (r : Fin 6 → Plane) (u v : Fin 6 → ℤ → ℝ)
    (i : Fin 6) (p : Plane) (n : ℤ) : ℂ :=
  let j := Function.invFun r p
  ↑(if j < i then u j n else v j n)

def changeRow (u v : Fin 6 → ℤ → ℝ) (i : Fin 6) (n : ℤ) : ℂ :=
  ↑(u i n - v i n)

def defectBlock (e : ZBasis (𝓞 E)) (r : Fin 6 → Plane) (u v : Fin 6 → ℤ → ℝ)
    (i : Fin 6) : 𝓞 E → ℂ :=
  formWeight e (r i) (other r i) (assign r u v i) (changeRow u v i)

theorem assign_row (hr : Function.Injective r) (i j : Fin 6) (n : ℤ) :
    assign r u v i (r j) n = ↑(if j < i then u j n else v j n) := by
  simp [assign,Function.leftInverse_invFun hr j]

theorem defectBlock_eq (hr : Function.Injective r) (i : Fin 6) (α : 𝓞 E) :
    defectBlock e r u v i α =
    ↑(replaceTerm (fun j => u j (entries e r α j)) (fun j => v j (entries e r α j)) i) := by
  let h (j : Fin 6) := if j < i then u j (entries e r α j)
    else if i < j then v j (entries e r α j) else 1
  have he : evalWeights (other r i) (assign r u v i) (coord e α) =
      ↑(∏ j, h j) := by
    unfold evalWeights other
    rw [List.map_map,Finset.prod_map_toList,Complex.ofReal_prod,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hh : h i = 1 := by simp [h]
    rw [hh,Complex.ofReal_one,mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Function.comp_apply,assign_row hr,entries,h]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hl|hl
    · rw [ite_eq_left hl,ite_eq_left hl]
    · rw [ite_eq_right hl.not_gt,ite_eq_right hl.not_gt,ite_eq_left hl]
  rw [defectBlock,formWeight,he,mul_comm]
  simp only [replaceTerm,changeRow,entries,h,Complex.ofReal_mul]

theorem telescope_block (hr : Function.Injective r) (α : 𝓞 E) :
    block e r u α = block e r v α + ∑ i : Fin 6, defectBlock e r u v i α := by
  unfold block
  simp_rw [defectBlock_eq hr]
  rw [← Complex.ofReal_sum,← Complex.ofReal_add]
  exact congrArg Complex.ofReal
    (telescope (fun j => u j (entries e r α j)) (fun j => v j (entries e r α j)))

def total (M z : ℕ) (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (F : 𝓞 E → ℂ) :=
  target M z (targetWeight S F c)

theorem telescope_total (hr : Function.Injective r) :
    total M z S c (block e r u) =
    total M z S c (block e r v) + ∑ i : Fin 6, total M z S c (defectBlock e r u v i) := by
  unfold total target targetWeight
  rw [Finset.sum_comm (s:=univ) (t:=ReciprocalSums.Buchstab.box _ M),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.sum_mul,← add_mul,Finset.sum_comm (s:=univ),← Finset.sum_add_distrib]
  exact congrArg (fun a => a * ReciprocalSums.Buchstab.mainWeight z I)
    (Finset.sum_congr rfl (fun α _ => telescope_block hr α))

/-- Exact same-region prerequisites for all six replacements.
    Only separate one-dimensional moment inequalities are analytic inputs. -/
structure SixControl (e : ZBasis (𝓞 E)) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (r : Fin 6 → Plane) (u v : Fin 6 → ℤ → ℝ) (D X q P : ℕ) : Prop where
  sep : ∀ i j, i ≠ j → det (r i) (r j) ≠ 0
  heightRow : ∀ i, height (r i) ≤ D
  boundU : ∀ i n, |u i n| ≤ 1
  boundV : ∀ i n, |v i n| ≤ 1
  boundUV : ∀ i n, |u i n - v i n| ≤ 1
  heightS : ∀ α ∈ S, height (coord e α) ≤ X
  support : ∀ α : 𝓞 E, (∀ i, u i (entries e r α i) ≠ 0 ∨
    v i (entries e r α i) ≠ 0) → α ∈ S
  large : ∀ α ∈ S, Ideal.absNorm c * X ≤ Ideal.absNorm (gen α)
  small : ∀ i, profileMoment D X 7 (changeRow u v i) ≤ 1/(Real.log X)^P
  high : ∀ i, profileMoment D X (responseIndex 5 q) (changeRow u v i) ≤ 1/(Real.log X)^P

theorem SixControl.inj (h : SixControl e c S r u v D X q P) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  apply h.sep i j hne
  rw [hij]
  simp [det,mul_comm]

theorem SixControl.nonzero (h : SixControl e c S r u v D X q P) (i : Fin 6) :
    r i ≠ 0 := by
  intro hz
  obtain ⟨j,hj⟩ := exists_ne i
  apply h.sep i j hj.symm
  rw [hz]
  simp [det]

theorem SixControl.support_defect (h : SixControl e c S r u v D X q P)
    (i : Fin 6) (α : 𝓞 E) (hα : defectBlock e r u v i α ≠ 0) : α ∈ S := by
  apply h.support
  intro j
  by_contra! hz
  apply hα
  rw [defectBlock_eq h.inj]
  unfold replaceTerm
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by exact (ite_eq_left hj).trans hz.1)]
    simp
  · simp [hz.1,hz.2]
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hj.not_gt,ite_eq_left hj]; exact hz.2)]
    simp

theorem SixControl.boundAssign (h : SixControl e c S r u v D X q P)
    (i : Fin 6) (p : Plane) : OneBound (assign r u v i p) := by
  intro n
  rw [assign]
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · exact h.boundU _ _
  · exact h.boundV _ _

theorem SixControl.boundChange (h : SixControl e c S r u v D X q P)
    (i : Fin 6) : OneBound (changeRow u v i) := by
  intro n
  rw [changeRow,Complex.norm_real,Real.norm_eq_abs]
  exact h.boundUV _ _

theorem SixControl.largeIdeal (h : SixControl e c S r u v D X q P)
    (hc : c ≠ 0) (α : 𝓞 E) (hα : α ∈ S) (I : Ideal (𝓞 E)) (heq : gen α = c * I) :
    X ≤ Ideal.absNorm I := by
  have hle := h.large α hα
  rw [heq,map_mul] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero (fun hz => hc (Ideal.absNorm_eq_zero_iff.mp hz)))

/-- The original Type I/II theorem is *invoked*, not postulated.
    In particular z is chosen before S,c and before any of the six rows,
    so the telescoping identity on the same target really applies. -/
theorem common_comparison (e : ZBasis (𝓞 E)) (hE : Module.finrank ℚ E = 2)
    (D T J : ℕ) (hq : 7 ≤ q) :
    ∃ P : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < z ∧ z ≤ X ∧ X^(q-2) < z^q ∧
      ∀ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)), c ≠ 0 → Ideal.absNorm c ≤ T →
      ∀ (r : Fin 6 → Plane) (u v : Fin 6 → ℤ → ℝ), SixControl e c S r u v D X q P →
      (total (normCut e X) z S c (block e r v)).re - 6 * ((X:ℝ)^2 / (Real.log X)^J)
        ≤ (total (normCut e X) z S c (block e r u)).re := by
  obtain ⟨P,hP⟩ := comparison_saving e hE D T 5 J hq
  refine ⟨P,?_⟩
  filter_upwards [hP] with X h
  obtain ⟨z,h1,h2,h3,hsave⟩ := h
  refine ⟨z,h1,h2,h3,?_⟩
  intro S c hc hT r u v hctrl
  let δ i := total (normCut e X) z S c (defectBlock e r u v i)
  have hineq (i : Fin 6) : -((X:ℝ)^2 / (Real.log X)^J) ≤ (δ i).re := by
    have hb : (other r i).length = 5 := by
      simp [other,Finset.card_erase_of_mem]
    have hm (p : Plane) (hp : p ∈ other r i) : det (r i) p ≠ 0 ∧ height p ≤ D := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact ⟨hctrl.sep i j (Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)).symm,
        hctrl.heightRow _⟩
    have hp (p : Plane) (h : p ∈ r i :: other r i) : height p ≤ D := by
      rcases List.mem_cons.mp h with rfl|hh
      · exact hctrl.heightRow i
      · exact (hm p hh).2
    have ht : ‖δ i‖ ≤ (X:ℝ)^2 / (Real.log X)^J :=
      hsave S c hc hT (r i) (other r i) hb (hctrl.nonzero i)
        (fun p hp => (hm p hp).1) hp (assign r u v i)
        (fun p _ => hctrl.boundAssign i p) (changeRow u v i)
        (hctrl.boundChange i) hctrl.heightS (hctrl.support_defect i)
        (fun α hα _ => hctrl.large α hα) (hctrl.small i) (hctrl.high i)
    exact (neg_le_neg ht).trans (neg_le.mp (by
      simpa using (Complex.re_le_norm (-(δ i)))))
  rw [telescope_total (u:=u) (v:=v) hctrl.inj,Complex.add_re,Complex.re_sum]
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hineq i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,mul_neg] at htot
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl htot

end ReciprocalSums.CrossKai
