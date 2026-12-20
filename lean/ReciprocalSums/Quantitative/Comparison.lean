import ReciprocalSums.NumberFields.Compare
/- Generalization of CrossCompare.lean to arbitrary row count. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.CrossKai
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {κ : ℕ}
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin κ → Plane} {d : Fin κ → ℕ}
variable {u v : Fin κ → ℤ → ℝ}

/-! Arbitrarily many genuinely different linear forms, all evaluated on the very same ideal target.
The Type I/II estimate is invoked with κ−1 companions. -/

def rowEntries (e : ZBasis (𝓞 E)) (r : Fin κ → Plane) (α : 𝓞 E) (i : Fin κ) :=
  dot (r i) (coord e α)

def rowProduct (e : ZBasis (𝓞 E)) (r : Fin κ → Plane)
    (f : Fin κ → ℤ → ℝ) (α : 𝓞 E) : ℂ :=
  ↑(∏ i, f i (rowEntries e r α i))
def rowTerm (u v : Fin κ → ℝ) (i : Fin κ) : ℝ :=
  (u i-v i) * ∏ j : Fin κ, if j < i then u j else if i < j then v j else 1

theorem row_telescope (u v : Fin κ → ℝ) :
    (∏ i, u i) = (∏ i, v i) + ∑ i, rowTerm u v i := by
  let F (n : ℕ) := ∏ j : Fin κ, if j.val < n then u j else v j
  have h (i : Fin κ) : rowTerm u v i = F (i.val+1) - F i.val := by
    let f (j : Fin κ) := if j < i then u j else if i < j then v j else 1
    have hi : f i = 1 := by simp [f]
    have hu (j : Fin κ) (hj : j ∈ univ.erase i) :
        (if j.val < i.val+1 then u j else v j) = f j := by
      have hji := ne_of_mem_erase hj
      unfold f
      split_ifs <;> first | rfl | omega
    have hv (j : Fin κ) (hj : j ∈ univ.erase i) :
        (if j.val < i.val then u j else v j) = f j := by
      have hji := ne_of_mem_erase hj
      unfold f
      split_ifs <;> first | rfl | omega
    change (u i-v i) * (∏ j, f j) = _ - _
    unfold F
    rw [← prod_erase_mul _ f (mem_univ i),
        ← prod_erase_mul _ (fun j : Fin κ => if j.val < i.val+1 then u j else v j) (mem_univ i),
        ← prod_erase_mul _ (fun j : Fin κ => if j.val < i.val then u j else v j) (mem_univ i),
        prod_congr rfl hu,prod_congr rfl hv,hi,ite_eq_left (Nat.lt_succ_self _),
        ite_eq_right (lt_irrefl _)]
    ring
  have hsum : (∑ i, rowTerm u v i) = F κ - F 0 := by
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun n => F (n+1) - F n),sum_range_sub]
  rw [hsum]
  simp [F]

/-- All mixed companions in the i-th telescoping summand. -/
def companionRows (r : Fin κ → Plane) (i : Fin κ) : List Plane :=
  ((univ.erase i).toList.map r)

def rowAssignment (r : Fin κ → Plane) (u v : Fin κ → ℤ → ℝ)
    (i : Fin κ) (p : Plane) (n : ℤ) : ℂ :=
  let _ : Nonempty (Fin κ) := ⟨i⟩
  let j := Function.invFun r p
  ↑(if j < i then u j n else v j n)

def rowDifference (u v : Fin κ → ℤ → ℝ) (i : Fin κ) (n : ℤ) : ℂ :=
  ↑(u i n - v i n)

def rowDefect (e : ZBasis (𝓞 E)) (r : Fin κ → Plane) (u v : Fin κ → ℤ → ℝ)
    (i : Fin κ) : 𝓞 E → ℂ :=
  formWeight e (r i) (companionRows r i) (rowAssignment r u v i) (rowDifference u v i)

theorem rowAssignment_apply (hr : Function.Injective r) (i j : Fin κ) (n : ℤ) :
    rowAssignment r u v i (r j) n = ↑(if j < i then u j n else v j n) := by
  let _ : Nonempty (Fin κ) := ⟨i⟩
  simp [rowAssignment,Function.leftInverse_invFun hr j]

theorem rowDefect_eq (hr : Function.Injective r) (i : Fin κ) (α : 𝓞 E) :
    rowDefect e r u v i α =
    ↑(rowTerm (fun j => u j (rowEntries e r α j)) (fun j => v j (rowEntries e r α j)) i) := by
  let h (j : Fin κ) := if j < i then u j (rowEntries e r α j)
    else if i < j then v j (rowEntries e r α j) else 1
  have he : evalWeights (companionRows r i) (rowAssignment r u v i) (coord e α) =
      ↑(∏ j, h j) := by
    unfold evalWeights companionRows
    rw [List.map_map,Finset.prod_map_toList,Complex.ofReal_prod,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hh : h i = 1 := by simp [h]
    rw [hh,Complex.ofReal_one,mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Function.comp_apply,rowAssignment_apply hr,rowEntries,h]
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hl|hl
    · rw [ite_eq_left hl,ite_eq_left hl]
    · rw [ite_eq_right hl.not_gt,ite_eq_right hl.not_gt,ite_eq_left hl]
  rw [rowDefect,formWeight,he,mul_comm]
  simp only [rowTerm,rowDifference,rowEntries,h,Complex.ofReal_mul]

theorem rowProduct_telescope (hr : Function.Injective r) (α : 𝓞 E) :
    rowProduct e r u α = rowProduct e r v α + ∑ i : Fin κ, rowDefect e r u v i α := by
  unfold rowProduct
  simp_rw [rowDefect_eq hr]
  rw [← Complex.ofReal_sum,← Complex.ofReal_add]
  exact congrArg Complex.ofReal
    (row_telescope (fun j => u j (rowEntries e r α j)) (fun j => v j (rowEntries e r α j)))

def weightedTotal (M z : ℕ) (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)) (F : 𝓞 E → ℂ) :=
  target M z (targetWeight S F c)

theorem weightedTotal_telescope (hr : Function.Injective r) :
    weightedTotal M z S c (rowProduct e r u) =
    weightedTotal M z S c (rowProduct e r v) + ∑ i : Fin κ, weightedTotal M z S c (rowDefect e r u v i) := by
  unfold weightedTotal target targetWeight
  rw [Finset.sum_comm (s:=univ) (t:=ReciprocalSums.Buchstab.box _ M),← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.sum_mul,← add_mul,Finset.sum_comm (s:=univ),← Finset.sum_add_distrib]
  exact congrArg (fun a => a * ReciprocalSums.Buchstab.mainWeight z I)
    (Finset.sum_congr rfl (fun α _ => rowProduct_telescope hr α))

/-- Exact same-region prerequisites for all replacements.
    Only separate one-dimensional moment inequalities are analytic inputs. -/
structure RowControl (e : ZBasis (𝓞 E)) (c : Ideal (𝓞 E)) (S : Finset (𝓞 E))
    (r : Fin κ → Plane) (u v : Fin κ → ℤ → ℝ) (D X q P : ℕ) : Prop where
  sep : ∀ i j, i ≠ j → det (r i) (r j) ≠ 0
  heightRow : ∀ i, height (r i) ≤ D
  boundU : ∀ i n, |u i n| ≤ 1
  boundV : ∀ i n, |v i n| ≤ 1
  boundUV : ∀ i n, |u i n - v i n| ≤ 1
  heightS : ∀ α ∈ S, height (coord e α) ≤ X
  support : ∀ α : 𝓞 E, (∀ i, u i (rowEntries e r α i) ≠ 0 ∨
    v i (rowEntries e r α i) ≠ 0) → α ∈ S
  large : ∀ α ∈ S, Ideal.absNorm c * X ≤ Ideal.absNorm (gen α)
  small : ∀ i, profileMoment D X (1+(κ-1+1)) (rowDifference u v i) ≤ 1/(Real.log X)^P
  high : ∀ i, profileMoment D X (responseIndex (κ-1) q) (rowDifference u v i) ≤ 1/(Real.log X)^P

theorem RowControl.inj (h : RowControl e c S r u v D X q P) :
    Function.Injective r := by
  intro i j hij
  by_contra hne
  apply h.sep i j hne
  rw [hij]
  simp [det,mul_comm]

theorem RowControl.nonzero (h : RowControl e c S r u v D X q P) (i : Fin κ) :
    2 ≤ κ → r i ≠ 0 := by
  intro hκ
  intro hz
  have : Nontrivial (Fin κ) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨j,hj⟩ := exists_ne i
  apply h.sep i j hj.symm
  rw [hz]
  simp [det]

theorem RowControl.support_defect (h : RowControl e c S r u v D X q P)
    (i : Fin κ) (α : 𝓞 E) (hα : rowDefect e r u v i α ≠ 0) : α ∈ S := by
  apply h.support
  intro j
  by_contra! hz
  apply hα
  rw [rowDefect_eq h.inj]
  unfold rowTerm
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by exact (ite_eq_left hj).trans hz.1)]
    simp
  · simp [hz.1,hz.2]
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [ite_eq_right hj.not_gt,ite_eq_left hj]; exact hz.2)]
    simp

theorem RowControl.boundAssign (h : RowControl e c S r u v D X q P)
    (i : Fin κ) (p : Plane) : OneBound (rowAssignment r u v i p) := by
  intro n
  rw [rowAssignment]
  rw [Complex.norm_real,Real.norm_eq_abs]
  split
  · exact h.boundU _ _
  · exact h.boundV _ _

theorem RowControl.boundChange (h : RowControl e c S r u v D X q P)
    (i : Fin κ) : OneBound (rowDifference u v i) := by
  intro n
  rw [rowDifference,Complex.norm_real,Real.norm_eq_abs]
  exact h.boundUV _ _

theorem RowControl.largeIdeal (h : RowControl e c S r u v D X q P)
    (hc : c ≠ 0) (α : 𝓞 E) (hα : α ∈ S) (I : Ideal (𝓞 E)) (heq : gen α = c * I) :
    X ≤ Ideal.absNorm I := by
  have hle := h.large α hα
  rw [heq,map_mul] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.pos_of_ne_zero (fun hz => hc (Ideal.absNorm_eq_zero_iff.mp hz)))

/-- The original Type I/II theorem is *invoked*, not postulated.
    In particular z is chosen before S,c and before any of the κ rows,
    so the telescoping identity on the same target really applies. -/
theorem uniform_comparison (e : ZBasis (𝓞 E)) (hE : Module.finrank ℚ E = 2)
    (hκ : 2 ≤ κ) (D T J : ℕ) (hq : 7 ≤ q) :
    ∃ P : ℕ, ∀ᶠ X : ℕ in atTop, ∃ z : ℕ, 1 < z ∧ z ≤ X ∧ X^(q-2) < z^q ∧
      ∀ (S : Finset (𝓞 E)) (c : Ideal (𝓞 E)), c ≠ 0 → Ideal.absNorm c ≤ T →
      ∀ (r : Fin κ → Plane) (u v : Fin κ → ℤ → ℝ), RowControl e c S r u v D X q P →
      (weightedTotal (normCut e X) z S c (rowProduct e r v)).re - (κ : ℝ) * ((X:ℝ)^2 / (Real.log X)^J)
        ≤ (weightedTotal (normCut e X) z S c (rowProduct e r u)).re := by
  obtain ⟨P,hP⟩ := comparison_saving e hE D T (κ-1) J hq
  refine ⟨P,?_⟩
  filter_upwards [hP] with X h
  obtain ⟨z,h1,h2,h3,hsave⟩ := h
  refine ⟨z,h1,h2,h3,?_⟩
  intro S c hc hT r u v hctrl
  let δ i := weightedTotal (normCut e X) z S c (rowDefect e r u v i)
  have hineq (i : Fin κ) : -((X:ℝ)^2 / (Real.log X)^J) ≤ (δ i).re := by
    have hb : (companionRows r i).length = κ-1 := by
      simp [companionRows,Finset.card_erase_of_mem]
    have hm (p : Plane) (hp : p ∈ companionRows r i) : det (r i) p ≠ 0 ∧ height p ≤ D := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
      exact ⟨hctrl.sep i j (Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)).symm,
        hctrl.heightRow _⟩
    have hp (p : Plane) (h : p ∈ r i :: companionRows r i) : height p ≤ D := by
      rcases List.mem_cons.mp h with rfl|hh
      · exact hctrl.heightRow i
      · exact (hm p hh).2
    have ht : ‖δ i‖ ≤ (X:ℝ)^2 / (Real.log X)^J :=
      hsave S c hc hT (r i) (companionRows r i) hb (hctrl.nonzero i hκ)
        (fun p hp => (hm p hp).1) hp (rowAssignment r u v i)
        (fun p _ => hctrl.boundAssign i p) (rowDifference u v i)
        (hctrl.boundChange i) hctrl.heightS (hctrl.support_defect i)
        (fun α hα _ => hctrl.large α hα) (hctrl.small i) (hctrl.high i)
    exact (neg_le_neg ht).trans (neg_le.mp (by
      simpa using (Complex.re_le_norm (-(δ i)))))
  rw [weightedTotal_telescope (u:=u) (v:=v) hctrl.inj,Complex.add_re,Complex.re_sum]
  have htot := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hineq i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_neg] at htot
  rw [sub_eq_add_neg]
  exact add_le_add le_rfl htot

end ReciprocalSums.CrossKai
