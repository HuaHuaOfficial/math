import ReciprocalSums.NumberFields.Chart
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

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

/-! No auxiliary height or norm-window condition is needed: one dilation of
    the whole compact strict rectangle works at all sufficiently large scales. -/

theorem strict_min (ht : Strict K t η) :
    ∃ m : ℝ, 0 < m ∧ ∀ x y : ℝ, Inside t η x y → m ≤ RF K x y := by
  have hη : (0:ℝ)<η := by exact_mod_cast ht.1
  let r := Set.Icc ((t:ℝ)-η) ((t:ℝ)+(η:ℝ)) ×ˢ Set.Icc (1-(η:ℝ)) (1+η:ℝ)
  have hr (x y : ℝ) : (x,y) ∈ r ↔ Inside t η x y := by
    simp only [r,Set.mem_prod,Set.mem_Icc,Inside,abs_le]
    constructor <;> rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,
      ⟨by linarith,by linarith⟩⟩
  have hc : IsCompact r := isCompact_Icc.prod isCompact_Icc
  have hn : r.Nonempty := ⟨(t,1),(hr _ _).mpr (by simp [Inside,hη.le])⟩
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hn
    (show ContinuousOn (fun z : ℝ × ℝ => RF K z.1 z.2) r from
      (show Continuous fun z : ℝ × ℝ => RF K z.1 z.2 by unfold RF; fun_prop).continuousOn)
  exact ⟨RF K z.1 z.2,(ht.2 _ _ ((hr z.1 z.2).mp hz)).2.2.2,
    fun x y h => hm ((hr _ _).mpr h)⟩

def frame (K : ℕ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) : ℕ :=
  K*height (coord e 1) + height (coord e β) + 1

def dilation (K : ℕ) (η : ℚ) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :=
  (frame K e β:ℝ)*(1+(η:ℝ))

theorem dilation_pos (ht : Strict K t η) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :
    0 < dilation K η e β := by
  have hη := ht.1
  unfold dilation frame
  positivity

theorem frame_bound (hl : x ≤ K*y) (e : ZBasis (𝓞 E)) (β : 𝓞 E) :
    height (coord e (lift β (x,y))) ≤ frame K e β * y := by
  rw [lift,coord_add,coord_smul,coord_smul]
  have hab (u v : ℤ) (hu : u.natAbs ≤ height (coord e 1))
      (hv : v.natAbs ≤ height (coord e β)) :
      ((x:ℤ)*u+(y:ℤ)*v).natAbs ≤ frame K e β * y := by
    unfold frame
    apply (Int.natAbs_add_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (Nat.add_le_add (Nat.mul_le_mul hl hu) (Nat.mul_le_mul_left y hv)).trans
      (by nlinarith)
  exact max_le (hab _ _ (le_max_left _ _) (le_max_left _ _))
    (hab _ _ (le_max_right _ _) (le_max_right _ _))

theorem whole_scale (ht : Strict K t η) (ho : 0 < orient e β) (hβ : rootEq K β)
    (L C a b : ℕ) :
    ∀ᶠ X : ℕ in atTop, let H := (X:ℝ)/dilation K η e β
      0<H ∧ ∀ α ∈ region β L C a b t η H,
        height (coord e α) ≤ X ∧ C*X ≤ Ideal.absNorm (gen α) := by
  obtain ⟨m,hm,hmin⟩ := strict_min ht
  have hd := dilation_pos ht e β
  let d := dilation K η e β
  have hd' : 0 < d := hd
  obtain ⟨X₀,hX₀⟩ := exists_nat_gt (C*(d:ℝ)^2/m)
  filter_upwards [eventually_ge_atTop X₀, eventually_gt_atTop 0] with X hh hX
  have he : (0:ℝ)<X := by exact_mod_cast hX
  let H := (X:ℝ)/d
  have hH : 0 < H := div_pos he hd'
  refine ⟨hH,?_⟩
  intro α hα
  obtain ⟨⟨x,y⟩,hi,rfl⟩ := mem_image.mp hα
  obtain ⟨-,-,hv,hf⟩ := ReciprocalSums.Lattice.box_positive ht hH hi
  have hi' := ((ReciprocalSums.Count.mem_box hH).mp hi).2.2
  constructor
  · apply (frame_bound hv.le e β).trans
    have hyn : (y:ℝ)/H ≤ 1+η := by linarith [(abs_le.mp hi'.2).2]
    have hly : (frame K e β:ℝ)*y ≤ X := by
      calc
        _ ≤ (frame K e β:ℝ) * ((1+(η:ℝ))*H) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mp hyn) (by positivity)
        _ = X := by
          rw [← mul_assoc]
          exact mul_div_cancel₀ _ hd'.ne'
    exact_mod_cast hly
  · rw [lift_gen ho hβ]
    have hlow := hmin _ _ hi'
    have hb : (C:ℝ)*X ≤ m*H^2 := by
      have hh' : (C:ℝ)*d^2/m ≤ X := hX₀.le.trans (by exact_mod_cast hh)
      have he' := (div_le_iff₀ hm).mp hh'
      unfold H
      field_simp
      nlinarith
    have hn : (C:ℝ)*X ≤ (F K x y:ℝ) := by
      apply hb.trans
      apply (mul_le_mul_of_nonneg_right hlow (sq_nonneg _)).trans
      unfold RF F
      push_cast
      field_simp
      linarith
    have hi'' : ((C*X:ℕ):ℤ) ≤ F K x y := by exact_mod_cast hn
    omega

end ReciprocalSums.PrimesInNumberFields
