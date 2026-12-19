import ReciprocalSums.NumberFields.Control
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

variable {p M₀ j : ℕ}

/-- No assumption that 1,β form an integral basis. -/
def trLine (e : ZBasis (𝓞 E)) := row e (e 0) 0 + row e (e 1) 1

theorem trLine_eq (e : ZBasis (𝓞 E)) (x : 𝓞 E) :
    dot (trLine e) (coord e x) = (row e x 0).1 + (row e x 1).2 := by
  have hl := dot_row e (e 0) (coord e x) 0
  have hr := dot_row e (e 1) (coord e x) 1
  rw [elem_coord,mul_comm] at hl hr
  unfold trLine
  rw [show (row e x 0).1 = _ from hl.symm,show (row e x 1).2 = _ from hr.symm]
  unfold dot
  simp only [Prod.fst_add,Prod.snd_add]
  ring

theorem trLine_one (e : ZBasis (𝓞 E)) : dot (trLine e) (coord e 1) = 2 := by
  rw [trLine_eq]
  simp [row,one_add_one_eq_two]

theorem root_mul (hβ : rootEq K β) :
    β*β = ((15:ℤ)-K) • β - (K:ℤ) • (1:𝓞 E) := by
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast]
  unfold rootEq at hβ
  linear_combination hβ

theorem trLine_root (ho : 0 < orient e β) (hβ : rootEq K β) :
    dot (trLine e) (coord e β) = 15-(K:ℤ) := by
  have hv : det (coord e (β*1)) (coord e β) +
      det (coord e 1) (coord e (β*β)) =
      dot (trLine e) (coord e β)*orient e β := by
    rw [row_product e β 1,row_product e β β,trLine_eq]
    unfold det dot orient
    unfold det
    ring
  apply mul_right_cancel₀ ho.ne'
  rw [← hv,mul_one,root_mul hβ,coord_sub,coord_smul,coord_smul]
  simp only [det,orient,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem index_disc (ho : 0 < orient e β) (hβ : rootEq K β) :
    ReciprocalSums.Arithmetic.Local.discZ (K:ℤ) = det (trLine e) (act e β (trLine e)) * orient e β := by
  have hβt := trLine_root ho hβ
  have hbt := trLine_one e
  have hT : dot (trLine e) (coord e (β*β)) = (15-(K:ℤ))^2-2*K := by
    rw [root_mul hβ,coord_sub,coord_smul,coord_smul]
    simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold dot at hβt hbt
    linear_combination (15-(K:ℤ))*hβt - (K:ℤ)*hbt
  calc
    _ = dot (trLine e) (coord e 1)*dot (act e β (trLine e)) (coord e β)
        - dot (trLine e) (coord e β)*dot (act e β (trLine e)) (coord e 1) := by
      rw [act_dot,act_dot,mul_one,hβt,hbt,hT,ReciprocalSums.Arithmetic.Local.discZ]
      ring
    _ = _ := by unfold orient det dot; ring

theorem index_old (hl : RawLocal K N L A B C a b)
    (ho : 0 < orient e β) (hβ : rootEq K β) (hp : p.Prime)
    (hd : p ∣ (orient e β).natAbs) : p ∣ N := by
  by_contra h
  apply ReciprocalSums.Lattice.unramified hl hp h
  apply dvd_mul_of_dvd_right _ _
  rw [index_disc ho hβ]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hd) _

end ReciprocalSums.PrimesInNumberFields
