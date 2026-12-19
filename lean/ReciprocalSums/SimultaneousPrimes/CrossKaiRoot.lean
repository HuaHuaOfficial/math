import ReciprocalSums.SimultaneousPrimes.CrossForms
import ReciprocalSums.NumberFields.Order

/-! The arbitrary real quadratic used below. The discriminant need not be
fundamental, and neither the order nor the lifted lattice has to be maximal. -/
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset Filter
open ReciprocalSums.CrossPrime ReciprocalSums.PrimesInNumberFields
noncomputable section
namespace ReciprocalSums.CrossKai
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
variable {k : ℕ} {F : Forms k} {D : Frame k}
variable {E : Type} [Field E] [NumberField E]
variable {e : ZBasis (𝓞 E)}

open Polynomial

theorem nonsplit (h : Nondegenerate F) {x : ℚ} (hx : x^2 = (disc F : ℚ)) : False := by
  have he := ReciprocalSums.Diophantine.FiveTerm.int_of_rat_sq x (disc F) hx
  have hq : (disc F : ℚ) = (x.num:ℚ)^2 := by rw [he,hx]
  exact h.nonsquare ⟨x.num,by exact_mod_cast hq⟩

def rad (s : ℤ) : Polynomial ℚ := X^2 + C (-(s : ℚ))

theorem rad_monic (s : ℤ) : (rad s).Monic := by
  unfold rad
  apply monic_X_pow_add
  exact lt_of_le_of_lt (degree_le_of_natDegree_le (n:=0) (by simp)) (by norm_num)

theorem rad_degree (s : ℤ) : (rad s).natDegree = 2 := by
  unfold rad
  rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]

theorem rad_irr (h : Nondegenerate F) : Irreducible (rad (disc F)) := by
  by_contra hb
  obtain ⟨c,d,hcd,hcs⟩ :=
    ((rad_monic _).not_irreducible_iff_exists_add_mul_eq_coeff (rad_degree _)).1 hb
  have hc0 : (rad (disc F)).coeff 0 = -(disc F : ℚ) := by
    simp only [rad, coeff_add, coeff_X_pow, coeff_C]
    norm_num
  have hc1 : (rad (disc F)).coeff 1 = 0 := by
    simp only [rad, coeff_add, coeff_X_pow, coeff_C]
    norm_num
  rw [hc0] at hcd
  rw [hc1] at hcs
  apply nonsplit h (x:=c)
  nlinarith [congrArg (fun x : ℚ => c*x) hcs]

variable {β : 𝓞 E}

theorem no_relation (h : Nondegenerate F) (hβ : β^2 = (disc F : 𝓞 E))
    {m n : ℤ} (hm : m ≠ 0) (he : m • β = n • (1:𝓞 E)) : False := by
  have hme : (m:𝓞 E)*β = n := by simpa only [zsmul_eq_mul,mul_one] using he
  have eqi : (n:𝓞 E)^2 = (m:𝓞 E)^2*(disc F:𝓞 E) := by rw [← hme,mul_pow,hβ]
  have eqz : n^2 = m^2 * disc F := by exact_mod_cast eqi
  have eq : (n:ℚ)^2 = (m:ℚ)^2 * (disc F:ℚ) := by exact_mod_cast eqz
  apply nonsplit h (x:=(n:ℚ)/m)
  rw [div_pow,eq,mul_comm]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hm))

theorem not_flat (e : ZBasis (𝓞 E)) (hr : Nondegenerate F)
    (hβ : β^2 = (disc F:𝓞 E)) : orient e β ≠ 0 := by
  intro hd
  unfold orient det at hd
  by_cases h : (coord e 1).1 = 0
  · have he : (coord e 1).2 ≠ 0 := by
      intro hz
      have h0 : coord e 1 = coord e 0 := by rw [coord_zero]; exact Prod.ext h hz
      exact one_ne_zero (coord_injective e h0)
    apply no_relation hr hβ (n:=(coord e β).2) he
    apply coord_injective e
    rw [coord_smul,coord_smul]
    exact Prod.ext (show (coord e 1).2*(coord e β).1 =
      (coord e β).2*(coord e 1).1 by linear_combination -hd)
      (mul_comm _ _)
  · apply no_relation hr hβ (n:=(coord e β).1) h
    apply coord_injective e
    rw [coord_smul,coord_smul]
    exact Prod.ext (mul_comm _ _) (show (coord e 1).1*(coord e β).2 =
      (coord e β).1*(coord e 1).2 by linear_combination hd)

theorem oriented (e : ZBasis (𝓞 E)) (hr : Nondegenerate F)
    (hβ : β^2 = (disc F:𝓞 E)) :
    ∃ γ : 𝓞 E, γ^2 = (disc F : 𝓞 E) ∧ 0 < orient e γ := by
  rcases lt_or_gt_of_ne (not_flat e hr hβ) with h|h
  · refine ⟨(-1:ℤ) • β, ?_, ?_⟩
    · simpa using hβ
    · rw [orient,coord_smul]
      simp only [det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      unfold orient det at h
      linarith
  · exact ⟨_,hβ,h⟩

theorem radical (h : Nondegenerate F) :
    ∃ (E : Type) (_e : Field E) (_n : NumberField E) (e : ZBasis (𝓞 E)),
      Module.finrank ℚ E = 2 ∧ ∃ β : 𝓞 E, β^2=(disc F:𝓞 E) ∧ 0 < orient e β := by
  let Q := rad (disc F)
  let _inst : Fact (Irreducible Q) := ⟨rad_irr h⟩
  let L := AdjoinRoot Q
  have hL : Module.finrank ℚ L = 2 := by
    change Module.finrank ℚ (Polynomial ℚ ⧸ Ideal.span {rad (disc F)}) = 2
    rw [finrank_quotient_span_eq_natDegree, rad_degree]
  let e : ZBasis (𝓞 L) := ringBasis hL
  refine ⟨L,inferInstance,inferInstance,e,hL,?_⟩
  have hb : (AdjoinRoot.root Q)^2 = (disc F:L) := by
    have he := AdjoinRoot.eval₂_root Q
    change eval₂ (AdjoinRoot.of Q) (AdjoinRoot.root Q) (rad (disc F)) = 0 at he
    rw [rad,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_neg,map_intCast] at he
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact he)
  have hi : IsIntegral ℤ (AdjoinRoot.root Q) := by
    refine ⟨X^2+C (-(disc F)),monic_X_pow_add (lt_of_le_of_lt
      (degree_le_of_natDegree_le (n:=0) (by simp)) (by norm_num)),?_⟩
    rw [eval₂_add,eval₂_pow,eval₂_X,eval₂_C,map_neg, hb]
    simp
  let γ : 𝓞 L := ⟨AdjoinRoot.root Q,hi⟩
  apply oriented e h (β:=γ)
  apply NumberField.RingOfIntegers.ext
  push_cast
  exact hb

theorem radical_norm (hβ : β^2 = (disc F:𝓞 E)) (ho : 0 < orient e β) (x y : ℤ) :
    Algebra.norm ℤ (x • (1:𝓞 E) + y • β) = x^2 - disc F * y^2 := by
  have hu : (x • (1:𝓞 E) + y • β) * β =
      (disc F * y) • (1:𝓞 E) + x • β := by
    simp only [zsmul_eq_mul,mul_one,Int.cast_mul]
    linear_combination (y:𝓞 E)*hβ
  have hd := det_product e (x • (1:𝓞 E) + y • β) 1 β
  rw [mul_one,hu] at hd
  apply mul_right_cancel₀ ho.ne'
  rw [orient,← hd]
  simp only [coord_add,coord_smul,det,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul]
  ring

structure NormPlane (F : Forms k) (e : ZBasis (𝓞 E)) where
  u : 𝓞 E
  v : 𝓞 E
  charge : ℕ
  pos : 0 < charge
  signed : 0 < det (coord e u) (coord e v)
  norm_law : ∀ x y : ℤ,
    Algebra.norm ℤ (x • u + y • v) = -(charge:ℤ)*V F x y none

theorem norm_plane (h : Nondegenerate F) (hβ : β^2=(disc F:𝓞 E))
    (ho : 0 < orient e β) : Nonempty (NormPlane F e) := by
  have ha : F.a ≠ 0 := by
    intro hf
    exact h.nonsquare ⟨F.b,by simp [disc,hf]⟩
  obtain ⟨κ,hκ⟩ : ∃ κ : 𝓞 E, F.a * Algebra.norm ℤ κ < 0 := by
    rcases lt_or_gt_of_ne ha with hneg|hpos
    · exact ⟨1,by simpa using hneg⟩
    · have ht : Algebra.norm ℤ β = -disc F := by
        simpa using radical_norm hβ ho 0 1
      exact ⟨β,by rw [ht];exact mul_neg_of_pos_of_neg hpos (neg_lt_zero.mpr h.positive)⟩
  let u₀ := (2*F.a) • (1:𝓞 E)
  let v₀ := F.b • (1:𝓞 E) + (-1:ℤ) • β
  let t := -(4 * (F.a * Algebra.norm ℤ κ))
  have ht : 0 < t := by unfold t;omega
  refine ⟨⟨κ*u₀,κ*v₀,t.toNat,by omega,?_,?_⟩⟩
  · rw [det_product]
    have hd : det (coord e u₀) (coord e v₀) = -(2*F.a)*orient e β := by
      simp only [u₀,v₀,coord_add,coord_smul,det,orient,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      ring
    rw [hd,show Algebra.norm ℤ κ * (-(2*F.a)*orient e β) =
      (-(2*(F.a*Algebra.norm ℤ κ)))*orient e β by ring]
    exact mul_pos (by omega) ho
  · intro x y
    have he : x • (κ*u₀) + y • (κ*v₀) =
        κ * ((2*F.a*x+F.b*y) • (1:𝓞 E) + (-y) • β) := by
      simp only [u₀,v₀,zsmul_eq_mul,Int.cast_mul,Int.cast_add,Int.cast_neg,
        Int.cast_one,Int.cast_ofNat,mul_one]
      ring
    rw [he,map_mul,radical_norm hβ ho,Int.toNat_of_nonneg ht.le]
    simp only [t,disc,V,Int.cast_id]
    ring

end ReciprocalSums.CrossKai
