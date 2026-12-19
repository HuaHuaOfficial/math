import ReciprocalSums.Arithmetic.SmallLoss
import ReciprocalSums.Arithmetic.MaskExpression

/-! Finite Type I estimate for every small ideal row. -/
open Finset ReciprocalSums.Buchstab
open scoped Classical BigOperators
noncomputable section
namespace ReciprocalSums.MeanValues.Lattice
open GP

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
    (e : ZBasis R) {S : Finset R} {c a : Ideal R} {N X Z D : ℕ}

theorem finite_typeI (p : Plane) (B : List Plane) (hp : p ≠ 0)
    (hb : ∀ r ∈ B, det p r ≠ 0) (hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (hf : OneBound f)
    (hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    (h : Cutoff S (formWeight e p B w f) c N) (ha : a ≠ 0)
    (hX : 0 < X) (hz : D ≤ Z) (hq : Ideal.absNorm (c*a) ≤ Z)
    (g : Gap Z (2*X+1) Z 2) :
    (‖rowTotal N (targetWeight S (formWeight e p B w f) c) a‖ / (2*(X:ℝ)+1)^2)^
        (2^(2*(B.length+1)+2)) ≤
      smallConstant (B.length+1) * (Z:ℝ)^smallPower (B.length+1) *
        profileMoment D X (1+(B.length+1)) f +
      smallError (B.length+1) / Z := by
  let _ : NeZero (modulus Z (2*X+1)) := ⟨g.Ppos.ne'⟩
  have hp0 : 0 < height p := Nat.pos_of_ne_zero fun he => hp (by
    unfold height at he
    ext <;> simp <;> omega)
  have hpD := hD p (List.mem_cons_self ..)
  have hpZ := hpD.trans hz
  have hZ (r) (hr : r ∈ B) := (hD r (List.mem_cons_of_mem _ hr)).trans hz
  have hl : ∀ t ∈ rowLines B w, OneBound t.2 := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact hw r hr
  have hJ : ∀ t ∈ rowLines B w, height t.1 ≤ Z := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact hZ r hr
  have hdet : 2*Z^2*(2*stepWidth Z (2*X+1) Z) < modulus Z (2*X+1) :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt g.Xsmall
  have hd : ∀ t ∈ rowLines B w, det p t.1 ≠ 0 ∧
      (det p t.1).natAbs * (2*stepWidth Z (2*X+1) Z) < modulus Z (2*X+1) := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact ⟨hb r hr,(Nat.mul_le_mul_right _ (det_bound hpZ (hZ r hr))).trans_lt hdet⟩
  have hq' : height p * Ideal.absNorm (c*a) ≤ 2*Z^2 :=
    (Nat.mul_le_mul hpZ hq).trans (by rw [sq]; omega)
  rw [h.mask_row e p B w f hpD hz ha hS hs]
  have he := small_typeI (P := modulus Z (2*X+1)) (-(X:ℤ)) _ _ _ Z _ p hp0
    (hpZ.trans g.width.1) g.width.2
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpZ)).trans (modulus_bound _ _))
    (onCycle _ (clip (2*D*X) f)) (onCycle_bound _ (clip_bound _ hf))
    (rowLines B w) hl hJ hd (norm_pos (mul_ne_zero h.1 ha))
    ((Nat.mul_le_mul_right _ hq').trans_lt hdet) (idealMask e (c*a)) (idealMask_bound e (c*a))
  rw [show (rowLines B w).length = B.length by simp [rowLines],max_eq_left hq] at he
  refine he.trans (add_le_add ?_ ?_)
  · exact mul_le_mul (g.small_loss hp0 _) (mask_moment hX g.pos hz f _)
      (gowers_nonneg ..) (by unfold smallConstant projectionConstant; positivity)
  · unfold smallError
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (g.shift_bound _) (by positivity)

end ReciprocalSums.MeanValues.Lattice
