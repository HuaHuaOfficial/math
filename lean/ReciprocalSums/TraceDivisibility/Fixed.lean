import ReciprocalSums.TraceForms.Signed

/-! Square-class rigidity in the actual quadratic companion. Positive
rational nonsquares stay nonsquare; ramification at the companion prime
also detects arbitrary rational square classes of even valuation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer IntermediateField
open scoped Classical
variable {a d m ε : ℚ} {p K : ℕ} {χ : Quad ℚ}

lemma cut_square_cases (hd : Cuts d χ) (ha : a≠0)
    (h : IsSquare (fieldParam χ a)) : IsSquare a ∨ IsSquare (a/d) := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp h
  have he : r.val^2 = ι ℚ a := by
    change _ = (fieldParam χ a).val
    rw [hr]
    rfl
  have hn : r.val≠0 := by
    intro hz
    apply ha
    apply (ι ℚ).injective
    rw [←he,hz,map_zero]
    simp
  obtain ⟨ψ,hψ⟩ := cuts_exists ha
  have hk (σ : Γ ℚ) (hp : χ σ=1) : ψ σ=1 := by
    have hf := (mem_fixedField_iff (cutGroup χ) r.val).mp r.property σ hp
    rw [hψ.action he] at hf
    exact sign_inj (Ω ℚ) (mul_right_cancel₀ hn (hf.trans (by rw [sign_one,one_mul])))
  by_cases ht : ψ=1
  · left
    simpa using (hψ.eq_iff cuts_one).mp ht
  right
  apply (hψ.eq_iff hd).mp
  obtain ⟨τ,hτ⟩ : ∃ τ, ψ τ ≠ 1 := by
    by_contra! hh
    apply ht
    ext σ : 1
    exact hh σ
  have hc := (Int.units_eq_one_or (χ τ)).resolve_left (mt (hk τ) hτ)
  have hb := (Int.units_eq_one_or (ψ τ)).resolve_left hτ
  ext σ : 1
  rcases Int.units_eq_one_or (χ σ) with hσ|hσ
  · exact (hk σ hσ).trans hσ.symm
  have hh := hk (σ*τ) (by rw [map_mul,hσ,hc,neg_mul_neg,one_mul])
  rw [map_mul,hb,mul_neg_one,neg_eq_iff_eq_neg] at hh
  exact hh.trans hσ.symm

lemma cut_square_positive (hd : Cuts (-(p:ℚ)) χ) (hp : p.Prime) (ha : 0<a) :
    IsSquare (fieldParam χ a) ↔ IsSquare a := by
  constructor
  · intro h
    refine (cut_square_cases hd ha.ne' h).resolve_right ?_
    have hn : (0:ℚ)<p := by exact_mod_cast hp.pos
    exact fun hh => (div_neg_of_pos_of_neg ha (neg_neg_of_pos hn)).not_ge hh.nonneg
  intro h
  exact h.map (algebraMap ℚ (cutField χ))

lemma cut_square_even (hd : Cuts (-(p:ℚ)) χ) (hp : p.Prime) (ha : a≠0)
    (he : ReciprocalSums.Diophantine.Parity.E p a) : IsSquare (fieldParam χ a) ↔ IsSquare a := by
  constructor
  · intro h
    refine (cut_square_cases hd ha h).resolve_right ?_
    intro hs
    have ho := (ReciprocalSums.Diophantine.Parity.E.of_ratio hp ha hd.ne hs).mp he
    exact (ReciprocalSums.Diophantine.Parity.E.prime hp hp).mp ((ReciprocalSums.Diophantine.Parity.E.neg p p).mp ho) rfl
  intro h
  exact h.map (algebraMap ℚ (cutField χ))

lemma geom_values (s : Sample K ε m) (hd : Cuts (-(p:ℚ)) χ) (hp : p.Prime) :
    fieldParam χ m≠0 ∧ fieldParam χ m≠1 ∧
    ¬IsSquare (fieldParam χ m) ∧ ¬IsSquare (1-fieldParam χ m) := by
  obtain ⟨h₀,h₁,-,hs,ht,-⟩ := s.gates
  exact ⟨fun h => h₀.ne' ((algebraMap ℚ (cutField χ)).injective (h.trans (map_zero _).symm)),
    fun h => h₁.ne ((algebraMap ℚ (cutField χ)).injective (h.trans (map_one _).symm)),
    mt (cut_square_positive hd hp h₀).mp hs,by
      rw [show 1-fieldParam χ m=fieldParam χ (1-m) by simp [fieldParam]]
      exact mt (cut_square_positive hd hp (sub_pos.mpr h₁)).mp ht⟩

end ReciprocalSums.TraceDivisibility
