import ReciprocalSums.Arithmetic.Quartic
import ReciprocalSums.Arithmetic.Coboundary

/-! The actual geometric 4-torsion of E_m has both elementary
    unipotent directions modulo four, with the basis fixed by 2P and 2Q. -/
noncomputable section
namespace ReciprocalSums.Shear
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves
open scoped Classical
variable {a b m ε : ℚ} {K : ℕ} {r s i : Ω ℚ}

theorem flip_fix_i (ha : 0 < a) (hb : 0 < b) (hns : ¬IsSquare b)
    (hab : ¬IsSquare (a*b)) (hr : r^2 = ι ℚ a) (hs : s^2 = ι ℚ b)
    (hi : i^2 = ι ℚ (-1)) :
    ∃ σ : Γ ℚ, σ r = r ∧ σ s = -s ∧ σ i = i := by
  obtain ⟨τ,ht,hts⟩ := independent_flip hns hab hr hs
  rcases quadratic_sign hi τ with hti|hti
  · exact ⟨τ,ht,hts,hti⟩
  have hn : ¬IsSquare (-b) := fun h ↦
    not_le_of_gt (neg_neg_of_pos hb) h.nonneg
  have hn' : ¬IsSquare (a*(-b)) := fun h ↦
    not_le_of_gt (mul_neg_of_pos_of_neg ha (neg_neg_of_pos hb)) h.nonneg
  have hsi : (s*i)^2 = ι ℚ (-b) := by rw [mul_pow,hs,hi,map_neg,map_one,map_neg]; ring
  obtain ⟨σ,hσ,hσs⟩ := independent_flip hn hn' hr hsi
  have hi0 : i ≠ 0 := by
    intro he
    rw [he,map_neg,map_one] at hi
    norm_num at hi
  rw [map_mul] at hσs
  rcases quadratic_sign hi σ with hσi|hσi
  · rw [hσi,← neg_mul] at hσs
    exact ⟨σ,hσ,mul_right_cancel₀ hi0 hσs,hσi⟩
  rw [hσi,mul_neg,neg_inj] at hσs
  have hs' := mul_right_cancel₀ hi0 hσs
  exact ⟨τ*σ, by rw [AlgEquiv.mul_apply,hσ,ht],
    by rw [AlgEquiv.mul_apply,hs',hts],
    by rw [AlgEquiv.mul_apply,hσi,map_neg,hti,neg_neg]⟩

theorem sample_flips (h : Sample K ε m) (hr : r^2=ι ℚ m) (hs : s^2=ι ℚ (1-m))
    (hi : i^2=ι ℚ (-1)) :
    (∃ σ : Γ ℚ, σ r = -r ∧ σ s = s ∧ σ i = i) ∧
    (∃ τ : Γ ℚ, τ r = r ∧ τ s = -s ∧ τ i = i) := by
  obtain ⟨hm,hl,hab⟩ := ReciprocalSums.Ordinary.sample_independent h
  obtain ⟨hp,hq,_⟩ := h.gates
  have hq' := sub_pos.mpr hq
  obtain ⟨σ,h1,h2,h3⟩ := flip_fix_i hq' hp hm (by rwa [mul_comm]) hs hr hi
  exact ⟨⟨σ,h2,h1,h3⟩,flip_fix_i hp hq' hl hab hr hs hi⟩

def axis0 (h : Sample K ε m) : Geom m :=
  T₀ (emb_zero h.gates.1.ne') (emb_one h.gates.2.1.ne)

def axis1 (h : Sample K ε m) : Geom m :=
  T₁ (emb_zero h.gates.1.ne') (emb_one h.gates.2.1.ne)

theorem sample_four (h : Sample K ε m) :
    ∃ (P Q : Geom m) (σ τ : Γ ℚ), P+P=axis0 h ∧ Q+Q=axis1 h ∧
      act m σ P = P + axis1 h ∧ act m σ Q = Q ∧
      act m τ P = P ∧ act m τ Q = Q + axis0 h := by
  have hm := h.gates.1.ne'
  have hl := h.gates.2.1.ne
  obtain ⟨P,hP⟩ := geometric_half hm hl (axis0 h)
  obtain ⟨Q,hQ⟩ := geometric_half hm hl (axis1 h)
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [hP] at hr hi
  rw [hQ] at hu hs
  have hr' : (roots P).1 ^ 2 = ι ℚ m := by
    simpa [axis0, T₀, adjusted] using hr
  have hi' : (roots P).2 ^ 2 = ι ℚ (-1) := by
    simpa [axis0, T₀, adjusted] using hi
  have hu' : (roots Q).1 ^ 2 = 1 := by
    simpa [axis1, T₁, adjusted] using hu
  have hs' : (roots Q).2 ^ 2 = ι ℚ (1-m) := by
    simpa [axis1, T₁, adjusted] using hs
  obtain ⟨⟨σ,hσr,hσs,hσi⟩,τ,hτr,hτs,hτi⟩ := sample_flips h hr' hs' hi'
  have hP2 : P+P+(P+P)=0 := by rw [hP]; exact t0_double _ _
  have hQ2 : Q+Q+(Q+Q)=0 := by rw [hQ]; exact t1_double _ _
  have hPf := geom_fixed_of_two hm hl _ hP2
  have hQf := geom_fixed_of_two hm hl _ hQ2
  have hu0 (δ : Γ ℚ) : δ (roots Q).1 = (roots Q).1 := by
    rcases sq_eq_one_iff.mp hu' with e|e <;> simp [e]
  refine ⟨P,Q,σ,τ,hP,hQ,?_,?_,?_,?_⟩
  · have h' := (roots_action_iff hm hl P σ (hPf σ) (-1) 1).mpr
      ⟨by simpa using hσr,by simpa using hσi⟩
    simpa [geomTor,axis1] using h'
  · have h' := (roots_action_iff hm hl Q σ (hQf σ) 1 1).mpr
      ⟨by simpa using hu0 σ,by simpa using hσs⟩
    simpa [geomTor] using h'
  · have h' := (roots_action_iff hm hl P τ (hPf τ) 1 1).mpr
      ⟨by simpa using hτr,by simpa using hτi⟩
    simpa [geomTor] using h'
  · have h' := (roots_action_iff hm hl Q τ (hQf τ) 1 (-1)).mpr
      ⟨by simpa using hu0 τ,by simpa using hτs⟩
    simpa [geomTor,axis0] using h'

end ReciprocalSums.Shear
