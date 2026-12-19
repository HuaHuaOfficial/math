import ReciprocalSums.LevelStructures.CrossKAction
import ReciprocalSums.SimultaneousPrimes.CrossRadicals
import ReciprocalSums.TateRepresentations.TateRealBase

/-! Genuine fourth torsion of the crossed cubic.  No extension to
√α, and no Legendre change of model. The diagonal direction at the
first axis is the specified complex conjugation itself. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open G5.CTSk ReciprocalSums.TateModule
open ReciprocalSums.Selmer (Ω Γ ι emb_zero quadratic_sign independent_flip sign_one sign_neg_one)
open ReciprocalSums.EllipticCurves (adjusted)
open ReciprocalSums.EllipticCurves.TateImage (RealConj chosen_second)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem separate_flip {a b c : ℚ} {x y z : Ω ℚ}
    (h : SeparateRad a b c) (hc : 0 < c)
    (hx : x^2 = ι ℚ a) (hy : y^2 = ι ℚ b) (hz : z^2 = ι ℚ c) :
    ∃ σ : Γ ℚ, σ x = x ∧ σ y = -y ∧ σ z = z := by
  obtain ⟨τ,ht,hts⟩ := independent_flip h.1 h.2.1 hx hy
  rcases quadratic_sign hz τ with hti|hti
  · exact ⟨τ,ht,hts,hti⟩
  have hp : (y*z)^2 = ι ℚ (b*c) := by rw [mul_pow,hy,hz,map_mul]
  obtain ⟨σ,hσ,hs⟩ := independent_flip h.2.2.1 h.2.2.2 hx hp
  have nz : z ≠ 0 := by
    intro he
    rw [he] at hz
    exact emb_zero hc.ne' (by simpa using hz.symm)
  rw [map_mul] at hs
  rcases quadratic_sign hz σ with hi|hi
  · rw [hi,←neg_mul] at hs
    exact ⟨σ,hσ,mul_right_cancel₀ nz hs,hi⟩
  rw [hi,mul_neg,neg_inj] at hs
  have hs' := mul_right_cancel₀ nz hs
  exact ⟨τ*σ, by rw [AlgEquiv.mul_apply,hσ,ht],
    by rw [AlgEquiv.mul_apply,hs',hts],
    by rw [AlgEquiv.mul_apply,hi,map_neg,hti,neg_neg]⟩

private theorem separate_real {a b c d : ℚ} {x y z i : Ω ℚ} {τ : Γ ℚ}
    (ht : RealConj τ) (h : SeparateRad a b c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : d < 0)
    (hx : x^2 = ι ℚ a) (hy : y^2 = ι ℚ b)
    (hz : z^2 = ι ℚ c) (hi : i^2 = ι ℚ d) :
    ∃ σ : Γ ℚ, σ x = x ∧ σ y = -y ∧ σ z = z ∧ σ i = i := by
  obtain ⟨σ,sx,sy,sz⟩ := separate_flip h hc hx hy hz
  rcases quadratic_sign hi σ with si|si
  · exact ⟨σ,sx,sy,sz,si⟩
  exact ⟨σ*τ,by rw [AlgEquiv.mul_apply,ht.pos ha hx,sx],
    by rw [AlgEquiv.mul_apply,ht.pos hb hy,sy],
    by rw [AlgEquiv.mul_apply,ht.pos hc hz,sz],
    by rw [AlgEquiv.mul_apply,ht.neg hd hi,map_neg,si,neg_neg]⟩

variable {α β : ℚ} {τ : Γ ℚ}

/-- The four elementary corrections to the identity on the chosen axes. -/
def Four (U : Axes (Geom α β)) (τ : Γ ℚ) : Prop :=
  (act (stable α β) τ (U.P.point 2) = U.P.point 2 + U.P.point 1 ∧
    act (stable α β) τ (U.Q.point 2) = U.Q.point 2) ∧
  (∃ σ : Γ ℚ, act (stable α β) σ (U.P.point 2) = U.P.point 2 ∧
    act (stable α β) σ (U.Q.point 2) = U.Q.point 2 + U.P.point 1) ∧
  (∃ σ : Γ ℚ, act (stable α β) σ (U.P.point 2) = U.P.point 2 + U.Q.point 1 ∧
    act (stable α β) σ (U.Q.point 2) = U.Q.point 2) ∧
  (∃ σ : Γ ℚ, act (stable α β) σ (U.P.point 2) = U.P.point 2 ∧
    act (stable α β) σ (U.Q.point 2) = U.Q.point 2 + U.Q.point 1)

theorem RadicalFrame.four (h : RadicalFrame α β) (ht : RealConj τ) :
    ∃ U : Axes (Geom α β), Four U τ := by
  have hb := h.pos
  have ha := hb.trans h.lt
  have hg := sub_pos.mpr h.lt
  have hf := geom_frame ha.ne' hb.ne' h.lt.ne'
  obtain ⟨P,hP⟩ := hf.half (geomTor ha.ne' hb.ne' h.lt.ne' 1 (-1))
  obtain ⟨Q,hQ⟩ := hf.half (geomTor ha.ne' hb.ne' h.lt.ne' (-1) 1)
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [hP] at hr hi
  rw [hQ] at hu hs
  have hr' : (roots P).1 ^ 2 = ι ℚ (α*β) := by
    simpa [geomTor,T₀,adjusted] using hr
  have hi' : (roots P).2 ^ 2 = ι ℚ (-α) := by
    simpa [geomTor,T₀,adjusted,ha.ne'] using hi
  have hu' : (roots Q).1 ^ 2 = ι ℚ α := by
    simpa [geomTor,Ta,adjusted,ha.ne'] using hu
  have hs' : (roots Q).2 ^ 2 = ι ℚ (α*(α-β)) := by
    simpa [geomTor,Ta,adjusted] using hs
  have hp2 : P+P+(P+P)=0 := by rw [hP];exact hf.p2
  have hq2 : Q+Q+(Q+Q)=0 := by rw [hQ];exact hf.q2
  have hPfix := geom_fixed_of_two ha.ne' hb.ne' h.lt.ne' _ hp2
  have hQfix := geom_fixed_of_two ha.ne' hb.ne' h.lt.ne' _ hq2
  have actP (σ : Γ ℚ) := roots_action_iff ha.ne' hb.ne' h.lt.ne' P σ (hPfix σ)
  have actQ (σ : Γ ℚ) := roots_action_iff ha.ne' hb.ne' h.lt.ne' Q σ (hQfix σ)
  have ar := mul_pos ha hb
  have asq := mul_pos ha hg
  have ai := neg_neg_of_pos ha
  obtain ⟨σ,su,ss,sr,si⟩ := separate_real ht h.right ha asq ar ai hu' hs' hr' hi'
  obtain ⟨ρ,ru,rr,rs,ri⟩ := separate_real ht h.left ha ar asq ai hu' hr' hs' hi'
  obtain ⟨δ,dr,du,ds,di⟩ := separate_real ht h.first ar ha asq ai hr' hu' hs' hi'
  obtain ⟨X,hX,hX'⟩ := chosen_second hf hP
  obtain ⟨Y,hY,hY'⟩ := chosen_second hf.swap hQ
  refine ⟨⟨X,Y,by rw [hX,hY];exact hf⟩,?_⟩
  simp only [Four,hX,hY,hX',hY']
  refine ⟨⟨?_,?_⟩,⟨σ,?_,?_⟩,⟨ρ,?_,?_⟩,⟨δ,?_,?_⟩⟩
  · exact (actP τ 1 (-1)).mpr ⟨by simpa using ht.pos ar hr',by simpa using ht.neg ai hi'⟩
  · simpa [geomTor] using (actQ τ 1 1).mpr
      ⟨by simpa using ht.pos ha hu',by simpa using ht.pos asq hs'⟩
  · simpa [geomTor] using (actP σ 1 1).mpr ⟨by simpa using sr,by simpa using si⟩
  · exact (actQ σ 1 (-1)).mpr ⟨by simpa using su,by simpa using ss⟩
  · exact (actP ρ (-1) 1).mpr ⟨by simpa using rr,by simpa using ri⟩
  · simpa [geomTor] using (actQ ρ 1 1).mpr ⟨by simpa using ru,by simpa using rs⟩
  · simpa [geomTor] using (actP δ 1 1).mpr ⟨by simpa using dr,by simpa using di⟩
  · exact (actQ δ (-1) 1).mpr ⟨by simpa using du,by simpa using ds⟩

end ReciprocalSums.CrossPrime.Triad
