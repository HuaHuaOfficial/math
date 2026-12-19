import ReciprocalSums.TateModule.TateAction
import ReciprocalSums.LinearGroups.Geometric

/-! Use the actual Legendre four-torsion: its third direction
is the sign of i, with the two positive square roots unchanged.
The supplied pair of halves can be lifted to a coherent dyadic basis. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.TateModule ReciprocalSums.Shear ReciprocalSums.Selmer
open scoped Classical
variable {K : ℕ} {ε m : ℚ}

theorem third_flip (h : Sample K ε m) {r s i : Ω ℚ}
    (hr : r^2 = ι ℚ m) (hs : s^2 = ι ℚ (1-m)) (hi : i^2 = ι ℚ (-1)) :
    ∃ σ : Γ ℚ, σ r = r ∧ σ s = s ∧ σ i = -i := by
  have hn : ¬IsSquare ((-1):ℚ) := fun hh => not_le_of_gt (by norm_num : (-1:ℚ)<0) hh.nonneg
  have hn' : ¬IsSquare (m*(-1)) := fun hh => not_le_of_gt
    (by rw [mul_neg_one];exact neg_neg_of_pos h.gates.1) hh.nonneg
  obtain ⟨σ,hσ,hi'⟩ := independent_flip hn hn' hr hi
  rcases quadratic_sign hs σ with he|he
  · exact ⟨σ,hσ,he,hi'⟩
  obtain ⟨τ,hτ,hτ',hτ''⟩ := (sample_flips h hr hs hi).2
  exact ⟨σ*τ,by rw [AlgEquiv.mul_apply,hτ,hσ],by rw [AlgEquiv.mul_apply,hτ',map_neg,he,neg_neg],
    by rw [AlgEquiv.mul_apply,hτ'',hi']⟩

theorem third_element (h : Sample K ε m) {P Q : Geom m}
    (hP : P+P=axis0 h) (hQ : Q+Q=axis1 h) :
    ∃ σ : Γ ℚ, act m σ P=P+axis0 h ∧ act m σ Q=Q := by
  have hm := h.gates.1.ne'
  have hl := h.gates.2.1.ne
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [hP] at hr hi
  rw [hQ] at hu hs
  have hr' : (roots P).1 ^ 2 = ι ℚ m := by simpa [axis0,T₀,adjusted] using hr
  have hi' : (roots P).2 ^ 2 = ι ℚ (-1) := by simpa [axis0,T₀,adjusted] using hi
  have hu' : (roots Q).1 ^ 2 = 1 := by simpa [axis1,T₁,adjusted] using hu
  have hs' : (roots Q).2 ^ 2 = ι ℚ (1-m) := by simpa [axis1,T₁,adjusted] using hs
  obtain ⟨σ,hσr,hσs,hσi⟩ := third_flip h hr' hs' hi'
  have hP2 : P+P+(P+P)=0 := by rw [hP]; exact t0_double _ _
  have hQ2 : Q+Q+(Q+Q)=0 := by rw [hQ]; exact t1_double _ _
  have hp := geom_fixed_of_two hm hl _ hP2 σ
  have hq := geom_fixed_of_two hm hl _ hQ2 σ
  have hu0 : σ (roots Q).1 = (roots Q).1 := by
    rcases sq_eq_one_iff.mp hu' with e|e <;> simp [e]
  refine ⟨σ,?_,?_⟩
  · have he := (roots_action_iff hm hl P σ hp 1 (-1)).mpr
      ⟨by simpa using hσr,by simpa using hσi⟩
    simpa [geomTor,axis0] using he
  · have he := (roots_action_iff hm hl Q σ hq 1 1).mpr
      ⟨by simpa using hu0,by simpa using hσs⟩
    simpa [geomTor] using he

theorem chosen_second {M : Type*} [AddCommGroup M] {p q x : M}
    (f : Frame p q) (hx : x+x=p) : ∃ X : Tower M, X.point 1=p ∧ X.point 2=x := by
  choose t ht using f.half
  let v : ℕ → M := fun n => Nat.casesOn n 0 (fun j =>
    Nat.casesOn j p (fun i => (t^[i]) x))
  have hv (n : ℕ) : v (n+1)+v (n+1) = v n := by
    match n with
    | 0 => exact f.p2
    | 1 => exact hx
    | i+2 =>
      change (t^[i+1]) x + (t^[i+1]) x = (t^[i]) x
      rw [Function.iterate_succ_apply',ht]
  exact ⟨⟨v,rfl,hv⟩,rfl,rfl⟩

def Three (U : Axes (Geom m)) : Prop :=
  (∃ σ : Γ ℚ, act m σ (U.P.point 2)=U.P.point 2+U.P.point 1 ∧
    act m σ (U.Q.point 2)=U.Q.point 2) ∧
  (∃ σ : Γ ℚ, act m σ (U.P.point 2)=U.P.point 2 ∧
    act m σ (U.Q.point 2)=U.Q.point 2+U.P.point 1) ∧
  (∃ σ : Γ ℚ, act m σ (U.P.point 2)=U.P.point 2+U.Q.point 1 ∧
    act m σ (U.Q.point 2)=U.Q.point 2)

theorem choose_axes (h : Sample K ε m) : ∃ U : Axes (Geom m), Three U := by
  obtain ⟨P,Q,σ,τ,hP,hQ,hσ,hσ',hτ,hτ'⟩ := sample_four h
  obtain ⟨δ,hδ,hδ'⟩ := third_element h hP hQ
  obtain ⟨X,hX,hX'⟩ := chosen_second (sample_frame h) hP
  obtain ⟨Y,hY,hY'⟩ := chosen_second (sample_frame h).swap hQ
  refine ⟨⟨X,Y,by rw [hX,hY]; exact sample_frame h⟩,?_⟩
  simp only [Three,hX,hY,hX',hY']
  exact ⟨⟨δ,hδ,hδ'⟩,⟨τ,hτ,hτ'⟩,⟨σ,hσ,hσ'⟩⟩

end ReciprocalSums.EllipticCurves.TateImage
