import ReciprocalSums.PrimeSelection.CrossPFour

/-! Every quadratic cut, not just the sufficiently large prime cuts,
fixes no additional fourth torsion. In each nonzero fibre of [2] the
two independent translations are already visible over ℚ. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open G5.CTSk ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.TateImage (real_exists)
open ReciprocalSums.Selmer (Γ Quad)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {α β : ℚ} {U : Axes (Geom α β)} {δ : Γ ℚ}

theorem Four.cut_four (f : Four U δ) (h : RadicalFrame α β) (χ : Quad ℚ)
    (x : Geom α β) (hx : x+x+(x+x)=0)
    (hf : ∀ σ : cutGroup χ, act (stable α β) σ.val x=x) : x+x=0 := by
  have hfix := geom_fixed_of_two (h.pos.trans h.lt).ne' h.pos.ne' h.lt.ne'
  have forbid (y : Geom α β) (hy : x+x=y+y) (σ τ : Γ ℚ)
      (hp : act (stable α β) σ y=y+U.P.point 1)
      (hq : act (stable α β) τ y=y+U.Q.point 1) : False := by
    have two : x-y+(x-y)=0 := by rw [sub_add_sub_comm,hy,sub_self]
    have inv (g : Γ ℚ) (hg : χ g=1) : act (stable α β) g y=y := by
      have he : rho α β g (x-y)=x-y := hfix _ two g
      have hx' : rho α β g x=x := hf ⟨g,hg⟩
      rw [map_sub,hx'] at he
      have ey := congrArg (fun z => x-z) he
      simp only [sub_sub_cancel] at ey
      exact ey
    rcases Int.units_eq_one_or (χ σ) with hs|hs
    · rw [inv σ hs] at hp
      exact U.span.pn (add_left_cancel (hp.symm.trans (add_zero y).symm))
    rcases Int.units_eq_one_or (χ τ) with ht|ht
    · rw [inv τ ht] at hq
      exact U.span.qn (add_left_cancel (hq.symm.trans (add_zero y).symm))
    have he := inv (σ*τ) (by simp [hs,ht])
    rw [act_mul,hq,act_add,hp,hfix _ U.span.q2 σ,add_assoc] at he
    have hz : U.P.point 1+U.Q.point 1=0 := add_left_cancel (he.trans (add_zero y).symm)
    apply U.span.ne
    exact add_right_cancel (hz.trans U.span.q2.symm)
  obtain ⟨⟨dP,dQ⟩,⟨σ,sP,sQ⟩,⟨τ,tP,tQ⟩,⟨ν,nP,nQ⟩⟩ := f
  rcases U.span.all _ hx with h0|h1|h2|h3
  · exact h0
  · exact (forbid (U.P.point 2) (h1.trans (U.P.step 1).symm) δ τ dP tP).elim
  · exact (forbid (U.Q.point 2) (h2.trans (U.Q.step 1).symm) σ ν sQ nQ).elim
  · exfalso
    refine forbid (U.P.point 2+U.Q.point 2) ?_ δ ν ?_ ?_
    · rw [add_add_add_comm (U.P.point 2) (U.Q.point 2),U.P.step 1,U.Q.step 1,h3]
    · rw [act_add,dP,dQ,add_right_comm]
    · rw [act_add,nP,nQ,add_assoc]

theorem RadicalFrame.cut_four (h : RadicalFrame α β) (χ : Quad ℚ) :
    ∀ x : Geom α β, x+x+(x+x)=0 →
      (∀ σ : cutGroup χ, act (stable α β) σ.val x=x) → x+x=0 := by
  obtain ⟨δ,hδ⟩ := real_exists
  obtain ⟨_,hf⟩ := h.four hδ
  exact hf.cut_four h χ

end ReciprocalSums.CrossPrime.Triad
