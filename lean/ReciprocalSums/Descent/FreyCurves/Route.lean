import ReciprocalSums.Descent.Norms.Source
import ReciprocalSums.Descent.FreyCurves.Uniformization
import ReciprocalSums.ModularProjectors.GoodNormalize
import ReciprocalSums.ModularProjectors.GoodIntegral

/-! The conditional boundary is a nonconstant rational map on the *single*
semistable companion, with no chosen origin, differential, period, Hecke,
or Fourier assertion about the map. This file does not assert existence of
that map, or any central-character nonvanishing. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane ReciprocalSums.ComplexMultiplication.Analytic WeierstrassCurve
open CM CM.Velu CM.QSeries CM.QSeries.Quay CM.Return.Landing
open ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {m ε:ℚ} {K N M d X Y T U V:ℕ} {L:PeriodPair} {α β:ℂ}

def HasMap (W:WeierstrassCurve ℤ) : Prop :=
  ∃ N:ℕ, 1<N ∧ ∃ A:Model, (∀ z:ℍ,Atlas.Cubic W.a₂ W.a₄ (chart A N z)) ∧
    ∃ z w:ℍ,chart A N z 2≠0 ∧ chart A N w 2≠0 ∧
      chart A N z 0 * chart A N w 2 ≠ chart A N w 0 * chart A N z 2

theorem unscaled_map (s:ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m)
    (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) (hp:HasMap (curve d X Y U V)) :
    ∃ M:ℕ,1<M ∧ Arrives D M := by
  obtain ⟨N,hN,A,hc,hx⟩ := hp
  obtain ⟨hb,hn⟩ := Atlas.form_smooth s
  obtain ⟨J,hJ⟩ := Atlas.from_model hN hb hn A (by simpa only [Rat.cast_intCast] using hc) hx
  exact Atlas.from_diagram s D he hN (by simpa only [Rat.cast_intCast] using hJ)

def High (m:ℚ) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) : Prop :=
  ∃ d:ℕ, 0<d ∧ 2∣d ∧ supports m d ∧ ∀ r:ℕ, 0<r → d∣r →
    ∃ (hN:1<r^2) (δ:ℚ) (A:Model), δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match D A m δ (r^2) ∧
      Param A m hN 0 (periodMap D he) ((δ:ℂ)/D.r) ∧ Across m (r^2) A

theorem arrival (s:Sample K ε m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ))
    (hM:1<M) (h:Arrives D M) : High m D he := by
  obtain ⟨F,b,hf,hz,ho,hs⟩ := h
  obtain ⟨d,hd,h2,-,hsup,h⟩ := modular_lift D he hM hf hs hz ho
  refine ⟨d,hd,h2,hsup,?_⟩
  intro r hr hrd
  have hr1 : 1<r := Nat.le_of_dvd hr (h2.trans hrd)
  have hp : 1<r^2 := one_lt_pow₀ hr1 (by decide)
  have hs' : supports m (r^2) := by
    intro p hP h
    exact ((hsup p hP h).trans hrd).trans (dvd_pow_self r (by decide : 2≠0))
  letI : NeZero (r^2) := ⟨by positivity⟩
  obtain ⟨δ,hδ,hp'⟩ := h r hr hrd
  exact ⟨hp,across_period D he hp hs' s hδ hp' (wide r)⟩

theorem route (s:Sample K ε m) :
    ∃ d X Y T U V:ℕ, ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (P:PeriodPair) (a b:ℂ) (D:Mark P a b) (he:WP.lam P a b=(m:ℂ)),
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧ (HasMap (curve d X Y U V) → High m D he) := by
  obtain ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,-⟩ := narrow s
  refine ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,?_⟩
  intro hp
  obtain ⟨M,hM,h⟩ := unscaled_map fr D he hp
  exact arrival s D he hM h

theorem either_route (s:Sample K ε m) :
    ∃ d X Y T U V:ℕ, ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (P:PeriodPair) (a b:ℂ) (D:Mark P a b) (he:WP.lam P a b=(m:ℂ)),
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧ ((HasMap (curve d X Y U V) ∨ Weak (curve d X Y U V)) → High m D he) := by
  obtain ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,weak⟩ := narrow s
  refine ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,?_⟩
  intro h₀
  obtain ⟨M,hM,h⟩ := h₀.elim (unscaled_map fr D he) weak
  exact arrival s D he hM h

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
