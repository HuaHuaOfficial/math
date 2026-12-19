import ReciprocalSums.LevelStructures.CrossKTarget
import ReciprocalSums.LevelStructures.CrossKSign
import ReciprocalSums.CMForms.CMRead

/-! Read the actual two CM invariants in dual order without changing
the rational curve. Projective transport includes the point at infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace ReciprocalSums.CrossPrime.Triad
open WeierstrassCurve UpperHalfPlane
open ReciprocalSums.Selmer (ι)
open ReciprocalSums.Frobenius (AA)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (PairClass)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (dualJ liftJ AlgebraicAt)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model chart chart_val coords coords_map bothJ)
open scoped Classical

variable {k L:Type} [Field k] [Field L]

theorem smooth_proj {a b:k} {p:Fin 3→k} (hd:(E a b).Δ≠0)
    (he:(leg a b).Equation p) (hn:∃i,p i≠0) : (leg a b).Nonsingular p := by
  by_cases hz : p 2=0
  · have hx := Projective.X_eq_zero_of_Z_eq_zero he hz
    have hy : p 1≠0 := by
      intro hy
      obtain ⟨i,hi⟩ := hn
      fin_cases i <;> contradiction
    rw [Projective.nonsingular_of_Z_eq_zero hz]
    refine ⟨he,Or.inr ?_⟩
    simpa only [hx,mul_zero,zero_mul,add_zero,zero_pow two_ne_zero,sub_zero] using pow_ne_zero 2 hy
  rw [Projective.nonsingular_of_Z_ne_zero hz]
  exact (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp
    ((Projective.equation_of_Z_ne_zero hz).mp he)

theorem project_map (f : k →+* L) {a b : k} {u v : L} (ha:f a=u) (hb:f b=v)
    {p : Fin 3 → k} (hp:(leg a b).Nonsingular p) :
    (leg u v).Nonsingular (f ∘ p) ∧
    toPoint (u:=u) (v:=v) (f ∘ p)=G5.CTSk.onPoints f (model_map f ha hb) (toPoint p) := by
  have he : (leg u v).Nonsingular (f ∘ p) := by
    rw [←leg_map f a b ha hb,Projective.map_nonsingular _ f.injective]
    exact hp
  refine ⟨he,?_⟩
  unfold toPoint
  by_cases hz : p 2=0
  · have hz' : (f ∘ p) 2=0 := by rw [Function.comp_apply,hz,map_zero]
    rw [Projective.Point.toAffine_of_Z_eq_zero hz',
      Projective.Point.toAffine_of_Z_eq_zero hz]
    rfl
  · have hz' : (f ∘ p) 2≠0 := (map_ne_zero_iff f f.injective).mpr hz
    rw [Projective.Point.toAffine_of_Z_ne_zero he hz',
      Projective.Point.toAffine_of_Z_ne_zero hp hz]
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨(map_div₀ f _ _).symm,(map_div₀ f _ _).symm⟩

def read (ιc:AA→+*ℂ) (M:Model) (α β:ℚ) (P:PairClass) : Geom α β :=
  toPoint (coords M (liftJ ιc P))

def plain (ιc:AA→+*ℂ) (α β:ℚ) : Geom α β →+ Points (α:ℂ) (β:ℂ) :=
  G5.CTSk.pointHom ιc (model_map ιc (show ιc (ι ℚ α)=(α:ℂ) from map_ratCast ιc α)
      (show ιc (ι ℚ β)=(β:ℂ) from map_ratCast ιc β))

namespace ComplexFrame
variable {α β:ℚ} (F:ComplexFrame α β) {N:ℕ} {b:ℕ→ℤ} {M:Model}
    {c:ℂ} {ιc:AA→+*ℂ} {P:PairClass} {z:ℍ}

theorem read_at {hN:1<N} (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (h:F.Param M hN b c) (hp:AlgebraicAt ιc P) (hj:dualJ P=bothJ hN z)
    (hs:chart M N z 2≠0) :
    (leg (ι ℚ α) (ι ℚ β)).Nonsingular (coords M (liftJ ιc P)) ∧
      plain ιc α β (read ιc M α β P)=F.periodMap (arg α β N b c z) := by
  have hr : ιc ∘ coords M (liftJ ιc P)=coords M (bothJ hN z) := by
    rw [coords_map,show ιc ∘ liftJ ιc P=dualJ P from hp,hj]
  have ea : ιc (ι ℚ α)=(α:ℂ) := map_ratCast ιc α
  have eb : ιc (ι ℚ β)=(β:ℂ) := map_ratCast ιc β
  have hz : (leg (ι ℚ α) (ι ℚ β)).Nonsingular (coords M (liftJ ιc P)) := by
    refine smooth_proj (delta_ne
      ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hα)
      ((map_ne_zero_iff (ι ℚ) (ι ℚ).injective).mpr hβ)
      ((ι ℚ).injective.ne hab)) ?_ ⟨2,?_⟩
    · rw [←Projective.map_equation _ (f:=ιc) ιc.injective,leg_map ιc _ _ ea eb,hr]
      exact (h z).1
    intro h₀
    apply hs
    rw [chart_val M hN z,←hr,Function.comp_apply,h₀,map_zero]
  obtain ⟨h₁,h₂⟩ := project_map ιc ea eb hz
  rw [hr] at h₁ h₂
  exact ⟨hz,h₂.symm.trans ((h z).2 h₁)⟩

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
