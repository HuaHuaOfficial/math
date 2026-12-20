import ReciprocalSums.LevelStructures.CrossKScale
import ReciprocalSums.GaloisCohomology.CTCurve
import ReciprocalSums.CMForms.CMFrame
import ReciprocalSums.KummerTheory.Complex

/-! Complex uniformisation on the three-root curve. The square root is
chosen only over the complex numbers. The differential is transported
with the coordinates, rather than rationally identifying a twist. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open WeierstrassCurve G5.CTSk PeriodPair ReciprocalSums.EllipticCurves.Center.Receiver
open scoped Classical

theorem leg_image {k : Type} [Field k] (m:k) :
    (ReciprocalSums.EllipticCurves.E m).map (RingHom.id k)=E 1 m := by
  ext <;> simp [E,ReciprocalSums.EllipticCurves.E]

def legAs {k : Type} [Field k] [DecidableEq k] (m:k) :
    ReciprocalSums.EllipticCurves.Points m →+ Points 1 m :=
  G5.CTSk.pointHom (RingHom.id k) (leg_image m)

theorem legAs_bijective {k : Type} [Field k] [DecidableEq k] (m:k) :
    Function.Bijective (legAs m) := by
  have h : (E 1 m).map (RingHom.id k)=ReciprocalSums.EllipticCurves.E m := by
    ext <;> simp [E,ReciprocalSums.EllipticCurves.E]
  let u := G5.CTSk.pointHom (RingHom.id k) h
  have hl : Function.LeftInverse u (legAs m) := by
    intro P
    cases P <;> rfl
  have hr : Function.RightInverse u (legAs m) := by
    intro P
    cases P <;> rfl
  exact ⟨hl.injective,hr.surjective⟩

private theorem scale_period {k : Type} [Field k] {α β A B r : k} (hr : r ≠ 0) (hA : A=r^2*α) (hB : B=r^2*β)
    {x y : k} (h : (E α β).Nonsingular x y) : (E A B).Nonsingular (r^2*x) (r^3*y) := by
  rw [Affine.nonsingular_iff',equation] at h ⊢
  subst A
  subst B
  refine ⟨?_,?_⟩
  · linear_combination r^6*h.1
  rcases h.2 with hx | hy
  · left
    apply ne_of_eq_of_ne _ (mul_ne_zero (pow_ne_zero 4 hr) hx)
    simp only [E]
    ring
  · right
    apply ne_of_eq_of_ne _ (mul_ne_zero (pow_ne_zero 3 hr) hy)
    simp only [E]
    ring

structure ComplexFrame (α β : ℚ) where
  L : PeriodPair
  a : ℂ
  b : ℂ
  D : ReciprocalSums.ComplexMultiplication.Analytic.Mark L a b
  t : ℂ
  nt : t ≠ 0
  root : t^2=(α:ℂ)
  lam : WP.lam L a b=(β:ℂ)/α

variable {α β : ℚ}

theorem complex_frame (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    Nonempty (ComplexFrame α β) := by
  have h : (α:ℂ)≠0 := Rat.cast_ne_zero.mpr ha
  have h₀ : (β:ℂ)/α≠0 := div_ne_zero (Rat.cast_ne_zero.mpr hb) h
  have h₁ : (β:ℂ)/α≠1 := fun e => hab (by
    have hh := ((div_eq_one_iff_eq h).mp e).symm
    exact_mod_cast hh)
  obtain ⟨L,a,b,H,he⟩ := CM.Velu.complex_target _ h₀ h₁
  obtain ⟨D⟩ := ReciprocalSums.ComplexMultiplication.Analytic.Mark.exists_of_periods H.na H.nb H.ta H.tb H.ba
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (α:ℂ) (show 0<2 by decide)
  exact ⟨L,a,b,D,t,fun e => h (by rw [←ht,e];norm_num),ht,he⟩

namespace ComplexFrame
variable (F : ComplexFrame α β) {z : ℂ}

include F in
theorem base_ne : (α:ℂ)≠0 := by rw [←F.root]; exact pow_ne_zero 2 F.nt

theorem first : (α:ℂ)=F.t^2*1 := by rw [F.root,mul_one]
theorem second : (β:ℂ)=F.t^2*WP.lam F.L F.a F.b := by
  rw [F.lam,F.root,mul_div_cancel₀ _ F.base_ne]

def r : ℂ := F.D.r/F.t

theorem rne : F.r≠0 := div_ne_zero F.D.rne F.nt

theorem standard : F.t * F.r = F.D.r := by
  rw [r,mul_div_cancel₀ _ F.nt]

def x (z : ℂ) : ℂ := (℘[F.L] z-℘[F.L] F.a)/F.r^2
def y (z : ℂ) : ℂ := ℘'[F.L] z/(2*F.r^3)

theorem scale_x (z : ℂ) : F.x z=F.t^2*WP.x F.L F.a F.b z := by
  rw [x,r,WP.x,←F.D.sq]
  have ht := F.nt
  have hr := F.D.rne
  field_simp

theorem scale_y (z : ℂ) : F.y z=F.t^3*F.D.y z := by
  rw [y,r,ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,←F.D.sq]
  have ht := F.nt
  have hr := F.D.rne
  field_simp

theorem regular (hz : z∉F.L.lattice) :
    (E (α:ℂ) β).Nonsingular (F.x z) (F.y z) := by
  rw [F.scale_x,F.scale_y]
  have h := (G5.CTSk.nonsingular (RingHom.id ℂ) _ _ (leg_image _)).mpr (F.D.regular hz)
  exact scale_period F.nt F.first F.second h

def chartHom : ReciprocalSums.EllipticCurves.Points (WP.lam F.L F.a F.b) →+ Points (α:ℂ) β :=
  (reframe F.nt F.first F.second).comp (legAs _)

theorem chart_bijective : Function.Bijective F.chartHom :=
  (reframe_bijective F.nt F.first F.second).comp (legAs_bijective _)

theorem chart_some {x y : ℂ} (h : (ReciprocalSums.EllipticCurves.E (WP.lam F.L F.a F.b)).Nonsingular x y) :
    F.chartHom (.some x y h) = .some (F.t^2*x) (F.t^3*y)
      (scale_period F.nt F.first F.second
        ((G5.CTSk.nonsingular (RingHom.id ℂ) x y (leg_image _)).mpr h)) := rfl

def periodMap : ℂ →+ Points (α:ℂ) β := F.chartHom.comp F.D.map

theorem off (hz : z∉F.L.lattice) :
    F.periodMap z=.some (F.x z) (F.y z) (F.regular hz) := by
  change F.chartHom (F.D.point z)=_
  rw [F.D.off hz,F.chart_some,Affine.Point.some.injEq]
  exact ⟨(F.scale_x z).symm,(F.scale_y z).symm⟩

theorem kernel (z : ℂ) : F.periodMap z=0 ↔ z∈F.L.lattice := by
  change F.chartHom (F.D.point z)=0 ↔ _
  rw [←map_zero F.chartHom,F.chart_bijective.1.eq_iff,F.D.zero_iff]

theorem congruence (z w : ℂ) : F.periodMap z=F.periodMap w ↔ z-w∈F.L.lattice := by
  rw [←F.kernel,map_sub,sub_eq_zero]

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
