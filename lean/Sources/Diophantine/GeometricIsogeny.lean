import DotsIsogenyChord
import DotsIsogenyGeneric

/-! CP134. Additivity on every geometric point. The cofinite argument
also covers the tangent, opposite-point, and branch secants exactly. -/
noncomputable section
namespace DotsCurve.Isog
open WeierstrassCurve Filter
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
  {m D r : k} (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D)

theorem map_eventually (P : Points m) : ∀ᶠ Q in cofinite,
    mapPoint hm hl hd hr (P+Q) = mapPoint hm hl hd hr P + mapPoint hm hl hd hr Q := by
  cases P with
  | zero =>
    exact Eventually.of_forall (fun Q => by
      change mapPoint hm hl hd hr (0+Q) = 0 + _
      rw [zero_add,zero_add])
  | some x y h =>
    filter_upwards [avoid_x hm hl 0,avoid_x hm hl x,avoid_x hm hl (m/x)] with Q h₀ h₁ h₂
    cases Q with
    | zero => exact (h₀ rfl).elim
    | some u v he =>
      change u≠0 at h₀
      change u≠x at h₁
      change u≠m/x at h₂
      by_cases hx : x=0
      · subst x
        have hy : y=0 := sq_eq_zero_iff.mp (by rw [equation.mp h.1];ring)
        subst y
        rw [map_zeroX,zero_add]
        exact map_translate hm hl hd hr h he h₀
      exact map_secant hm hl hd hr h he hx h₀ h₁.symm
        (fun ht => h₂ ((eq_div_iff hx).mpr ((mul_comm _ _).trans ht)))

def geometric (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D) : Points m →+ AstraJ.Points m D where
  toFun := mapPoint hm hl hd hr
  map_zero' := rfl
  map_add' := by
    let _ := geometric_infinite hm hl
    exact additive_of_cofinite _ (map_eventually hm hl hd hr)

theorem geometric_surj : Function.Surjective (geometric hm hl hd hr) :=
  map_surj hm hl hd hr

theorem geometric_kernel (P : Points m) (h : geometric hm hl hd hr P = 0) :
    (2:ℕ) • P = 0 := by
  rw [two_smul]
  exact map_kernel hm hl hd hr P h

end DotsCurve.Isog
#print axioms DotsCurve.Isog.geometric
#print axioms DotsCurve.Isog.geometric_surj
#print axioms DotsCurve.Isog.geometric_kernel
