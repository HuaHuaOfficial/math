import DotsCrossKCurve
import DotsWeilTables

/-! Director equations retained for the general monic split model.
Only finite-list and field identities from DotsWeilTables are reused. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace DotsLift.CrossPrime.Triad
open DotsWeil (raw raw_cons raw_nil slopeAt raw_mem slope_hit residue)
open Polynomial
variable {k:Type} [Field k]

def curve (α β t:k) := t*(t-α)*(t-β)
def grad (α β t:k) := 3*t^2 - 2*(α+β)*t + α*β

structure Sec (α β:k) where
  tilt : k
  ν : k
  x : k
  y : k
  z : k
  first : x+y+z=α+β+tilt^2
  second : x*y+x*z+y*z=α*β-2*tilt*ν
  third : x*y*z=ν^2

variable {α β:k}
namespace Sec
variable (L:Sec α β)
def atX (t:k) := L.tilt*t+L.ν
def roots : List k := [L.x,L.y,L.z]
@[simp] theorem len : L.roots.length=3:=rfl

theorem factor (t:k) :
    raw t L.roots=curve α β t-(L.atX t)^2 := by
  simp only [roots,raw_cons,raw_nil,atX,curve]
  linear_combination - t^2 * L.first + t * L.second - L.third

theorem derivative (t:k) :
    slopeAt t L.roots=grad α β t - 2*L.tilt*L.atX t := by
  simp only [roots,slopeAt,raw_cons,raw_nil,grad,atX]
  linear_combination -2*t * L.first + L.second

theorem same [Infinite k] {L M:Sec α β} (ha:L.tilt=M.tilt) (hb:L.ν=M.ν) :
    L.roots.Perm M.roots:=by
  have h:∀t,raw t L.roots=raw t M.roots:=by
    intro t
    rw [L.factor,M.factor,atX,atX,ha,hb]
  have e:((L.roots:Multiset k).map fun x=>X-C x).prod=
      ((M.roots:Multiset k).map fun x=>X-C x).prod:=by
    apply Polynomial.funext
    intro t
    simpa [roots] using h t
  exact Quotient.exact (by simpa only [roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots e :
    (L.roots:Multiset k)=(M.roots:Multiset k))
end Sec

variable [DecidableEq k]
omit [DecidableEq k] in
theorem grad_ne (hα:α≠0) (hm:β≠0) (hl:α≠β) {t:k} (h:curve α β t=0) :
    grad α β t≠0:=by
  simp only [curve,mul_eq_zero,sub_eq_zero] at h
  rcases h with (h|h)|h <;> subst t

  · simpa [grad] using mul_ne_zero hα hm
  · rw [show grad α β α=α*(α-β) by unfold grad;ring]
    exact mul_ne_zero hα (sub_ne_zero.mpr hl)
  · rw [show grad α β β=β*(β-α) by unfold grad;ring]
    exact mul_ne_zero hm (sub_ne_zero.mpr hl.symm)

namespace Sec
variable (L:Sec α β) {t:k}

theorem on_curve :
    t∈L.roots ↔ (L.atX t)^2=curve α β t:=by rw [←raw_mem,L.factor,sub_eq_zero,eq_comm]

theorem touch (h:t∈L.roots) :
    grad α β t-2*L.tilt*L.atX t =
      if L.roots.count t=1 then residue t L.roots else 0 :=
  (L.derivative t).symm.trans (slope_hit h)

theorem branch (hα:α≠0) (hm:β≠0) (hl:α≠β) (h:t∈L.roots) (hu:L.atX t=0) :
    L.roots.count t=1 ∧ residue t L.roots=grad α β t:=by
  have he:=L.touch h
  have hz:=L.on_curve.mp h
  rw [hu,mul_zero,sub_zero] at he
  rw [hu,zero_pow (by decide)] at hz
  split at he
  · exact ⟨by assumption,he.symm⟩
  · exact False.elim (grad_ne hα hm hl hz.symm he)

end Sec
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Sec.factor
#print axioms DotsLift.CrossPrime.Triad.Sec.same
#print axioms DotsLift.CrossPrime.Triad.Sec.touch
#print axioms DotsLift.CrossPrime.Triad.Sec.branch
