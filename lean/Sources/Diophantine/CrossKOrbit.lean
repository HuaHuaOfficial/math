import DotsCrossKPrimary
import DotsCharacterSystems
import DotsConjugateSites

/-! Change the chosen local embedding on the actual cocycle,
including its coboundary, before untwisting. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Γ Ω Quad resGal closureMap)
open DotsCurve (Site atSite placeMap)
open G5.CTSk DotsCurve.Center DotsCurve.Tower WeierstrassCurve
open scoped Classical

theorem rotate_system {D:System} (F : D.cycles) (v : Site) (a : Γ ℚ) :
    ∃ P : D.B v, ∀ g : Γ (atSite v),
      D.ρv v g P - P = D.r v (D.ρ a⁻¹ (F.val (twistedRes v a g))) := by
  obtain ⟨P,hP⟩ := F.property.2.2.2 v
  let X := D.ρ a⁻¹ (F.val a)
  refine ⟨P-D.r v X,fun g => ?_⟩
  let r := resGal (placeMap v) g
  let t := twistedRes v a g
  have he : t*a = a*r := by change a*r*a⁻¹*a=a*r; group
  have hu : a⁻¹*t = r*a⁻¹ := by change a⁻¹*(a*r*a⁻¹) = _; group
  have hv : D.ρ t (F.val a) + F.val t = D.ρ a (F.val r) + F.val a :=
    (F.property.1 t a).symm.trans ((congrArg F.val he).trans (F.property.1 a r))
  have hh := congrArg (D.ρ a⁻¹) hv
  rw [map_add,map_add,←D.mul a⁻¹ t,hu,D.mul,←D.mul a⁻¹ a,inv_mul_cancel,D.one] at hh
  have h₁ : D.ρ a⁻¹ (F.val t) = F.val r + X - D.ρ r X := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact hh
  rw [map_sub,sub_sub_sub_comm,hP,←D.equiv v g X]
  change D.r v (F.val r) - (D.r v (D.ρ r X) - D.r v X) = D.r v (D.ρ a⁻¹ (F.val t))
  rw [h₁,map_sub,map_add]
  abel

variable {α β : ℚ} {χ : Quad ℚ}

def place (α β : ℚ) (v : Site) (a : Γ ℚ) : Geom α β →+ Geom (placeMap v α) (placeMap v β) :=
  ((diagram α β).r v).comp ((diagram α β).ρ a⁻¹)

theorem place_injective (α β : ℚ) (v : Site) (a : Γ ℚ) :
    Function.Injective (place α β v a) := by
  have hin : Function.Injective ((diagram α β).r v) := by
    intro x y e
    change specialize (tri α β) (atSite v) x = specialize (tri α β) (atSite v) y at e
    cases x <;> cases y
    · rfl
    · cases e
    · cases e
    erw [specialize_some,specialize_some,Affine.Point.some.injEq] at e
    rw [Affine.Point.some.injEq]
    exact ⟨(closureMap (placeMap v)).injective e.1,(closureMap (placeMap v)).injective e.2⟩
  intro x y e
  have hi : (diagram α β).ρ a⁻¹ x=(diagram α β).ρ a⁻¹ y := hin e
  have h := congrArg ((diagram α β).ρ a) hi
  rw [←(diagram α β).mul,←(diagram α β).mul,mul_inv_cancel,
    (diagram α β).one,(diagram α β).one] at h
  exact h

theorem place_act (v : Site) (a : Γ ℚ) (g : Γ (atSite v)) (P : Geom α β) :
    place α β v a (act (stable α β) (twistedRes v a g) P) =
      act (stable (placeMap v α) (placeMap v β)) g (place α β v a P) := by
  let D := diagram α β
  change D.r v (D.ρ a⁻¹ (D.ρ (twistedRes v a g) P)) = D.ρv v g (D.r v (D.ρ a⁻¹ P))
  rw [←D.mul,show a⁻¹*twistedRes v a g = resGal (placeMap v) g*a⁻¹ by
    change a⁻¹*(a*resGal (placeMap v) g*a⁻¹) = _; group,D.mul,D.equiv]

def AtSite (v : Site) (a : Γ ℚ) (F : Γ ℚ → Geom α β) : Prop :=
  ∃ P : Geom (placeMap v α) (placeMap v β), ∀ g : Γ (atSite v),
    act (stable (placeMap v α) (placeMap v β)) g P-P =
      place α β v a (F (twistedRes v a g))

theorem AtSite.regular (v : Site) (a : Γ ℚ) (F : (diagram α β).cycles) :
    AtSite (α:=α) (β:=β) v a F.val := rotate_system F v a

theorem AtSite.sub {v : Site} {a : Γ ℚ} {F G : Γ ℚ → Geom α β}
    (h : AtSite v a F) (h' : AtSite v a G) : AtSite v a (F-G) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := h'
  refine ⟨P-Q,fun g => ?_⟩
  change (diagram α β).ρv v g (P-Q) - _ = _
  rw [map_sub,sub_sub_sub_comm,Pi.sub_apply,map_sub]
  exact congrArg₂ (·-·) (hP g) (hQ g)

theorem local_twist (v : Site) (a : Γ ℚ) (F : ((diagram α β).twist χ).cycles) :
    ∃ P : Geom (placeMap v α) (placeMap v β), ∀ g : Γ (atSite v),
      χ (resGal (placeMap v) g)=1 →
      act (stable (placeMap v α) (placeMap v β)) g P-P =
      place α β v a (F.val (twistedRes v a g)) := by
  obtain ⟨P₀,hP⟩ := rotate_system F v a
  let D := diagram α β
  let P : D.B v := P₀
  let T : Γ ℚ → D.A := F.val
  have hh (g : Γ (atSite v)) (e : χ (resGal (placeMap v) g)=1) :
      D.ρv v g P-P =
      D.r v (System.twistOp (χ a⁻¹) (D.ρ a⁻¹) (T (twistedRes v a g))) := by
    have h := hP g
    change System.twistOp (χ (resGal (placeMap v) g)) (D.ρv v g) P-P = _ at h
    rw [System.twistOp,ite_eq_left e] at h
    exact h
  by_cases ha : χ a⁻¹=1
  · refine ⟨P,fun g e => ?_⟩
    have h := hh g e
    rw [System.twistOp,ite_eq_left ha] at h
    exact h
  refine ⟨-P,fun g e => ?_⟩
  have h := hh g e
  rw [System.twistOp,ite_eq_right ha,AddMonoidHom.neg_apply,map_neg] at h
  change D.ρv v g (-P) - -P = D.r v (D.ρ a⁻¹ (T (twistedRes v a g)))
  rw [map_neg,neg_sub_neg]
  exact (neg_sub _ _).symm.trans (neg_eq_iff_eq_neg.mpr h)

theorem AtSite.twisted (v : Site) (a : Γ ℚ) (F : ((diagram α β).twist χ).cycles)
    (h : ∀ g : Γ (atSite v), χ (resGal (placeMap v) g)=1) :
    AtSite (α:=α) (β:=β) v a F.val := by
  obtain ⟨P,hP⟩ := local_twist v a F
  exact ⟨P,fun g => hP g (h g)⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.rotate_system
#print axioms DotsLift.CrossPrime.Triad.place_injective
#print axioms DotsLift.CrossPrime.Triad.place_act
#print axioms DotsLift.CrossPrime.Triad.AtSite.regular
#print axioms DotsLift.CrossPrime.Triad.AtSite.sub
#print axioms DotsLift.CrossPrime.Triad.local_twist
#print axioms DotsLift.CrossPrime.Triad.AtSite.twisted
