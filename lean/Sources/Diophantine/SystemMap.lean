import DotsPrimarySystem

/-! Functoriality of the arithmetic Selmer quotient. Both the global
and all local homomorphisms are required, with their actual action and
localization compatibilities. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology

structure Map (D E : System) where
  f : D.A →+ E.A
  g : ∀ v, D.B v →+ E.B v
  eq : ∀ σ P, f (D.ρ σ P) = E.ρ σ (f P)
  eqv : ∀ v σ P, g v (D.ρv v σ P) = E.ρv v σ (g v P)
  map : ∀ v P, E.r v (f P) = g v (D.r v P)

namespace Map
variable {D E F : System} (a : Map D E)

def push : D.cycles →+ E.cycles where
  toFun x := ⟨fun σ => a.f (x.val σ), by
    refine ⟨?_,?_,?_,?_⟩
    · intro σ τ
      dsimp only
      rw [x.property.1,map_add,a.eq]
    · filter_upwards [x.property.2.1] with σ h
      exact (congrArg a.f h).trans (map_zero _)
    · obtain ⟨n,hn⟩ := mem_primaryComponent.mp x.property.2.2.1
      apply mem_primaryComponent.mpr
      refine ⟨n,?_⟩
      ext σ
      rw [Pi.smul_apply,←map_nsmul,show (2:ℕ)^n • x.val σ = 0 from congrFun hn σ,map_zero]
      rfl
    intro v
    obtain ⟨P,hP⟩ := x.property.2.2.2 v
    exact ⟨a.g v P,fun σ => by rw [a.map,←hP,map_sub,a.eqv]⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

theorem push_apply (x : D.cycles) (σ : Γ ℚ) : (a.push x).val σ = a.f (x.val σ) := rfl

theorem push_zero (x : D.cycles) (hx : D.cls x = 0) : E.cls (a.push x) = 0 := by
  obtain ⟨P,hP,he⟩ := (D.cls_zero x).mp hx
  refine (E.cls_zero _).mpr ⟨a.f P,?_,?_⟩
  · obtain ⟨n,hn⟩ := mem_primaryComponent.mp hP
    exact mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hn,map_zero]⟩
  ext σ
  rw [push_apply,←he]
  change E.ρ σ (a.f P) - a.f P = a.f (D.ρ σ P - P)
  rw [map_sub,a.eq]

def onSel : D.Sel →+ E.Sel :=
  QuotientAddGroup.lift _ (E.cls.comp a.push)
    (fun x h => a.push_zero x ((QuotientAddGroup.eq_zero_iff x).mpr h))

theorem onSel_cls (x : D.cycles) : a.onSel (D.cls x) = E.cls (a.push x) := rfl

theorem onSel_eq {b : Map D E} (h : ∀ P, a.f P = b.f P) : a.onSel = b.onSel := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨f,rfl⟩ := D.cls_surj x
  exact congrArg E.cls (Subtype.ext (funext fun _ => h _))

def comp (b : Map E F) : Map D F where
  f := b.f.comp a.f
  g v := (b.g v).comp (a.g v)
  eq σ P := by rw [AddMonoidHom.comp_apply,a.eq,b.eq,AddMonoidHom.comp_apply]
  eqv v σ P := by rw [AddMonoidHom.comp_apply,a.eqv,b.eqv,AddMonoidHom.comp_apply]
  map v P := by rw [AddMonoidHom.comp_apply,b.map,a.map,AddMonoidHom.comp_apply]

theorem onSel_comp (b : Map E F) (x : D.Sel) :
    (a.comp b).onSel x = b.onSel (a.onSel x) := by
  obtain ⟨f,rfl⟩ := D.cls_surj x
  rfl

theorem multiple {n : ℕ} (a : Map D D) (h : ∀ P, a.f P = n • P) (x : D.Sel) :
    a.onSel x = n • x := by
  obtain ⟨f,rfl⟩ := D.cls_surj x
  rw [onSel_cls,←map_nsmul]
  exact congrArg D.cls (Subtype.ext (funext fun _ => h _))

theorem add_eq_multiple {n : ℕ} (a b : Map D D) (h : ∀ P, a.f P + b.f P = n • P) (x : D.Sel) :
    a.onSel x + b.onSel x = n • x := by
  obtain ⟨f,rfl⟩ := D.cls_surj x
  rw [onSel_cls,onSel_cls,←map_add,←map_nsmul]
  exact congrArg D.cls (Subtype.ext (funext fun _ => h _))

end Map
end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.Map.onSel_cls
#print axioms DotsCurve.Center.System.Map.onSel_comp
#print axioms DotsCurve.Center.System.Map.add_eq_multiple
