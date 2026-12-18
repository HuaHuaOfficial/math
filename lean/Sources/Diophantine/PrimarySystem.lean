import DotsPatchPlaces
import DotsTateMaps

/-! CP108. Global and local diagrams for a genuine primary Selmer group.
A cocycle takes values in the two-primary geometric points. The local
primitive, in contrast, can be any geometric point. This distinction is
also enforced in the quotient, where only primary boundaries vanish. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology

structure System where
  A : Type
  [add : AddCommGroup A]
  ρ : Γ ℚ → A →+ A
  one : ∀ x, ρ 1 x = x
  mul : ∀ σ τ x, ρ (σ*τ) x = ρ σ (ρ τ x)
  stable : ∀ x, ∀ᶠ σ : Γ ℚ in 𝓝 1, ρ σ x = x
  B : Site → Type
  [locAdd : ∀ v, AddCommGroup (B v)]
  ρv : ∀ v, Γ (atSite v) → B v →+ B v
  onev : ∀ v x, ρv v 1 x = x
  mulv : ∀ v σ τ x, ρv v (σ*τ) x = ρv v σ (ρv v τ x)
  r : ∀ v, A →+ B v
  equiv : ∀ v σ x, r v (ρ (resGal (placeMap v) σ) x) = ρv v σ (r v x)

attribute [instance] System.add System.locAdd
namespace System
variable (D : System)

def locallySplit (f : Γ ℚ → D.A) : Prop :=
  ∀ v, ∃ P : D.B v, ∀ σ, D.ρv v σ P - P = D.r v (f (resGal (placeMap v) σ))

def cycles : AddSubgroup (Γ ℚ → D.A) where
  carrier := {f | (∀ σ τ, f (σ*τ) = D.ρ σ (f τ) + f σ) ∧
      (∀ᶠ σ in 𝓝 1, f σ=0) ∧ f ∈ primaryComponent (Γ ℚ → D.A) 2 ∧ D.locallySplit f}
  zero_mem' := by
    refine ⟨fun σ τ => ?_,Eventually.of_forall fun _ => rfl,
      (primaryComponent _ 2).zero_mem, fun v => ⟨0,fun σ => ?_⟩⟩ <;> simp
  add_mem' := by
    rintro f g ⟨hf,hf',ht,hv⟩ ⟨hg,hg',hu,hw⟩
    refine ⟨?_,?_,(primaryComponent _ 2).add_mem ht hu,?_⟩
    · intro σ τ
      simp only [Pi.add_apply,hf,hg,map_add]
      abel
    · filter_upwards [hf',hg'] with σ h₁ h₂
      rw [Pi.add_apply, h₁, h₂, zero_add]
    intro v
    obtain ⟨P,hP⟩ := hv v
    obtain ⟨Q,hQ⟩ := hw v
    exact ⟨P+Q,fun σ => by rw [Pi.add_apply,map_add,map_add,←hP,←hQ];abel⟩
  neg_mem' := by
    rintro f ⟨hf,hf',ht,hv⟩
    refine ⟨?_,?_,(primaryComponent _ 2).neg_mem ht,?_⟩
    · intro σ τ
      simp only [Pi.neg_apply,hf,map_neg]
      abel
    · filter_upwards [hf'] with σ h₁
      rw [Pi.neg_apply,h₁,neg_zero]
    intro v
    obtain ⟨P,hP⟩ := hv v
    exact ⟨-P,fun σ => by rw [Pi.neg_apply,map_neg,map_neg,←hP];abel⟩

def diff : D.A →+ (Γ ℚ → D.A) where
  toFun P σ := D.ρ σ P - P
  map_zero' := funext fun σ => by simp
  map_add' P Q := by
    ext σ
    simp only [map_add,Pi.add_apply]
    abel

theorem diff_cycle {P : D.A} (hp : P ∈ primaryComponent D.A 2) : D.diff P ∈ D.cycles := by
  refine ⟨?_,?_,?_,?_⟩
  · intro σ τ
    change D.ρ (σ*τ) P - P = D.ρ σ (D.ρ τ P-P) + (D.ρ σ P-P)
    rw [D.mul,map_sub];abel
  · filter_upwards [D.stable P] with σ h
    exact sub_eq_zero.mpr h
  · obtain ⟨n,hn⟩ := mem_primaryComponent.mp hp
    exact mem_primaryComponent.mpr ⟨n,by rw [←map_nsmul,hn,map_zero]⟩
  intro v
  refine ⟨D.r v P, fun σ => ?_⟩
  change _ = D.r v (D.ρ _ P-P)
  rw [map_sub,D.equiv]

abbrev bounds := ((primaryComponent D.A 2).map D.diff).addSubgroupOf D.cycles
abbrev Sel := ↥D.cycles ⧸ D.bounds
def cls : D.cycles →+ D.Sel := QuotientAddGroup.mk' D.bounds

theorem cls_zero (f : D.cycles) : D.cls f = 0 ↔
    ∃ P : D.A, P ∈ primaryComponent D.A 2 ∧ D.diff P = f.val := by
  change QuotientAddGroup.mk f = (0 : D.Sel) ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_map

theorem cls_surj : Function.Surjective D.cls := fun x =>
  QuotientAddGroup.induction_on x fun f => ⟨f,rfl⟩

theorem primary : TwoPrimary D.Sel := by
  intro x
  obtain ⟨f,rfl⟩ := D.cls_surj x
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
  have he : (2:ℕ)^n • f = 0 := Subtype.ext hn
  exact ⟨n,by rw [←map_nsmul,he,map_zero]⟩

scoped instance selmerModule : Module ℤ_[2] D.Sel := primaryModule D.primary

end System
end DotsCurve.Center
#print axioms DotsCurve.Center.System.diff_cycle
#print axioms DotsCurve.Center.System.cls_zero
#print axioms DotsCurve.Center.System.primary
