import AstraJGeom

/-!
# Continuous H¹ of the geometric point group

We equip the geometric points with the discrete topology.  A cocycle is
locally constant precisely when it vanishes on a neighbourhood of one.
This lets the additive quotient use the Krull topology without installing
any ad hoc topology on other occurrences of the point group.
-/
noncomputable section
namespace AstraJ
open AstraSelmer WeierstrassCurve Filter
open scoped Classical Topology
variable {k : Type} [Field k] {m D : k}

def actHom (m D : k) (σ : Γ k) : Geom m D →+ Geom m D where
  toFun := act m D σ
  map_zero' := rfl
  map_add' := act_add σ

@[simp] theorem act_neg (σ : Γ k) (P : Geom m D) : act m D σ (-P) = -act m D σ P :=
  map_neg (actHom m D σ) P
@[simp] theorem act_sub (σ : Γ k) (P Q : Geom m D) : act m D σ (P-Q) = act m D σ P - act m D σ Q :=
  map_sub (actHom m D σ) P Q

theorem act_stabilizer (P : Geom m D) : ∀ᶠ σ : Γ k in 𝓝 1, act m D σ P = P := by
  cases P with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | some x y h =>
    have op (z : Ω k) : ∀ᶠ σ : Γ k in 𝓝 1, σ z=z :=
      (stabilizer_isOpen_of_isIntegral (K:=k) z).mem_nhds
        (MulAction.stabilizer (Γ k) z).one_mem
    filter_upwards [op x,op y] with σ hx hy
    rw [act_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

def continuousZ (m D : k) : AddSubgroup (Γ k → Geom m D) where
  carrier := {f | (∀ σ τ : Γ k, f (σ*τ) = act m D σ (f τ) + f σ) ∧
    (∀ᶠ σ : Γ k in 𝓝 1, f σ=0)}
  zero_mem' := ⟨fun σ τ => (zero_add _).symm,Eventually.of_forall (fun _ => rfl)⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    constructor
    · intro σ τ
      simp only [Pi.add_apply,hf,hg,act_add]
      abel
    filter_upwards [hf',hg'] with σ fσ gσ
    rw [Pi.add_apply,fσ,gσ,zero_add]
  neg_mem' := by
    rintro f ⟨hf,hf'⟩
    constructor
    · intro σ τ
      simp only [Pi.neg_apply,hf,act_neg]
      abel
    filter_upwards [hf'] with σ fσ
    rw [Pi.neg_apply,fσ,neg_zero]

abbrev ZOne (m D : k) := ↥(continuousZ m D)

theorem cocycle (f : ZOne m D) (σ τ : Γ k) :
    f.val (σ*τ) = act m D σ (f.val τ) + f.val σ := f.property.1 σ τ

theorem continuous_near_one (f : ZOne m D) : ∀ᶠ σ : Γ k in 𝓝 1, f.val σ = 0 := f.property.2

theorem cocycle_locally_constant (f : ZOne m D) (σ : Γ k) :
    ∀ᶠ τ : Γ k in 𝓝 σ, f.val τ=f.val σ := by
  have hc : Tendsto (fun τ : Γ k => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ k => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (continuous_near_one f)] with τ hτ
  have h := cocycle f σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left,hτ,act_zero,zero_add] at h
  exact h

def boundary (m D : k) : Geom m D →+ ZOne m D where
  toFun P := ⟨fun σ => act m D σ P - P,by
    constructor
    · intro σ τ
      dsimp only
      rw [act_mul,act_sub]
      abel
    filter_upwards [act_stabilizer P] with σ hσ
    exact sub_eq_zero.mpr hσ⟩
  map_zero' := Subtype.ext (funext fun σ => sub_self (0 : Geom m D))
  map_add' P Q := by
    apply Subtype.ext
    funext σ
    change act m D σ (P+Q) - (P+Q) = act m D σ P - P + (act m D σ Q - Q)
    rw [act_add,sub_add_sub_comm]

@[simp] theorem boundary_apply (P : Geom m D) (σ : Γ k) :
    (boundary m D P).val σ = act m D σ P-P := rfl

abbrev HOne (m D : k) := ZOne m D ⧸ (boundary m D).range
def cl (m D : k) : ZOne m D →+ HOne m D := QuotientAddGroup.mk' _

theorem cl_zero_iff (f : ZOne m D) :
    cl m D f = 0 ↔ ∃ P : Geom m D, ∀ σ, act m D σ P-P=f.val σ := by
  change QuotientAddGroup.mk f = (0 : HOne m D) ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_range]
  exact exists_congr (fun P => ⟨fun h σ => congrFun (congrArg Subtype.val h) σ,
    fun h => Subtype.ext (funext h)⟩)

@[simp] theorem cl_boundary (P : Geom m D) : cl m D (boundary m D P) = 0 :=
  (cl_zero_iff _).mpr ⟨P,fun _ => rfl⟩

theorem cl_surjective : Function.Surjective (cl m D) := by
  intro x
  exact QuotientAddGroup.induction_on x (fun f => ⟨f,rfl⟩)

end AstraJ
#print axioms AstraJ.cocycle_locally_constant
#print axioms AstraJ.cl_zero_iff
#print axioms AstraJ.cl_surjective
