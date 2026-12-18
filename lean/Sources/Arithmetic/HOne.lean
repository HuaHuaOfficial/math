import AstraGeometric

/-!
# Continuous H¹ of the geometric point group

We equip the geometric points with the discrete topology.  A cocycle is
locally constant precisely when it vanishes on a neighbourhood of one.
This lets the additive quotient use the Krull topology without installing
any ad hoc topology on other occurrences of the point group.
-/
noncomputable section
namespace AstraSelmer
open DotsCurve WeierstrassCurve Filter
open scoped Classical Topology
variable {k : Type} [Field k] {m : k}

def actHom (m : k) (σ : Γ k) : Geom m →+ Geom m where
  toFun := act m σ
  map_zero' := rfl
  map_add' := act_add σ

@[simp] theorem act_neg (σ : Γ k) (P : Geom m) : act m σ (-P) = -act m σ P :=
  map_neg (actHom m σ) P
@[simp] theorem act_sub (σ : Γ k) (P Q : Geom m) : act m σ (P-Q) = act m σ P - act m σ Q :=
  map_sub (actHom m σ) P Q

theorem act_stabilizer (P : Geom m) : ∀ᶠ σ : Γ k in 𝓝 1, act m σ P = P := by
  cases P with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | some x y h =>
    have op (z : Ω k) : ∀ᶠ σ : Γ k in 𝓝 1, σ z=z :=
      (stabilizer_isOpen_of_isIntegral (K:=k) z).mem_nhds
        (MulAction.stabilizer (Γ k) z).one_mem
    filter_upwards [op x,op y] with σ hx hy
    rw [act_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

def continuousZ (m : k) : AddSubgroup (Γ k → Geom m) where
  carrier := {f | (∀ σ τ : Γ k, f (σ*τ) = act m σ (f τ) + f σ) ∧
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

abbrev ZOne (m : k) := ↥(continuousZ m)

theorem cocycle (f : ZOne m) (σ τ : Γ k) :
    f.val (σ*τ) = act m σ (f.val τ) + f.val σ := f.property.1 σ τ

theorem continuous_near_one (f : ZOne m) : ∀ᶠ σ : Γ k in 𝓝 1, f.val σ = 0 := f.property.2

theorem cocycle_locally_constant (f : ZOne m) (σ : Γ k) :
    ∀ᶠ τ : Γ k in 𝓝 σ, f.val τ=f.val σ := by
  have hc : Tendsto (fun τ : Γ k => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ k => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (continuous_near_one f)] with τ hτ
  have h := cocycle f σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left,hτ,act_zero,zero_add] at h
  exact h

def boundary (m : k) : Geom m →+ ZOne m where
  toFun P := ⟨fun σ => act m σ P - P,by
    constructor
    · intro σ τ
      dsimp only
      rw [act_mul,act_sub]
      abel
    filter_upwards [act_stabilizer P] with σ hσ
    exact sub_eq_zero.mpr hσ⟩
  map_zero' := Subtype.ext (funext fun σ => sub_self (0 : Geom m))
  map_add' P Q := by
    apply Subtype.ext
    funext σ
    change act m σ (P+Q) - (P+Q) = act m σ P - P + (act m σ Q - Q)
    rw [act_add,sub_add_sub_comm]

@[simp] theorem boundary_apply (P : Geom m) (σ : Γ k) :
    (boundary m P).val σ = act m σ P-P := rfl

abbrev HOne (m : k) := ZOne m ⧸ (boundary m).range
def cl (m : k) : ZOne m →+ HOne m := QuotientAddGroup.mk' _

theorem cl_zero_iff (f : ZOne m) :
    cl m f = 0 ↔ ∃ P : Geom m, ∀ σ, act m σ P-P=f.val σ := by
  change QuotientAddGroup.mk f = (0 : HOne m) ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_range]
  exact exists_congr (fun P => ⟨fun h σ => congrFun (congrArg Subtype.val h) σ,
    fun h => Subtype.ext (funext h)⟩)

@[simp] theorem cl_boundary (P : Geom m) : cl m (boundary m P) = 0 :=
  (cl_zero_iff _).mpr ⟨P,fun _ => rfl⟩

theorem cl_surjective : Function.Surjective (cl m) := by
  intro x
  exact QuotientAddGroup.induction_on x (fun f => ⟨f,rfl⟩)

end AstraSelmer
#print axioms AstraSelmer.cocycle_locally_constant
#print axioms AstraSelmer.cl_zero_iff
#print axioms AstraSelmer.cl_surjective
