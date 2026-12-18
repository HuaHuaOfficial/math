import AstraCTCurve

/-!
Continuous first cohomology of the geometric points, for every rational
Weierstrass model. The general construction uses the Krull topology on
the absolute Galois group and the discrete topology on the coefficients.
Adapted from AstraHOne.lean and AstraHRes.lean.
-/
noncomputable section
namespace G5.CTSk
open WeierstrassCurve AstraSelmer Filter
open scoped Classical Topology

section Cohomology
variable {k : Type} [Field k] {V : Affine (Ω k)} {h : Stable V}

def act (h : Stable V) (σ : Γ k) : V.Point → V.Point :=
  onPoints σ.toRingHom (h σ)
@[simp] theorem act_zero (σ : Γ k) : act h σ 0 = 0 := rfl
@[simp] theorem act_some (σ : Γ k) {x y : Ω k} (hx : V.Nonsingular x y) :
    act h σ (.some x y hx) =
      .some (σ x) (σ y) ((nonsingular σ.toRingHom x y (h σ)).mpr hx) := rfl
theorem act_mul (σ τ : Γ k) (P : V.Point) :
    act h (σ*τ) P = act h σ (act h τ P) := by cases P <;> rfl
theorem act_add (σ : Γ k) (P Q : V.Point) :
    act h σ (P+Q) = act h σ P + act h σ Q := onPoints_add _ _ P Q

def actHom (h : Stable V) (σ : Γ k) : V.Point →+ V.Point where
  toFun := act h σ
  map_zero' := rfl
  map_add' := act_add σ

@[simp] theorem act_neg (σ : Γ k) (P : V.Point) : act h σ (-P) = -act h σ P :=
  map_neg (actHom h σ) P
@[simp] theorem act_sub (σ : Γ k) (P Q : V.Point) : act h σ (P-Q) = act h σ P - act h σ Q :=
  map_sub (actHom h σ) P Q

theorem act_stabilizer (h : Stable V) (P : V.Point) : ∀ᶠ σ : Γ k in 𝓝 1, act h σ P = P := by
  cases P with
  | zero => exact Eventually.of_forall (fun _ => rfl)
  | some x y h =>
    have op (z : Ω k) : ∀ᶠ σ : Γ k in 𝓝 1, σ z=z :=
      (stabilizer_isOpen_of_isIntegral (K:=k) z).mem_nhds
        (MulAction.stabilizer (Γ k) z).one_mem
    filter_upwards [op x,op y] with σ hx hy
    erw [act_some,Affine.Point.some.injEq]
    exact ⟨hx,hy⟩

def continuousZ (h : Stable V) : AddSubgroup (Γ k → V.Point) where
  carrier := {f | (∀ σ τ : Γ k, f (σ*τ) = act h σ (f τ) + f σ) ∧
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

abbrev ZOne (h : Stable V) := ↥(continuousZ h)

theorem cocycle (f : ZOne h) (σ τ : Γ k) :
    f.val (σ*τ) = act h σ (f.val τ) + f.val σ := f.property.1 σ τ

theorem continuous_near_one (f : ZOne h) : ∀ᶠ σ : Γ k in 𝓝 1, f.val σ = 0 := f.property.2

theorem cocycle_locally_constant (f : ZOne h) (σ : Γ k) :
    ∀ᶠ τ : Γ k in 𝓝 σ, f.val τ=f.val σ := by
  have hc : Tendsto (fun τ : Γ k => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ k => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  filter_upwards [hc.eventually (continuous_near_one f)] with τ hτ
  have h := cocycle f σ (σ⁻¹ * τ)
  rw [mul_inv_cancel_left,hτ,act_zero,zero_add] at h
  exact h

def boundary (h : Stable V) : V.Point →+ ZOne h where
  toFun P := ⟨fun σ => act h σ P - P,by
    constructor
    · intro σ τ
      dsimp only
      rw [act_mul,act_sub]
      abel
    filter_upwards [act_stabilizer h P] with σ hσ
    exact sub_eq_zero.mpr hσ⟩
  map_zero' := Subtype.ext (funext fun σ => sub_self (0 : V.Point))
  map_add' P Q := by
    apply Subtype.ext
    funext σ
    change act h σ (P+Q) - (P+Q) = act h σ P - P + (act h σ Q - Q)
    rw [act_add,sub_add_sub_comm]

@[simp] theorem boundary_apply (P : V.Point) (σ : Γ k) :
    (boundary h P).val σ = act h σ P-P := rfl

abbrev HOne (h : Stable V) := ZOne h ⧸ (boundary h).range
def cl (h : Stable V) : ZOne h →+ HOne h := QuotientAddGroup.mk' _

theorem cl_zero_iff (f : ZOne h) :
    cl h f = 0 ↔ ∃ P : V.Point, ∀ σ, act h σ P-P=f.val σ := by
  change QuotientAddGroup.mk f = (0 : HOne h) ↔ _
  rw [QuotientAddGroup.eq_zero_iff,AddMonoidHom.mem_range]
  exact exists_congr (fun P => ⟨fun h σ => congrFun (congrArg Subtype.val h) σ,
    fun h => Subtype.ext (funext h)⟩)

@[simp] theorem cl_boundary (P : V.Point) : cl h (boundary h P) = 0 :=
  (cl_zero_iff _).mpr ⟨P,fun _ => rfl⟩

theorem cl_surjective : Function.Surjective (cl h) := by
  intro x
  exact QuotientAddGroup.induction_on x (fun f => ⟨f,rfl⟩)

end Cohomology
end G5.CTSk
#print axioms G5.CTSk.cocycle_locally_constant
#print axioms G5.CTSk.cl_zero_iff
#print axioms G5.CTSk.cl_surjective
