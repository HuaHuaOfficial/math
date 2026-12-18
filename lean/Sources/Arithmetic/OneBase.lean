import AstraOneIndex
import AstraInertiaDelta

/-! The actual quadratic stabilizer and its two families of inertia. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob IntermediateField MulAction
open scoped Classical Topology Pointwise
variable {δ ω : ZI} {d p : ℕ} {g σ : GI}

def Localized (H : Subgroup GI) (ω : ZI) : Set H := {g | Away ω g.val}

theorem base_open (δ : ZI) : IsOpen (base δ : Set GI) := by
  let : TopologicalSpace ZI := ⊥
  let : DiscreteTopology ZI := ⟨rfl⟩
  let : ContinuousSMul GI ZI := integer_continuous
  exact stabilizer_isOpen GI δ

theorem outside_neg (hr : δ^2= -(d:ZI)) (h : g ∉ base δ) : g • δ= -δ :=
  (neg_sign hr g).resolve_left h

theorem outside_mul (hr : δ^2= -(d:ZI)) (hg : g ∉ base δ) (hσ : σ ∉ base δ) :
    g*σ ∈ base δ := by
  change (g*σ) • δ=δ
  rw [mul_smul,outside_neg hr hσ,smul_neg,outside_neg hr hg,neg_neg]

theorem base_normal (hr : δ^2= -(d:ZI)) : (base δ).Normal := by
  constructor
  intro x hx y
  change x • δ=δ at hx
  change (y*x*y⁻¹) • δ=δ
  rw [mul_smul,mul_smul]
  have h : x • (y⁻¹ • δ)=y⁻¹ • δ := by
    rcases neg_sign hr y⁻¹ with h|h <;> simp only [h,smul_neg,hx]
  rw [h,smul_inv_smul]

theorem omega_fixed (hw : 2*ω=1+δ) (hg : g ∈ base δ) : g • ω=ω := by
  have h := congrArg (fun x : ZI => g • x) hw
  change g • (2*ω)=g • (1+δ) at h
  rw [i_mul,show g • (2:ZI)=2 from i_nat _ 2,smul_add,smul_one,
    show g • δ=δ from hg,←hw] at h
  exact mul_left_cancel₀ (by norm_num : (2:ZI)≠0) h

theorem omega_other (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (hg : g ∉ base δ) : g • ω=1-ω := by
  have h := congrArg (fun x : ZI => g • x) hw
  change g • (2*ω)=g • (1+δ) at h
  rw [i_mul,show g • (2:ZI)=2 from i_nat _ 2,smul_add,smul_one,outside_neg hr hg] at h
  apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
  linear_combination h + hw

theorem local_stable (hw : 2*ω=1+δ) : Stable (Localized (base δ) ω) := by
  intro g x hx
  have hh := away_conj (show Away ω x.val from hx) g.val
  rw [omega_fixed hw g.property] at hh
  exact hh

theorem local_layers {K : IntermediateField ℚ AA} [NumberField K] {r w : 𝓞 K}
    (hK : Module.finrank ℚ K=2) (hp : d.Prime) (hm : d%8=7)
    (hr : r^2= -(d:𝓞 K)) (hw : 2*w=1+r)
    (hbase : K=fixedField (base δ)) :
    HasLayers (Localized (base δ) (algebraMap (𝓞 K) ZI w)) := by
  intro N ho
  let V := N.map (base δ).subtype
  have hv : IsOpen (V : Set GI) := (base_open δ).isOpenMap_subtype_val _ ho
  have hle : K ≤ fixedField V := by
    rw [hbase]
    intro x hx
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨y,_,rfl⟩
    exact (mem_fixedField_iff _ _).mp hx y.val y.property
  obtain ⟨φ,hc,hn,hi⟩ := open_layer hK hp hm hr hw hv hle
  let j : N →* V := ((base δ).subtype.comp N.subtype).codRestrict V
    (fun n => ⟨_,n.property,rfl⟩)
  have hj : Continuous j :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨φ.comp j,hc.comp hj,?_,fun n h => hi _ h⟩
  intro he
  apply hn
  apply MonoidHom.ext
  rintro ⟨_,x,hx,rfl⟩
  exact DFunLike.congr_fun he (⟨x,hx⟩ : N)

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.local_layers
#print axioms G5.AstraOnePlace.local_stable

