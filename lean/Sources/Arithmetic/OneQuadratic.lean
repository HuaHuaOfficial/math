import AstraOneMoved

/-! A nontrivial continuous quadratic character killing the specified
inertias on every finite layer, from an actual geometric square root. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField AstraFrob IntermediateField Filter
open scoped Classical Topology
variable {N : Subgroup GI} {z : ZI} {d : ℕ}

abbrev Bit := Multiplicative (ZMod 2)

def flip : Bit := Multiplicative.ofAdd 1

theorem flip_ne : flip ≠ 1 := by decide

theorem flip_mul : flip*flip=1 := by decide

theorem bit_sq (b : Bit) : b^2=1 := by
  revert b
  decide

theorem bit_eq {b : Bit} (h : b≠1) : b=flip := by
  revert h
  revert b
  decide

theorem root_character (hz : ∀ g ∈ N, g • z^2=z^2) (hn : ∃ g ∈ N, g • z≠z) :
    ∃ φ : N →* Bit, Continuous φ ∧ φ≠1 ∧ ∀ g : N, g.val • z=z → φ g=1 := by
  let F : N → Bit := fun g => if g.val • z=z then 1 else flip
  have hs (g : N) : g.val • z=z ∨ g.val • z= -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←i_pow,hz _ g.property])
  obtain ⟨τ,hτ,ht⟩ := hn
  have hne : -z ≠ z := fun e => ht (((hs ⟨τ,hτ⟩).resolve_left ht).trans e)
  have hm (g h : N) : F (g*h)=F g * F h := by
    rcases hs g with hg|hg <;> rcases hs h with hh|hh <;>
      simp only [F,Subgroup.coe_mul,mul_smul,hh,hg,smul_neg,neg_neg,hne,
        ↓reduceIte,mul_one,one_mul,flip_mul]
  let φ : N →* Bit := ⟨⟨F,by simp [F]⟩,hm⟩
  refine ⟨φ,?_,?_,fun g h => ite_eq_left h⟩
  · apply continuous_iff_continuousAt.mpr
    intro g
    have he : ∀ᶠ h : N in 𝓝 g, h.val • z=g.val • z :=
      continuous_subtype_val.continuousAt.eventually (integer_stable z g.val)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with h hh
    change F g=F h
    rw [show F h = F g by simp only [F,hh]]
  intro h
  have h₁ : F ⟨τ,hτ⟩=1 := DFunLike.congr_fun h _
  exact flip_ne ((ite_eq_right ht : F ⟨τ,hτ⟩=flip).symm.trans h₁)

theorem open_layer {K : IntermediateField ℚ AA} [NumberField K] {δ ω : 𝓞 K}
    (hK : Module.finrank ℚ K=2) (hp : d.Prime) (hm : d%8=7)
    (hr : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ) (ho : IsOpen (N : Set GI))
    (hle : K ≤ fixedField N) :
    ∃ φ : N →* Bit, Continuous φ ∧ φ≠1 ∧
      ∀ g : N, Away (algebraMap (𝓞 K) ZI ω) g.val → φ g=1 := by
  obtain ⟨z,hz,hn,hu⟩ := moved hK hp hm hr hw ho hle
  obtain ⟨φ,hφ,hne,h⟩ := root_character hz hn
  exact ⟨φ,hφ,hne,fun g hg => h g (hu g.val g.property hg)⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.root_character
#print axioms G5.AstraOnePlace.open_layer

