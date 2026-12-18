import AstraOneDigits

/-! The first digit of the genuine anti-invariant character is
precisely the action on a square root of two. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField AstraFrob AstraRay AstraTate Filter
open scoped Classical Topology

theorem sign_on {G : Type*} [Group G] [TopologicalSpace G]
    (f : G →* GI) (hf : Continuous f) {z : ZI}
    (hz : ∀ g : G, f g • z^2=z^2) :
    ∃ φ : G →* Bit, Continuous φ ∧ ∀ g, φ g=1 ↔ f g • z=z := by
  by_cases h : ∀ g : G, f g • z=z
  · exact ⟨1,continuous_const,fun g => iff_of_true rfl (h g)⟩
  push Not at h
  let F : G → Bit := fun g => if f g • z=z then 1 else flip
  have hs (g : G) : f g • z=z ∨ f g • z= -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←i_pow,hz])
  obtain ⟨τ,ht⟩ := h
  have hne : -z ≠ z := fun e => ht (((hs τ).resolve_left ht).trans e)
  have hm (g h : G) : F (g*h)=F g * F h := by
    rcases hs g with hg|hg <;> rcases hs h with hh|hh <;>
      simp only [F,map_mul,mul_smul,hh,hg,smul_neg,neg_neg,hne,
        ↓reduceIte,mul_one,one_mul,flip_mul]
  let φ : G →* Bit := ⟨⟨F,by simp [F]⟩,hm⟩
  refine ⟨φ,?_,fun g => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro g
    have he : ∀ᶠ h : G in 𝓝 g, f h • z=f g • z :=
      hf.continuousAt.eventually (integer_stable z (f g))
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with h hh
    change F g=F h
    simp only [F,hh]
  change F g=1 ↔ _
  by_cases he : f g • z=z <;> simp [F,he,flip_ne]

theorem fixed_twin {z : ZI} {c : GI} (hc : c^2=1) (hz : z^2=2) :
    c • z=z := by
  rcases root_sign (p:=2) hz c with h|h
  · exact h
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (2+z)
  have he : (w*(c • w))^2=z^2 := by
    rw [mul_pow,←i_pow,hw,smul_add,show c • (2:ZI)=2 from i_nat _ 2,h]
    linear_combination -2 * hz
  have ha : c • (w*(c • w))=w*(c • w) := by
    rw [i_mul,←mul_smul,←sq,hc,one_smul,mul_comm]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
  · rwa [he] at ha
  rwa [he,smul_neg,neg_inj] at ha

namespace OneSide
variable {δ ω : ZI} {d : ℕ} [hN : (base δ).Normal]
    (A : OneSide δ ω)

theorem z_ne : A.z≠0 := by
  intro e
  have h := A.z_sq
  rw [e] at h
  norm_num at h

theorem realChar_first (hr : δ^2= -(d:ZI)) (x : GI) :
    low (A.realChar hr x)=1 ↔ x • A.z=A.z := by
  obtain ⟨φ,hφ,he⟩ := sign_on (z:=A.z) (MonoidHom.id GI) continuous_id
    (fun g => by rw [A.z_sq];exact i_nat _ 2)
  have hh : (shave 1).comp (A.realChar hr)=φ := by
    apply A.realChar_match hr
    · exact hφ
    · intro g h
      apply (he g).mpr
      rcases h with ⟨_,p,_,ho,hi⟩|h
      · exact hi.rational ho ho 1 A.z_sq
      rw [show g=A.c from h]
      exact fixed_twin A.involution A.z_sq
    apply bit_eq
    exact fun h => RootChar.neg_root_ne A.z_ne (A.gz.symm.trans ((he _).mp h))
  exact (congrArg (· = (1:Bit)) (DFunLike.congr_fun hh x)).to_iff.trans (he x)

theorem first (hr : δ^2= -(d:ZI)) (x : base δ) :
    low (A.character x)=1 ↔ x.val • A.z=A.z := by
  rw [←A.realChar_first hr,A.realChar_val,character,anti_apply,map_mul,map_div]
  have h (a b : Bit) : a/b=a*b := by revert a b;decide
  rw [h]

theorem unit_of_flip (hr : δ^2= -(d:ZI)) (x : base δ) (h : x.val • A.z= -A.z) :
    IsUnit (A.character x).toAdd := by
  have he : low (A.character x)=flip := bit_eq
    (fun hu => RootChar.neg_root_ne A.z_ne (h.symm.trans ((A.first hr x).mp hu)))
  exact unit_digit (congrArg Multiplicative.toAdd he)

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.first
#print axioms G5.AstraOnePlace.OneSide.unit_of_flip

