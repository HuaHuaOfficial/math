import AstraInertiaRoots
import AstraInertiaQuartic

/-! At d the inertia square negates √Δ with Δ²=-d.
    The same inertia permits a commutator over Q(Δ) negating 2^(1/4). -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement
variable {d : ℕ} {Δ i s t w : ZI}

theorem inertia_delta (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI)) (hi : i^2= -1)
    (hs : s^2=2) :
    ∃ u : GI, AtInertia d u ∧ u • Δ= -Δ ∧ u • i=i ∧ u • s=s := by
  have hr : (i*Δ)^2=(d:ZI) := by rw [mul_pow,hΔ,hi];ring
  obtain ⟨u,hu,h⟩ := inertia_flip hd hr
  have h₁ : u • i=i := hu.cyclotomic ho 2 (by
    rw [show 2^2=2*2 by rfl,pow_mul,hi];norm_num)
  have h₂ : u • s=s := hu.rational ho ho 1 (by simpa)
  refine ⟨u,hu,?_,h₁,h₂⟩
  rw [i_mul,h₁,← mul_neg] at h
  exact mul_left_cancel₀ (show i≠0 by intro e;rw [e] at hi;norm_num at hi) h

theorem inertia_delta_square {u : GI} (hi : i^2= -1) (hw : w^2=Δ)
    (hΔ : u • Δ= -Δ) (hu : u • i=i) : u^2 • w= -w := by
  have he : (u • w)^2=(i*w)^2 := by rw [← i_pow,hw,hΔ,mul_pow,hi,hw,neg_one_mul]
  have ht : i*(i*w)= -w := by rw [←mul_assoc,←sq,hi,neg_one_mul]
  rw [sq,mul_smul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · rw [h,i_mul,hu,h,ht]
  rw [h,smul_neg,i_mul,hu,h,mul_neg,neg_neg,ht]

abbrev base (Δ : ZI) : Subgroup GI := stabilizer GI Δ

theorem adjusted {u : GI} (hΔ : Δ^2= -(d:ZI))
    (hu : u • Δ= -Δ) (hui : u • i=i) (hus : u • s=s) (g : GI) :
    ∃ v ∈ base Δ, v • i=g • i ∧ v • s=g • s := by
  rcases neg_sign hΔ g with hg|hg
  · exact ⟨g,hg,rfl,rfl⟩
  refine ⟨g*u,?_,?_,?_⟩
  · change (g*u) • Δ=Δ
    rw [mul_smul,hu,smul_neg,hg,neg_neg]
  · rw [mul_smul,hui]
  rw [mul_smul,hus]

theorem comm_delta (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI))
    (hi : i^2= -1) (hs : s^2=2) (ht : t^2=s) :
    ∃ g ∈ ⁅base Δ,base Δ⁆, g • t= -t := by
  obtain ⟨u,_,hu,hui,hus⟩ := inertia_delta hd ho hΔ hi hs
  obtain ⟨⟨a,_,ha⟩,b,hb,hbs⟩ := switch_pair hi hs
  obtain ⟨a',ha',_,ha's⟩ := adjusted hΔ hu hui hus a
  obtain ⟨b',hb',hb'i,hb's⟩ := adjusted hΔ hu hui hus b
  exact ⟨⁅a'⁻¹,b'⁻¹⁆,Subgroup.commutator_mem_commutator
    ((base Δ).inv_mem ha') ((base Δ).inv_mem hb'),
    quartic_comm hi ht (ha's.trans ha) (hb'i.trans hb) (hb's.trans hbs)⟩

end G5.AstraFrob
#print axioms G5.AstraFrob.inertia_delta_square
#print axioms G5.AstraFrob.comm_delta

