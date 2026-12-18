import AstraOneBit

/-! The anti-invariant character is onto on the inertia at each
dyadic prime separately.  The prime is an arbitrary absolute prime. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal MulAction AstraFrob AstraRay AstraTate Filter
open scoped Classical Topology

def localInertia (Q : Ideal ZI) (H : Subgroup GI) : Subgroup H where
  carrier := {g | ∀ x, Ideal.Quotient.mk Q (g.val • x)=Ideal.Quotient.mk Q x}
  one_mem' := by simp
  mul_mem' := fun hx hy => atInertia_mul Q hx hy
  inv_mem' := by
    intro g hg x
    have he := hg (g.val⁻¹ • x)
    rw [smul_inv_smul] at he
    exact he.symm

theorem inertia_closed (Q : Ideal ZI) (H : Subgroup GI) :
    IsClosed (localInertia Q H : Set H) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  change ¬∀ x, Ideal.Quotient.mk Q (g.val • x)=Ideal.Quotient.mk Q x at hg
  push Not at hg
  obtain ⟨x,hx⟩ := hg
  have he : ∀ᶠ h : H in 𝓝 g, h.val • x=g.val • x :=
    continuous_subtype_val.continuousAt.eventually (integer_stable x g.val)
  filter_upwards [he] with h hh
  intro hm
  exact hx (hh ▸ (show Ideal.Quotient.mk Q (h.val • x)=Ideal.Quotient.mk Q x from hm x))

theorem inertia_at_flip {p : ℕ} {r : ZI} (hp : p.Prime) (hr : r^2=(p:ZI))
    (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) p] :
    ∃ g : GI, (∀ x, Ideal.Quotient.mk Q (g • x)=Ideal.Quotient.mk Q x) ∧ g • r= -r := by
  have : CompactSpace (stabilizer GI r) :=
    isCompact_iff_compactSpace.mp ((base r).isClosed_of_isOpen (base_open r)).isCompact
  obtain ⟨τ,ht⟩ := root_flip hp hr
  obtain ⟨u,hu⟩ := inertia_adjust (stabilizer GI r) Q τ
    (fun _ hx => residue_sign hp hr ht hx Q)
  refine ⟨τ*u.val,hu,?_⟩
  rw [mul_smul,show u.val • r = r from u.property,ht]

variable {δ ω : ZI} {d : ℕ}

theorem omega_mod2 (hm : d%8=7) (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) :
    (2:ZI) ∣ ω*(1-ω) := by
  obtain ⟨c,hc⟩ : ∃ c : ℕ, d+1=8*c := ⟨(d+1)/8,by omega⟩
  have hi : (d:ZI)+1=8*(c:ZI) := by exact_mod_cast hc
  refine ⟨c,?_⟩
  apply mul_left_cancel₀ (by norm_num : (4:ZI)≠0)
  linear_combination -(2*ω + δ - 1)*hw - hr + hi

theorem OneSide.dyadic_onto [hN : (base δ).Normal] (A : OneSide δ ω)
    (hd : d.Prime) (hm : d%8=7) (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (Q : Ideal ZI) [Q.IsPrime] [CharP (ZI ⧸ Q) 2] :
    Function.Surjective (A.character.comp (localInertia Q (base δ)).subtype) := by
  have : CompactSpace (base δ) := isCompact_iff_compactSpace.mp
    ((base δ).isClosed_of_isOpen (base_open δ)).isCompact
  have : CompactSpace (localInertia Q (base δ)) :=
    isCompact_iff_compactSpace.mp (inertia_closed Q (base δ)).isCompact
  obtain ⟨g,hg,h⟩ := inertia_at_flip Nat.prime_two A.z_sq Q
  have hg' : AtInertia 2 g := ⟨Q,inferInstance,inferInstance,hg⟩
  have hb := (split_inertia hd hr hw (omega_mod2 hm hr hw) Nat.prime_two (by omega) hg').1
  let x : localInertia Q (base δ) := ⟨⟨g,hb⟩,hg⟩
  exact onto_unit (s:=x) _ (A.continuous_character.comp continuous_subtype_val)
    (A.unit_of_flip hr x.val h)

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.inertia_at_flip
#print axioms G5.AstraOnePlace.OneSide.dyadic_onto

