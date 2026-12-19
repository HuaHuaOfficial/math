import ReciprocalSums.LocalFields.OnePrime
import ReciprocalSums.LocalFields.OneExtend
import ReciprocalSums.Sieve.RootCharClassify

/-! A quadratic character confined to a single dyadic place cannot
be invariant under the other coset unless it is trivial. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius
open scoped Classical Topology
variable {δ ω : ZI} {d : ℕ}

theorem invariant_trivial (hd : d.Prime) (hd2 : ¬d ∣ 2)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (ha : (2:ZI) ∣ ω*(1-ω))
    (φ : base δ →* Bit) (hc : Continuous φ)
    (hi : ∀ i ∈ Localized (base δ) ω, φ i=1)
    (hf : ∀ u ∉ base δ, ∀ (x : base δ) (hx : u*x.val*u⁻¹ ∈ base δ),
      φ ⟨_,hx⟩=φ x) : φ=1 := by
  let := base_normal hr
  obtain ⟨i,hi'⟩ := ZI_pow (p:=2) (-1)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) 2
  obtain ⟨u,hu,hδ,hu',_⟩ := inertia_delta hd hd2 hr hi' hz
  have hd0 : d ≠ 0 := hd.ne_zero
  have hn : u ∉ base δ := by
    intro h
    have he : -δ=δ := hδ.symm.trans h
    have h0 : δ=0 := by
      apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
      linear_combination -he
    rw [h0] at hr
    norm_num at hr
    exact hd0 hr
  have hn' : u⁻¹ ∉ base δ := mt (base δ).inv_mem_iff.mp hn
  have hcomm (x : base δ) (hx : u⁻¹*x.val*u ∈ base δ) :
      φ ⟨_,hx⟩=φ x := by
    have h := hf u⁻¹ hn' x
    simp only [inv_inv] at h
    exact h hx
  have hs : φ ⟨_,outside_mul hr hn hn⟩=1 := by
    apply hi
    change Away ω (u*u)
    rw [←sq]
    exact away_odd hd2 hu.sq ω
  obtain ⟨ψ,hψ,huψ,hres⟩ := extend_killing hn (fun x hx => outside_mul hr hx hn)
    (base_open δ) φ hc hcomm hs
  have hkill (p : ℕ) (hp : p.Prime) (hne : p≠d) (g : GI) (hg : AtInertia p g) :
      ψ g=1 := by
    obtain ⟨hx,he⟩ := split_inertia hd hr hw ha hp hne hg
    refine (hres ⟨g,hx⟩).trans ?_
    rcases he with h|h
    · exact hi _ h
    have hw' := away_other hr hw hn h
    have hv : u*g*u⁻¹ ∈ base δ := (base_normal hr).conj_mem _ hx _
    exact (hf u hn ⟨g,hx⟩ hv).symm.trans (hi _ hw')
  have hh := G5.RootChar.one_prime_test_trivial ψ hψ hd hd2 hkill
    (i*δ) (by rw [mul_pow,hr,hi'];ring)
    u hu (by rw [i_mul,hu',hδ,mul_neg]) huψ
  exact MonoidHom.ext fun y => (hres y).symm.trans (hh _)

end ReciprocalSums.OnePlace
