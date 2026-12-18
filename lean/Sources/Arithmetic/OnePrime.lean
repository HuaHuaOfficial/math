import AstraOneBase

/-! At every prime outside the discriminant, inertia lies inside
the quadratic stabilizer.  At two its label is determined by ω. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob MulAction
open scoped Classical Topology Pointwise
variable {δ ω : ZI} {d p : ℕ} {g σ : GI}

theorem split_inertia (hd : d.Prime) (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (ha : (2:ZI) ∣ ω*(1-ω)) (hp : p.Prime) (hne : p≠d)
    (hg : AtInertia p g) : g ∈ base δ ∧ (Away ω g ∨ Away (1-ω) g) := by
  by_cases h2 : p ∣ 2
  · have h₂ := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    obtain ⟨Q,hQ,hc,he⟩ := hg
    have h2Q : (2:ZI) ∈ Q := by
      rw [←Ideal.Quotient.eq_zero_iff_mem,map_ofNat]
      exact CharP.cast_eq_zero (ZI ⧸ Q) 2
    constructor
    · by_contra hout
      have h := Ideal.Quotient.eq.mp (he ω)
      rw [omega_other hr hw hout] at h
      apply hQ.ne_top
      apply (Ideal.eq_top_iff_one _).mpr
      rw [show (1:ZI)=1-ω-ω+2*ω by ring]
      exact Q.add_mem h (Q.mul_mem_right _ h2Q)
    rcases hQ.mem_or_mem (Q.mem_of_dvd ha h2Q) with hi|hi
    · exact Or.inr ⟨Q,hQ,Or.inr (by rwa [sub_sub_cancel]),he⟩
    exact Or.inl ⟨Q,hQ,Or.inr hi,he⟩
  refine ⟨?_,Or.inl (away_odd h2 hg ω)⟩
  apply hg.root h2 (mt (Nat.prime_dvd_prime_iff_eq hp hd).mp hne)
  · exact ⟨-δ,by rw [mul_neg,←sq,hr,neg_neg]⟩
  rw [hr,smul_neg,i_nat]

theorem away_other (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (hσ : σ ∉ base δ) (hg : Away (1-ω) g) :
    Away ω (σ*g*σ⁻¹) := by
  have h := away_conj hg σ
  rwa [smul_sub,smul_one,omega_other hr hw hσ,sub_sub_cancel] at h

theorem biconj_in (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (hσ : σ ∉ base δ) (hg : g ∈ base δ) :
    σ⁻¹*g*σ ∈ base δ ∧
      (Away (1-ω) g → Away ω (σ⁻¹*g*σ)) := by
  have hσ' : σ⁻¹ ∉ base δ := mt (base δ).inv_mem_iff.mp hσ
  exact ⟨by simpa using (base_normal hr).conj_mem _ hg σ⁻¹,
    fun h => by simpa using away_other hr hw hσ' h⟩

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.split_inertia
#print axioms G5.AstraOnePlace.away_other

