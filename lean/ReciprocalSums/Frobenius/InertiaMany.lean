import ReciprocalSums.Frobenius.InertiaKernel
import ReciprocalSums.Frobenius.InertiaDelta

/-! Independent inertia switches at finitely many odd rational primes. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction
open scoped Classical Pointwise commutatorElement
variable {d q : ℕ} {Δ w t : ZI}

def Tested (d : ℕ) (q : ℕ) : Prop := q.Prime ∧ ¬q∣2 ∧ q≠d

theorem negate_one (hd : d.Prime) (hΔ : Δ^2= -(d:ZI)) (hw : w^2=Δ)
    (ht : t^4=2) (hq : Tested d q) :
    ∃ g ∈ dyadicKernel (base Δ), g • t=t ∧ g • w=w ∧
      ∀ r : ℕ, r.Prime → ∀ x : ZI, x^2=(r:ZI) →
        g • x=if r=q then -x else x := by
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (q:ZI)
  obtain ⟨g,hg,hgz⟩ := inertia_flip hq.1 hz
  have hg' : g • w=w := by
    have he : w^(2^2:ℕ)= -(d:ZI) := by rw [show 2^2=2*2 by rfl,pow_mul,hw,hΔ]
    apply hg.roots hq.2.1 ((Nat.prime_dvd_prime_iff_eq hq.1 hd).not.mpr hq.2.2) 2
    · rw [he,neg_dvd]
    rw [he,smul_neg,i_nat]
  have gb : g ∈ base Δ := by
    change g • Δ=Δ
    rw [←hw,i_pow,hg']
  refine ⟨g,inertia_mem_kernel gb hq.1 hq.2.1 hg,?_,hg',?_⟩
  · apply hg.rational hq.2.1 hq.2.1 2
    simpa using ht
  intro r hr x hx
  split_ifs with he
  · subst r
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hz.symm) with rfl|h
    · exact hgz
    rw [h,smul_neg,hgz]
  exact hg.rational hq.2.1 ((Nat.prime_dvd_prime_iff_eq hq.1 hr).not.mpr (Ne.symm he)) 1 hx

theorem negate_many (hd : d.Prime) (hΔ : Δ^2= -(d:ZI)) (hw : w^2=Δ)
    (ht : t^4=2) (S : Finset ℕ) (hS : ∀ q ∈ S, Tested d q) :
    ∃ g ∈ dyadicKernel (base Δ), g • t=t ∧ g • w=w ∧
      ∀ r : ℕ, r.Prime → ∀ x : ZI, x^2=(r:ZI) →
        g • x=if r ∈ S then -x else x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,(dyadicKernel _).one_mem,one_smul _ _,one_smul _ _,by simp⟩
  | @insert q S hq ih =>
    obtain ⟨g,hg,hgt,hgw,hg'⟩ := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
    obtain ⟨u,hu,hut,huw,hu'⟩ := negate_one hd hΔ hw ht (hS q (Finset.mem_insert_self _ _))
    refine ⟨g*u,(dyadicKernel _).mul_mem hg hu,by rw [mul_smul,hut,hgt],
      by rw [mul_smul,huw,hgw],?_⟩
    intro r hr x hx
    rw [mul_smul,hu' r hr x hx]
    by_cases he : r=q
    · subst r
      simp [smul_neg,hg' q hr x hx,hq]
    simp [he,hg' r hr x hx]

end ReciprocalSums.Frobenius
