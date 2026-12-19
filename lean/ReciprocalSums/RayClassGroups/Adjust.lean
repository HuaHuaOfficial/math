import ReciprocalSums.RayClassGroups.Move
import ReciprocalSums.RayClassGroups.Real

/-!
# Eliminating the dyadic sign by a rational transfer

At a fixed prime over two every residual inertia value is the sign on i.
All other primes over two are obtained by conjugation. The sign cannot
survive the rational realness theorem since the transfer kills conjugation.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField MulAction
open scoped Classical Pointwise Topology
variable {i : ZI} {B : Type*} [CommGroup B]

theorem imag_pair (hi : i^2= -1) (g : GI) : g • i=i ∨ g • i= -i :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [←i_pow,hi,smul_neg,smul_one])

theorem imag_ne (hi : i^2= -1) : -i≠i := by
  intro he
  have hn : i=0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ZI)≠0)
    linear_combination -he
  rw [hn] at hi
  norm_num at hi

theorem sign_at_i [TopologicalSpace B] (hi : i^2= -1) {v : B} (hv : v*v=1) :
    ∃ F : GI →* B, Continuous F ∧ (∀ g : GI, g • i=i → F g=1) ∧
      (∀ g : GI, g • i= -i → F g=v) := by
  let f := fun g : GI => if g • i=i then (1:B) else v
  have hm (x y : GI) : f (x*y)=f x*f y := by
    rcases imag_pair hi x with hx|hx <;> rcases imag_pair hi y with hy|hy <;>
      simp only [f,mul_smul,hy,hx,smul_neg,neg_neg,imag_ne hi,↓reduceIte,mul_one,one_mul,hv]
  let F : GI →* B := ⟨⟨f,by simp [f]⟩,hm⟩
  refine ⟨F,?_,fun g h => ite_eq_left h,
    fun g h => ite_eq_right (fun he => imag_ne hi (h.symm.trans he))⟩
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_const_nhds.congr'
  filter_upwards [integer_stable i g] with x hx
  change f g=f x
  simp only [f,hx]

theorem odd_i (hi : i^2= -1) {p : ℕ} (hp : ¬p∣2) {g : GI} (h : AtInertia p g) :
    g • i=i := by
  apply h.cyclotomic hp 2
  rw [show 2^2=2*2 by rfl,pow_mul,hi]
  norm_num

variable {r n : ℕ} [hr : Fact r.Prime] {c : GI}

theorem remove_dyadic (hr8 : r%8=1) (hdiv : 2^(n+1)∣r-1)
    (hi : i^2= -1) (hci : c • i= -i) (hc₂ : c^2=1)
    (Y : GI →* Digit n) (hc : Continuous Y) (hy : Y c=1)
    (ho : ∀ p : ℕ, p.Prime → p≠r → ¬p∣2 → ∀ g : GI, AtInertia p g → Y g=1)
    (hY : ∀ g : GI, AtInertia 2 g → g • i=i → Y g=1) :
    ∀ g : GI, AtInertia 2 g → Y g=1 := by
  obtain ⟨t,ht,hf⟩ := G5.RootChar.gaussian_inertia hi hci
  have hv : Y t*Y t=1 := by
    rw [←sq,←map_pow]
    exact hY _ ht.sq (by rw [sq,mul_smul,hf,smul_neg,hf,neg_neg])
  obtain ⟨Q,hQ,hP,ht⟩ := ht
  obtain ⟨F,hF,h₀,h₁⟩ := sign_at_i hi hv
  have same (g : GI) (hg : AtInertia 2 g) : Y g=F g := by
    obtain ⟨u,hu⟩ := move_inertia (Q:=Q) hg
    let z := u*g*u⁻¹
    rw [←character_conj Y u,←character_conj F u]
    rcases imag_pair hi z with he|he
    · exact (hY z ⟨Q,hQ,hP,hu⟩ he).trans (h₀ z he).symm
    have h : Y (z*t)=1 := hY _ ⟨Q,hQ,hP,InQ.mul hu ht⟩
      (by rw [mul_smul,hf,smul_neg,he,neg_neg])
    rw [map_mul] at h
    exact (mul_right_cancel (h.trans hv.symm)).trans (h₁ z he).symm

  have hI : ∀ x ∈ Outside r, (Y/F) x=1 := by
    rintro x ⟨p,hp,hne,hx⟩
    rw [MonoidHom.div_apply,div_eq_one]
    by_cases h2 : p∣2
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2] at hx
      exact same x hx
    exact (ho p hp hne h2 x hx).trans (h₀ x (odd_i hi h2 hx)).symm
  have hyc := tame_real hr8 hdiv (Y/F) (hc.div' hF) hI hc₂
  rw [MonoidHom.div_apply,hy,h₁ c hci,div_eq_one] at hyc
  intro g hg
  rw [same g hg]
  rcases imag_pair hi g with h|h
  · exact h₀ g h
  exact (h₁ g h).trans hyc.symm

end ReciprocalSums.RayClassGroups
