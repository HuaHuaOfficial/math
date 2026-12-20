import ReciprocalSums.RayClassGroups.Support

/-!
# The base layer is the geometric radical of a primary generator
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace Ideal NumberField
open scoped Classical Pointwise
variable {H : Subgroup GI} {s : H} {z π : ZI}

theorem primary_seed (hπ : (8:ZI)∣π-1) (hz : z^2=π) (hn : z≠0)
    (hf : ∀ x : H, x.val • π=π) (hs : s.val • z= -z) :
    ∃ ψ : H →* Digit 1, Continuous ψ ∧ ψ s=Multiplicative.ofAdd 1 ∧
      Supported π ψ ∧ ∀ x : H, ψ x=1 ↔ x.val • z=z := by
  let φ : H →* Digit 0 := 1
  have hc : Continuous φ := continuous_const
  have h₀ : φ s=Multiplicative.ofAdd 1 := by
    change (1:Digit 0)=Multiplicative.ofAdd 1
    decide
  have he (x : H) : x.val • z^2=z^2 := by rw [hz,hf x]
  obtain ⟨ψ,hψ,hs',hk⟩ := root_digit (u:=1) (z:=z) hc h₀ hn one_ne_zero
    (by rw [one_pow,one_mul,he s]) (fun x _ => ⟨he x,smul_one _⟩) (by simpa using hs)
  have hh (x : H) : ψ x=1 ↔ x.val • z=z := by simp [hk,φ]
  refine ⟨ψ,hψ,hs',?_,hh⟩
  rintro x ⟨Q,hQ,hp,ht⟩
  have hq : (1:ZI)∉Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hzn : z∉Q := fun h => hp (hz ▸ Q.pow_mem_of_mem h 2 (by decide))
  apply (hh x).mpr
  apply select_half hQ ht hq (smul_one _) hzn (he x)
  rw [one_mul,one_pow,hz]
  exact dvd_trans (show (4:ZI)∣8 from ⟨2,by norm_num⟩) hπ

end ReciprocalSums.RayClassGroups
