import ReciprocalSums.ComplexMultiplication.CMChoose
import ReciprocalSums.ComplexMultiplication.CMJoint
import ReciprocalSums.Sieve.RootIdealCompare

/-! The selected companion forces a primitive square modulo 16
in exactly the cases where the rational prime is not signed modulo 16. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Selmer
open scoped Classical

variable {q d h : ℕ} [hq : Fact q.Prime] {χ : Quad ℚ} {S : Finset ℕ}
  {A B : ℤ} {t : ℤ_[2]}

theorem precise_square (hχ : Cuts (-(d:ℚ)) χ)
    (hd : d.Prime) (hm : d%16=7) (hsel : Selected d S) (hS : q ∈ S)
    (hA : ¬(q:ℤ)∣A) (hB : ¬(q:ℤ)∣B)
    (hc : IsCoprime A B) (hh : Odd h) (hx : A^2+(d:ℤ)*B^2=(q:ℤ)^h)
    (ht : t^2= -(d:ℤ_[2])) (h3 : Signed q 3) :
    (digits 4 ((A:ℤ_[2])+B*t))^2=1 ↔ ¬Signed q 4 := by
  obtain ⟨a,b,ha,_,ha4,hb4,hf⟩ := hsel
  obtain ⟨_,ho,_,_,hop⟩ := hf q hS
  obtain ⟨δ,ω,hn,hr,⟨L⟩⟩ := exists_side hχ hd (by omega)
  obtain ⟨C,s,hg,hs,_,hy,hC,hT⟩ := choose_sign ho hA hB hc hx ht a
  have he : a%4=1 := ha4
  have hi := G5.RootIdealQR.norm_reciprocity hm ((signed_mod8 _).mp h3) hh he ha hy hC hT
  have hC' := (ZMod.intCast_zmod_eq_zero_iff_dvd C q).not.mpr hC
  rw [hg,square_generator hm hy hh h3 hs ha hb4,←hi]
  exact ratio_opposed L hr ho ha hop hy hh hC' hT h3

end ReciprocalSums.CMCharacters
