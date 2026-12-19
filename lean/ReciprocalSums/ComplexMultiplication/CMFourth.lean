import ReciprocalSums.LocalFields.OneDisk

/-! Compare the two small cyclotomic layers of the absolute
Frobenius with the radical in the opposed residue test. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace
open scoped Classical

def Signed (q n : ℕ) : Prop := (q:ZMod (2^n))=1 ∨ (q:ZMod (2^n))= -1

theorem signed_iff (q n : ℕ) :
    Signed q n ↔ digits n (q:ℤ_[2])=1 ∨ digits n (q:ℤ_[2])= -1 := by
  rw [map_natCast]
  rfl

variable {d q : ℕ} {δ ω : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω) (hr : δ^2= -(d:ZI)) [hq : Fact q.Prime] (ho : ¬q∣2)
  {g : GI} (hg : AbsoluteFrob q g)

include A hr ho hg in
theorem signed_switch (n : ℕ) :
    shave n (A.realChar hr g)=1 ↔ Signed q (n+2) := by
  rw [A.realLevel_iff,realLevel_sign,cyc_frob hq.out ho hg,signed_iff]

include A hr ho hg in
theorem root_of_two (h3 : Signed q 3) : g • A.z=A.z :=
  (A.realChar_first hr g).mp ((signed_switch A hr ho hg 1).mpr h3)

include A hr ho hg in
theorem fourth_test (h3 : Signed q 3) :
    ∃ t : ZMod q, t^2=2 ∧ (IsSquare (2+t) ↔ Signed q 4) := by
  have hz := root_of_two A hr ho hg h3
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hg.field
  obtain ⟨t,ht⟩ := ReciprocalSums.Selmer.fixed_of_frobenius (show ρ A.z^q=ρ A.z by rw [←hρ,hz])
  have ht2 : t^2=2 := by
    apply (ZMod.castHom (dvd_refl q) k).injective
    rw [map_pow,ht,←map_pow,A.z_sq,map_ofNat,map_ofNat]
  have ht0 : (2:ZMod q)+t≠0 := by
    have h₂ : (2:ZMod q)≠0 := by
      simpa using mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp ho
    intro e
    apply h₂
    linear_combination (2-t)*e + ht2
  obtain ⟨w,hw⟩ := ZI_pow (p:=2) (2+A.z)
  have he : g • w=w ↔ IsSquare (2+t) := by
    apply residue_square ρ hρ ho _ _ ht0
    · rw [hw,smul_add,show g • (2:ZI)=2 from i_nat _ 2,hz]
    rw [map_add,map_ofNat,ht,←map_pow,hw,map_add,map_ofNat]
  exact ⟨t,ht2,he.symm.trans ((A.realChar_second hr hw g).symm.trans
    (signed_switch A hr ho hg 2))⟩

include A hr ho in
theorem opposed_at {a b : ℤ} (hf : Opposed q a b) (h3 : Signed q 3) :
    ∃ t : ZMod q, t^2=2 ∧ (a:ZMod q)+b*t≠0 ∧
      (IsSquare ((a:ZMod q)+b*t) ↔ ¬ Signed q 4) := by
  obtain ⟨Q,hQ,hc⟩ := prime_above hq.out
  obtain ⟨σ,hσ⟩ := abs_frob_at (p:=q) Q
  have hσ' : AbsoluteFrob q σ := ⟨Q,hQ,hc,hσ⟩
  obtain ⟨t,ht,he⟩ := fourth_test A hr ho hσ' h3
  obtain ⟨hu,hv⟩ := hf t ht
  exact ⟨t,ht,hu,hv.trans (not_congr he)⟩

end ReciprocalSums.CMCharacters
