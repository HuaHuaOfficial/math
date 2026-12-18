import AstraOneRealSign
import AstraOneLocal

/-! A normalized character on the two dyadic inertia groups is
the real cyclotomic coordinate with opposite signs at the two places. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

namespace OneSide
variable {δ ω : ZI} {d : ℕ} [hn : (base δ).Normal] (A : OneSide δ ω)
  {Q : Ideal ZI} [hQ : Q.IsPrime] {x : base δ}

theorem character_first (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ)
    (hq : ω∈Q) (hx : x ∈ localInertia Q (base δ)) :
    A.character x=A.realChar hr x.val := by
  have h : Away (1-ω) x.val :=
    ⟨Q,inferInstance,Or.inr (by rw [sub_sub_cancel];exact hq),hx⟩
  have he : A.ψ (adj _ A.c x)=1 := A.kill _ (away_other hr hw A.outside h)
  rw [character,anti_apply,A.realChar_val,he,div_one,mul_one]

theorem character_second (hr : δ^2= -(d:ZI)) (hq : 1-ω∈Q)
    (hx : x ∈ localInertia Q (base δ)) :
    A.character x=(A.realChar hr x.val)⁻¹ := by
  have he : A.ψ x=1 := A.kill x ⟨Q,inferInstance,Or.inr hq,hx⟩
  rw [character,anti_apply,A.realChar_val,he,one_div,one_mul]

theorem character_inertia [CharP (ZI ⧸ Q) 2] (hm : d%8=7)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (hx : x ∈ localInertia Q (base δ)) :
    A.character x=if ω∈Q then A.realChar hr x.val else (A.realChar hr x.val)⁻¹ := by
  split
  · exact A.character_first hr hw ‹_› hx
  rename_i hq
  have h2 : (2:ZI)∈Q := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_ofNat]
    exact CharP.cast_eq_zero (ZI ⧸ Q) 2)
  have h : ω*(1-ω) ∈ Q := Q.mem_of_dvd (omega_mod2 hm hr hw) h2
  exact A.character_second hr ((hQ.mem_or_mem h).resolve_left hq) hx

theorem character_kernel [CharP (ZI ⧸ Q) 2] (hm : d%8=7)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (hx : x ∈ localInertia Q (base δ)) (n : ℕ) :
    shave n (A.character x)=1 ↔ digits (n+2) (cyc x.val).val=1 ∨
      digits (n+2) (cyc x.val).val= -1 := by
  rw [←realLevel_sign,←A.realLevel_iff hr,A.character_inertia hm hr hw hx]
  split
  · rfl
  rw [map_inv,inv_eq_one]

theorem character_fixed [CharP (ZI ⧸ Q) 2] (hm : d%8=7)
    (hr : δ^2= -(d:ZI)) (hw : 2*ω=1+δ) (hx : x ∈ localInertia Q (base δ)) :
    A.character x=1 ↔ (cyc x.val).val=1 ∨ (cyc x.val).val= -1 := by
  constructor
  · intro he
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [one_pow]
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have h := (sign_iff (cyc x.val) n).mpr
      ((A.character_kernel hm hr hw hx n).mp (by rw [he,map_one]))
    rw [map_one]
    exact lower_unity (by omega : n≤n+3) h
  intro h
  apply Multiplicative.toAdd.injective
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change digits n (A.character x).toAdd=digits n 0
  rw [map_zero]
  exact congrArg Multiplicative.toAdd ((A.character_kernel hm hr hw hx n).mpr (by
    rcases h with h|h <;> simp [h]))

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.OneSide.character_inertia
#print axioms G5.AstraOnePlace.OneSide.character_kernel
#print axioms G5.AstraOnePlace.OneSide.character_fixed
