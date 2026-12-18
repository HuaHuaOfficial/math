import AstraOneCyclotomic
import AstraOneUnitsPower

/-! Real cyclotomic levels and the precise order of the switch. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

theorem cyc_frob {p : ℕ} {g : GI} (hp : p.Prime) (ho : ¬p∣2)
    (hg : AbsoluteFrob p g) : (cyc g).val=p := by
  obtain ⟨k,hk,hc,ρ,hρ⟩ := hg.field
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨v,hv⟩ := integral_unity (by positivity : 0<2^n)
  have hn : ¬p∣2^n := mt hp.dvd_of_dvd_pow ho
  have h := AstraSelmer.reduce_primitive ρ (mt (CharP.cast_eq_zero_iff k p _).mp hn) hv
  have he : (ρ v)^(digits n (cyc g).val).val=(ρ v)^p := by
    rw [←map_pow,←power_of_cyc hv.pow_eq_one,hρ]
  have hh := (h.isOfFinOrder (by positivity : 2^n≠0)).pow_eq_pow_iff_modEq.mp he
  rw [←h.eq_orderOf] at hh
  change digits n (cyc g).val=digits n p
  rw [map_natCast]
  exact (ZMod.natCast_zmod_val _).symm.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hh)

def realLevel (n : ℕ) : GI →* (ZMod (2^(n+3)))ˣ :=
  (Units.map (digits (n+3)).toMonoidHom).comp ((powMonoidHom 2).comp cyc)

theorem realLevel_val (n : ℕ) (g : GI) :
    (realLevel n g).val=digits (n+3) ((cyc g).val^2) := by
  rw [realLevel,MonoidHom.comp_apply,MonoidHom.comp_apply,powMonoidHom_apply]
  change digits (n+3) ((cyc g)^2).val=_
  rw [Units.val_pow_eq_pow_val]

theorem realLevel_cont (n : ℕ) : Continuous (realLevel n) := by
  obtain ⟨v,hv⟩ := integral_unity (by positivity : 0<2^(n+3))
  apply continuous_of_open_subgroup _ (base_open v)
  intro x hx
  have h := cyc_at_unity (k:=1) (g:=x) hv (by rw [pow_one];exact hx)
  apply Units.ext
  rw [realLevel_val,map_pow,h,Nat.cast_one,one_pow,Units.val_one]

theorem realLevel_bound (n : ℕ) (g : GI) : (realLevel n g)^(2^n:ℕ)=1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,realLevel_val,←map_pow,square_power,Units.val_one]

namespace OneSide
variable {δ ω : ZI} {d : ℕ} [hn : (base δ).Normal] (A : OneSide δ ω)

theorem switch_order (n : ℕ) : orderOf (realLevel n A.g.val)=2^n := by
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one (realLevel_bound n A.g.val))
  rcases lt_or_eq_of_le hk with h|h
  · cases n with
    | zero => omega
    | succ n =>
      have hd : orderOf (realLevel (n+1) A.g.val)∣2^n := by
        rw [he]
        exact pow_dvd_pow 2 (by omega)
      have hf := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hd)
      rw [Units.val_pow_eq_pow_val,realLevel_val,←map_pow,Units.val_one] at hf
      exact False.elim (switch_order_step A.cyc_switch n hf)
  rw [he,h]

theorem realLevel_trivial (n : ℕ) {g : GI} (hg : g∈A.realSet) :
    realLevel n g=1 := by
  apply Units.ext
  rw [realLevel_val,Units.val_one]
  rcases hg with ⟨_,p,_,hp,hi⟩|h
  · rw [cyc_trivial hp hi,Units.val_one,one_pow,map_one]
  rw [show g=A.c from h,←Units.val_pow_eq_pow_val,←map_pow,A.involution,map_one,
    Units.val_one,map_one]

theorem realLevel_formula (hr : δ^2= -(d:ZI)) (n : ℕ) (x : GI) :
    realLevel n x=realLevel n A.g.val^(shave n (A.realChar hr x)).toAdd.val := by
  have hc : Continuous (A.realChar hr) :=
    transfer_continuous _ _ _ _ (base_open δ) A.cont
  exact A.real_test.coordinate ((shave n).comp (A.realChar hr)) ((shave_cont _).comp hc)
    (fun u h => by rw [MonoidHom.comp_apply,A.realChar_trivial hr h,map_one])
    (by rw [MonoidHom.comp_apply,A.realChar_norm,shave_one])
    (realLevel n) (realLevel_cont n) (fun _ h => A.realLevel_trivial n h)
    (realLevel_bound n) x

theorem realLevel_iff (hr : δ^2= -(d:ZI)) (n : ℕ) (x : GI) :
    shave n (A.realChar hr x)=1 ↔ realLevel n x=1 := by
  rw [A.realLevel_formula hr,←orderOf_dvd_iff_pow_eq_one,A.switch_order]
  constructor
  · intro h
    rw [h]
    change (2^n:ℕ)∣(0:ZMod (2^n)).val
    rw [ZMod.val_zero]
    exact dvd_zero _
  intro h
  have he := Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective (2^n)
  rw [he]
  exact (ZMod.val_zero).symm

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.cyc_frob
#print axioms G5.AstraOnePlace.OneSide.switch_order
#print axioms G5.AstraOnePlace.OneSide.realLevel_formula
#print axioms G5.AstraOnePlace.OneSide.realLevel_iff
