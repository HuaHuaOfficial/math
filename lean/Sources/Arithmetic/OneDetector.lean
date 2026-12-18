import AstraOneRadical

/-! Detect the full reduction modulo four of the anti-invariant
character by comparing its two explicit radicals. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal AstraFrob AstraRay AstraTate
open scoped Classical

theorem shave_square (a : Dyadic) :
    (shave 2 a)^2=1 ↔ low a=1 := by
  change (2:ℕ) • (digits 2 a.toAdd)=0 ↔ digits 1 a.toAdd=0
  rw [nsmul_eq_mul,←map_natCast (digits 2),←map_mul]
  rw [←RingHom.mem_ker,←RingHom.mem_ker,PadicInt.ker_toZModPow,PadicInt.ker_toZModPow,
    mem_span_singleton,mem_span_singleton,pow_one,sq]
  exact mul_dvd_mul_iff_left (by norm_num)

theorem four_check (u v : Digit 2) :
    u/v=1 ↔ (u*v)^2=1 ∧ (u*v=1 ↔ u^2=1) := by
  revert u v
  decide

namespace OneSide
variable {d : ℕ} {a b : ℤ} {δ ω y w : ZI} [hn : (base δ).Normal]
  (A : OneSide δ ω)

theorem second_radical (P : PrimaryPair d a b δ ω y) (hw : w^2=2+A.z) (g : base δ) :
    shave 2 (A.character g)=1 ↔
      g.val • A.z=A.z ∧ (g.val • w=w ↔ g.val • y=y) := by
  rw [character,anti_apply,map_div,four_check,←map_mul,←A.realChar_val P.root g,
    shave_square,shave_square,A.realChar_first P.root,A.realChar_second P.root hw,A.primary_first P]

end OneSide
end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.shave_square
#print axioms G5.AstraOnePlace.OneSide.second_radical

