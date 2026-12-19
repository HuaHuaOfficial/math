import ReciprocalSums.LevelStructures.CrossKSupport
import ReciprocalSums.WeilPairing.QuarterAt
import ReciprocalSums.Diophantine.Parity

/-! Intrinsic tangent character. The normalizing square is retained
until after reduction, so neither root is presumed to be a square. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.CrossPrime.Triad.Nodal
open ReciprocalSums.WeilPairing.FixedOdd.Node WeierstrassCurve ReciprocalSums.EulerFactors.EC
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot (unit_of_bar)
open ReciprocalSums.Diophantine.Parity (Sq)
open scoped Classical
variable {p:ℕ} [hp:Fact p.Prime]
local notation "F" => ℚ_[p]
local notation "O" => ℤ_[p]

theorem normalize {D:F} (hn:D≠0) (he:Even D.valuation) :
    ∃r:F,r≠0 ∧ ‖r^2*D‖=1 := by
  obtain ⟨n,hn'⟩:=he
  let r:F := (p:F)^(-n)
  have hr:r≠0:=zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨r,hr,?_⟩
  rw [norm_mul,norm_pow,Padic.norm_eq_zpow_neg_valuation hr,
    Padic.norm_eq_zpow_neg_valuation hn,hn']
  rw [show r.valuation= -n by unfold r;rw [Padic.valuation_zpow,Padic.valuation_p,mul_one],
    neg_neg,sq,←zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ)≠0),
    ←zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ)≠0),add_neg_cancel,zpow_zero]

theorem square_bar (ho:p≠2) {x:O} (hx:PadicInt.toZMod x≠0) :
    IsSquare (PadicInt.toZMod x) ↔ IsSquare (x:F) := by
  refine ⟨Sq.of_residue ho hx,?_⟩
  rintro ⟨a,ha⟩
  have hh:= (Sq.mod_unit x).mp hx
  rw [PadicInt.norm_def,ha,norm_mul] at hh
  have ha1 : ‖a‖ ≤ 1 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h (lt_trans zero_lt_one h)
    rw [mul_one, hh] at hlt
    exact (not_lt.mpr h.le) hlt
  let y:O:=⟨a,ha1⟩
  have hy:x=y*y:=PadicInt.ext ha
  exact (show IsSquare x from ⟨y,hy⟩).map PadicInt.toZMod

theorem sign_bar (ho:p≠2) {D r:F} {d:O} (hr:r≠0) (hd:(d:F)=r^2*D)
    (hn:PadicInt.toZMod d≠0) :
    IsSquare (-PadicInt.toZMod d) ↔ IsSquare (-D) := by
  rw [←map_neg,square_bar ho (by rw [map_neg];exact neg_ne_zero.mpr hn),
    PadicInt.coe_neg,hd,←mul_neg]
  refine ⟨fun h=>?_, fun h=>(IsSquare.sq _).mul h⟩
  simpa only [mul_div_cancel_left₀ _ (pow_ne_zero 2 hr)] using h.div (IsSquare.sq r)

theorem nonzero_four (ho:p≠2) : (16:ZMod p)≠0:=by
  have h:(2:ZMod p)≠0:=by
    change ((2:ℕ):ZMod p)≠0
    exact mt (CharP.cast_eq_zero_iff _ p _).mp (fun e=>ho
      ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp e))
  rw [show (16:ZMod p)=2^4 by norm_num]
  exact pow_ne_zero _ h

theorem nodal_c4 (ho:p≠2) {d:ZMod p} (hd:d≠0) : (E d 0).c₄≠0:=by
  have h:(E d 0).c₄=16*d^2:=by
    simp only [E,c₄,b₂,b₄]
    ring
  rw [h]
  exact mul_ne_zero (nonzero_four ho) (pow_ne_zero 2 hd)

open Polynomial in
theorem nodal_tangent (ho:p≠2) {d:ZMod p} (hd:d≠0) :
    (tangentPoly (E d 0)).Splits ↔ IsSquare (-d) := by
  have ht (z:ZMod p) : (tangentPoly (E d 0)).eval z=(E d 0).c₄*(z^2+d):=by
    simp only [tangentPoly,eval_sub,eval_add,eval_mul,eval_C,eval_pow,eval_X,E,b₆,b₂,b₄]
    ring
  rw [tangentPoly_splits _ (nodal_c4 ho hd),isSquare_iff_exists_sq]
  refine exists_congr fun z=>?_
  rw [ht,mul_eq_zero,or_iff_right (nodal_c4 ho hd),←eq_neg_iff_add_eq_zero,eq_comm]

theorem residue_pair (ho:p≠2) {D r:F} {d:O} (hr:r≠0) (hd:(d:F)=r^2*D)
    (hn:PadicInt.toZMod d≠0) :
    redPair (E (PadicInt.toZMod d) 0)=((localSign (-D):ℤ),0) := by
  have hz : (E (PadicInt.toZMod d) 0).Δ=0:=by rw [discriminant];ring
  rw [redPair,if_neg (not_not.mpr hz),if_pos (nodal_c4 ho hn),
    nodal_tangent ho hn,sign_bar ho hr hd hn,localSign]
  split <;> rfl

end ReciprocalSums.CrossPrime.Triad.Nodal
end
