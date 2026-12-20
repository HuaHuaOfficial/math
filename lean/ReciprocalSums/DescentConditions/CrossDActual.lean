import ReciprocalSums.DescentConditions.CrossDEdge
import ReciprocalSums.SimultaneousPrimes.CrossPacket

/-! Actual arithmetic at 2. The local variable change is over Q₂ only. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.CrossDyad
set_option autoImplicit false
set_option maxHeartbeats 640000
local notation "F" => ℚ_[2]

private theorem norm_odd {v:ℕ} (h:Odd v) : ‖(v:F)‖=1 :=
  Padic.norm_natCast_eq_one_iff.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun he =>
      Nat.not_even_iff_odd.mpr h (even_iff_two_dvd.mpr he)))

namespace MovingData
variable {A D a b : ℤ} {pB pJ pI pH e l₁ l₂ r s u n t w q : ℕ}
variable (d : MovingData A D a b e l₁ l₂ r s u n t w q)
variable (hp : MovingPlan A D a b pB pJ pI pH)
include d hp

theorem depth_dyadic :
    ‖(xTop l₁ l₂ r s t w:F) - xLow s t q‖ = ‖(2:F)^(e-4)‖ := by
  obtain ⟨B,C,hB,_,hbo,_⟩ := hp.bcNat
  have h₁ := norm_odd (Nat.odd_iff.mpr (show B%2=1 by omega))
  have h₂ := norm_odd (d.uOdd hp)
  have h₃ := norm_odd (Nat.odd_iff.mpr (show n%2=1 by have := d.n8; omega))
  have h₄ := norm_odd (Nat.odd_iff.mpr (show s%2=1 by have := d.s8; omega))
  have h₅ := norm_odd (Nat.odd_iff.mpr (show t%2=1 by have := d.t8; omega))
  have he := congrArg (fun x:ℤ => (x:F)) (d.gap_eq hp)
  rw [hB] at he
  push_cast at he
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,
    h₁,h₂,h₃,h₄,h₅,one_pow,one_mul,mul_one,mul_one,mul_one,mul_one] at hn
  apply mul_left_cancel₀ (show ‖(16:F)‖≠0 from norm_ne_zero_iff.mpr (by norm_num))
  rw [hn,← norm_mul,show (16:F)=(2:F)^4 by norm_num,←pow_add,
    Nat.add_sub_of_le (by have := d.elarge; omega : 4 ≤ e)]

end MovingData
namespace Triad.Packet
variable {α β : ℚ} (M : Packet α β)
include M

theorem scale_at_two :
    ∃ γ:F, γ≠0 ∧ γ^2=(α:F) := by
  obtain ⟨v,hv,ha,_⟩ := M.data.natural_roots M.plan
  rw [← M.first] at ha
  have ha' := congrArg (fun z:ℚ => (z:F)) ha
  push_cast at ha'
  have hv' : (v:F)≠0 := by exact_mod_cast hv
  obtain ⟨γ,hγ⟩ := (isSquare_iff_exists_sq _).mp (Ball.dyad_square M.data.topEight).1
  have e : (γ/(v:F))^2=(α:F) := by
    rw [div_pow,← hγ,← ha']
    field_simp
  refine ⟨_,?_,e⟩
  intro he
  rw [he,zero_pow (by decide : 2≠0)] at e
  exact (show (α:F) ≠ 0 by exact_mod_cast (M.positive.1.trans M.positive.2).ne') e.symm

theorem at_two :
    Stiff ((β:F)/(α:F)) ∧ (1-(β:F)/(α:F)).valuation=(M.e:ℤ)-4 := by
  obtain ⟨v,hv,ha,hb⟩ := M.data.natural_roots M.plan
  rw [← M.first] at ha
  rw [← M.second] at hb
  have ha' := congrArg (fun z:ℚ => (z:F)) ha
  have hb' := congrArg (fun z:ℚ => (z:F)) hb
  push_cast at ha' hb'
  have hv' : (v:F)≠0 := by exact_mod_cast hv
  have hα : (α:F)≠0 := by exact_mod_cast (M.positive.1.trans M.positive.2).ne'
  have hh : ‖1-(β:F)/(α:F)‖ =
      ‖(xTop M.l₁ M.l₂ M.r M.s M.t M.w:F)-xLow M.s M.t M.q‖ := by
    have he : 1-(β:F)/(α:F) =
        ((xTop M.l₁ M.l₂ M.r M.s M.t M.w:F)-xLow M.s M.t M.q) /
          xTop M.l₁ M.l₂ M.r M.s M.t M.w := by
      rw [← ha',← hb']
      field_simp
    rw [he,norm_div,(Ball.dyad_square M.data.topEight).2,div_one]
  have h := Ball.val_eq (pow_ne_zero (M.e-4) (show (2:F) ≠ 0 by norm_num))
    (hh.trans (M.data.depth_dyadic M.plan))
  have hm := M.data.elarge
  have he := M.depth
  rw [Padic.valuation_pow,show (2:F).valuation=1 by
    simpa only [Nat.cast_ofNat] using (Padic.valuation_p (p:=2))] at h
  exact ⟨⟨hh.trans_le (M.data.norm_dyadic M.plan),fun j => by omega⟩,by omega⟩

theorem stiff : Stiff ((β:F)/(α:F)) := M.at_two.1

end Triad.Packet
end ReciprocalSums.CrossPrime
