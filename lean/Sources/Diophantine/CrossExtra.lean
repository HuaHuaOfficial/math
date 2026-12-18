import DotsCrossDials
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The two old primes are selected separately from all moving primes.
    A single private B-prime at valuation one makes the prescribed
    character compatible with the fixed class five modulo eight. -/
namespace DotsLift.CrossPrime
open scoped NumberTheorySymbols
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {p pB pJ pI pH : ℕ} {A D a b c x : ℤ}

theorem pick_residue (hp : p.Prime) (hp' : p ≠ 2) (hx : PM x) :
    ∃ u : ℕ, ¬ p ∣ u ∧ J(u | p) = x := by
  letI : Fact p.Prime := ⟨hp⟩
  rcases hx with rfl|rfl
  · exact ⟨1,hp.not_dvd_one,by simp [jacobiSym.one_left]⟩
  obtain ⟨v,hv⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod p) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hp')
  have he : ((v.val:ℤ):ZMod p) = v := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨v.val,?_,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr (by rwa [he])⟩
  intro hd
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (v.val:ℤ) p).mpr
    (Int.natCast_dvd_natCast.mpr hd)
  rw [he] at hz
  exact hv ⟨0,by rw [hz,mul_zero]⟩

theorem private_prime (hp : p.Prime) (hb : 43 < p) (hc : ExactAt p 1 c) (N : ℕ) :
    ∃ l > N, l.Prime ∧ l % 8 = 5 ∧ J(c | l) = -1 := by
  obtain ⟨d,hd⟩ := hc.1
  rw [pow_one] at hd
  have nd : ¬ (p:ℤ) ∣ d := by
    rintro ⟨k,hk⟩
    exact hc.2 ⟨k,by rw [hd,hk]; ring⟩
  have hdn : 0 < d.natAbs := Int.natAbs_pos.mpr (fun h => nd (by rw [h]; exact dvd_zero _))
  have hcn : 0 < c.natAbs := Int.natAbs_pos.mpr
    (fun h => hc.2 (by rw [h]; exact dvd_zero _))
  let M := 8*d.natAbs
  have hM : 0 < M := Nat.mul_pos (by decide) hdn
  have hpM : p.Coprime M := hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 8) h; omega)
    (mt Int.natCast_dvd.mpr nd))
  obtain ⟨r,hr,hpr,hrm⟩ := Nat.forall_exists_prime_gt_and_modEq (M+c.natAbs)
    (by decide : 8 ≠ 0) (by decide : Nat.Coprime 5 8)
  have hrM : r.Coprime M := hpr.coprime_iff_not_dvd.mpr
    (fun e => by have := Nat.le_of_dvd hM e; omega)
  have hrc : ¬ (r:ℤ) ∣ c := fun e => by
    have := Nat.le_of_dvd hcn (Int.natCast_dvd.mp e)
    omega
  obtain ⟨x,hx,hxx⟩ := determine hp (by omega) (dvd_refl c) hc hpr
    (hpr.odd_of_ne_two (by unfold Nat.ModEq at hrm; omega)) hrc (Or.inr rfl : PM (-1))
  obtain ⟨u,hu,hju⟩ := pick_residue hp (by omega) hx
  obtain ⟨v,hv₁,hv₂⟩ := Nat.chineseRemainder hpM u r
  have h₁ : v.Coprime p :=
    hv₁.gcd_eq.trans ((hp.coprime_iff_not_dvd.mpr hu).symm)
  have h₂ : v.Coprime M := hv₂.gcd_eq.trans hrM
  have h₃ : v.Coprime (p*M) :=
    (Nat.coprime_mul_iff_left.mpr ⟨h₁.symm,h₂.symm⟩).symm
  obtain ⟨l,hl,hpl,hlv⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.mul_pos hp.pos hM).ne' h₃
  have hl₁ := (hlv.of_dvd (dvd_mul_right p M)).trans hv₁
  have hl₂ := (hlv.of_dvd (dvd_mul_left M p)).trans hv₂
  have jl : J(l | p) = x :=
    (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hl₁).eq).trans hju
  refine ⟨l,hl,hpl,(hl₂.of_dvd (dvd_mul_right 8 d.natAbs)).trans hrm,hxx l ?_ jl⟩
  intro k hk hpk
  have hk' : k.natAbs ∣ p*d.natAbs := by
    have hh := Int.dvd_natCast.mp (Int.dvd_natAbs.mpr hk)
    rwa [hd,Int.natAbs_mul,Int.natAbs_natCast] at hh
  have hdk := (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hpk)).symm.dvd_of_dvd_mul_left hk'
  have h4 : 4*k.natAbs ∣ M := mul_dvd_mul (by decide : 4 ∣ 8) hdk
  exact (Int.natCast_modEq_iff.mpr hl₂.symm).of_dvd
    (Int.dvd_natCast.mpr (by simpa only [Int.natAbs_mul,show (4:ℤ).natAbs = 4 by decide] using h4))

theorem MovingPlan.extras (h : MovingPlan A D a b pB pJ pI pH) (N : ℕ) :
    ∃ l₁ l₂ : ℕ, ExtraPrimes A D a b l₁ l₂ ∧ N < l₁ ∧ N < l₂ := by
  have el : ExactAt pB 1 (mL A D a b) := by
    rw [mL,mul_assoc,mul_assoc]
    exact h.markB.exact_mul ⟨a*b*mJ A D a b*mI A D a b*mH A D a b,by ring⟩
  have find := private_prime h.markB.1 h.markB.2.1 el
  have hg := Int.natAbs_pos.mpr h.guard
  obtain ⟨i,ih,ip,i8,ix⟩ := find (N+(mGuard A D a b).natAbs)
  obtain ⟨j,jh,jp,j8,jx⟩ := find i
  refine ⟨i,j,⟨ip,jp,jh.ne,?_,?_,i8,j8,ix,jx⟩,by omega,by omega⟩
  · intro d; have := Nat.le_of_dvd hg (Int.natCast_dvd.mp d); omega
  · intro d; have := Nat.le_of_dvd hg (Int.natCast_dvd.mp d); omega

#print axioms pick_residue
#print axioms private_prime
#print axioms MovingPlan.extras
end DotsLift.CrossPrime