import ReciprocalSums.LocalRamification.RamGap

/-! An actual bound for thinning a signed, ramified point.
Work with the original model throughout.  The denominator estimate is
one ultrametric inequality on the entire nonsingular chart. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (add_norm_le)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open WeierstrassCurve ReciprocalSums.Selmer
open scoped Classical
local notation "C₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2

variable {n:ℕ} {x y m:C₂}

private theorem den_bound (hm:Sat (U m) 1) (P:(E m).Nonsingular x y) :
    ‖(2*Y x y+X x)^2‖ ≤ max (‖X x‖^2) ((max 1 (‖X x‖^2))^2/2) := by
  let r:=‖X x‖
  let w:=max 1 (r^2)
  have hr:0≤r:=norm_nonneg _
  have hw:1≤w:=le_max_left _ _
  have hw':r^2≤w:=le_max_right _ _
  have htw:r≤2*w:=by nlinarith [sq_nonneg (r-1)]
  have ht:r≤2*w^2:=by nlinarith
  have ht':r^3≤2*w^2:=by
    calc
      r^3 = r*r^2 := by ring
      _ ≤ (2*w)*w := mul_le_mul htw hw' (sq_nonneg _) (by linarith)
      _ = _ := by ring
  have hd:(2*Y x y+X x)^2=(X x)^2 +
      (4*(X x)^3 + 4*U m*X x + 4*4*U m*(X x)^2) := by
    linear_combination 4*scale P
  rw [hd]
  apply add_norm_le
  · rw [norm_pow];exact le_max_left _ _
  refine le_trans ?_ (le_max_right _ _)
  have hu:=hm.unit Sat.one (mul_one _)
  apply add_norm_le
  · apply add_norm_le
    · rw [norm_mul,nfour,norm_pow]
      change 1/4*r^3≤w^2/2
      linarith
    · rw [norm_mul,norm_mul,nfour,hu]
      change 1/4*1*r≤w^2/2
      linarith
  · rw [norm_mul,norm_mul,norm_mul,nfour,hu,norm_pow]
    change 1/4*(1/4)*1*r^2≤w^2/2
    nlinarith

private theorem advance {a d b:ℝ} {k:ℕ} (hk:0<k)
    (ha:0≤a) (hb:0≤b) (hd:0≤d)
    (h:b*d=(max 1 (a^2))^2)
    (hu:d ≤ max (a^2) ((max 1 (a^2))^2/2))
    (he:a^(2*k)≤1/2 ∨ 2≤a^(2*k)) : 2 ≤ b^k := by
  let w:=max 1 (a^2)
  have hw:1≤w:=le_max_left _ _
  have hw':a^2≤w:=le_max_right _ _
  have heq:b*d=w^2:=h
  rcases le_max_iff.mp hu with e|e
  · have ht:w^2≤b*a^2:=heq.symm.trans_le (mul_le_mul_of_nonneg_left e hb)
    have hp:=pow_le_pow_left₀ (sq_nonneg _) ht k
    rw [mul_pow,←pow_mul a] at hp
    rcases he with e'|e'
    · have hl:=one_le_pow₀ (n:=k) (one_le_pow₀ (n:=2) hw)
      linarith [mul_le_mul_of_nonneg_left e' (pow_nonneg hb k)]
    have hl: (a^(2*k))^2≤(w^2)^k := by
      rw [pow_mul a,←pow_mul (a^2),Nat.mul_comm k 2,pow_mul (a^2)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (sq_nonneg _) hw' _) _
    exact e'.trans (le_of_mul_le_mul_right (by rw [←sq];exact hl.trans hp) (by linarith))
  · have hp:0<w^2:=pow_pos (by linarith : 0<w) _
    have h₀:2≤b:=by
      apply le_of_mul_le_mul_right _ hp
      have h₁:=mul_le_mul_of_nonneg_left e hb
      change b*d≤b*(w^2/2) at h₁
      linarith
    exact h₀.trans (le_self_pow₀ (by linarith) hk.ne')

theorem ram_double (hm:Sat (U m) 1) (P:(E m).Nonsingular x y)
    (hn:y≠(E m).negY x y)
    (he:‖X x‖^(2^(n+1):ℕ)≤1/2 ∨ 2≤‖X x‖^(2^(n+1):ℕ)) :
    2≤‖X ((E m).addX x x ((E m).slope x x y y))‖^(2^n:ℕ) := by
  have hh:‖X x‖≠1:=by
    intro e
    rw [e,one_pow] at he
    norm_num at he
  have hu:=hm.unit Sat.one (mul_one _)
  have hh':‖(X x)^2-U m‖=max 1 (‖X x‖^2) := by
    rcases lt_or_gt_of_ne hh with ht|ht
    · have h':‖X x‖^2<1:=pow_lt_one₀ (norm_nonneg _) ht (by decide)
      rw [sub_eq_add_neg,add_comm,norm_dominates,norm_neg,hu,max_eq_left h'.le]
      rwa [norm_neg,norm_pow,hu]
    · have h':1<‖X x‖^2:=one_lt_pow₀ ht (by decide)
      rw [sub_eq_add_neg,norm_dominates,norm_pow,max_eq_right h'.le]
      rwa [norm_neg,norm_pow,hu]
  rw [pow_succ' 2 n] at he
  apply advance (by positivity) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) _ (den_bound hm P) he
  rw [←norm_mul,twice_eq P hn,norm_pow,hh']

theorem ram_ball (hm:Sat (U m) 1) (P:(E m).Nonsingular x y)
    (he:‖X x‖^(2^n:ℕ)≤1/2 ∨ 2≤‖X x‖^(2^n:ℕ)) :
    Tube.ball (1/2) ((2:ℕ)^(n+2) • (.some x y P:Points m)) := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero,pow_one] at he
    rw [show (2:ℕ)^(0+2)=2*2 by decide,mul_smul,two_smul,two_smul]
    exact Tube.shrink (sample_bound hm) le_rfl (small_or_large P hm he)
  | succ n ih =>
    rw [show (2:ℕ)^(n.succ+2)=2^(n+2)*2 from pow_succ _ _,mul_smul,two_smul]
    by_cases hn:y=(E m).negY x y
    · rw [Affine.Point.add_self_of_Y_eq hn,smul_zero]
      exact Tube.zero_in (by norm_num)
    rw [Affine.Point.add_self_of_Y_ne hn]
    exact ih _ (Or.inr (ram_double hm P hn he))

theorem ram_thin {K:ℕ} {ε d:ℚ} {ζ:A₂} (s:Sample K ε d)
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) {P:Geom (d:ℚ_[2])}
    (hf:∀g∈inertia,g ζ=ζ → act (d:ℚ_[2]) g P=P)
    (ha:∀g∈inertia,g ζ= -ζ → act (d:ℚ_[2]) g P= -P) :
    thin d ((2:ℕ)^(n+2) • P) := by
  unfold thin
  rw [map_nsmul]
  cases P with
  | zero =>
    rw [show (Affine.Point.zero:Geom (d:ℚ_[2]))=0 by rfl,map_zero,smul_zero]
    exact Tube.zero_in (by norm_num)
  | some x y p =>
    have e:evaluate2 (ι ℚ_[2] (d:ℚ_[2]))=(d:C₂):=by simp [ReciprocalSums.Selmer.ι]
    have p':=(nonsingular_map evaluate2 e x y).mpr p
    have h₁ (g) (hg:g∈inertia) (hz:g ζ=ζ) : g x=x ∧ g y=y := by
      simpa only [act_some,Affine.Point.some.injEq] using hf g hg hz
    have h₂ (g) (hg:g∈inertia) (hz:g ζ= -ζ) : g x=x ∧ g y= -y := by
      simpa only [act_some,Affine.Point.neg_some,Affine.Point.some.injEq,neg_y] using ha g hg hz
    exact ram_ball (sample_mod_two s) p' (ram_gap hζ (sample_mod_two s) p' h₁ h₂)

end ReciprocalSums.DescentCohomology.LocalTwo.Unram
