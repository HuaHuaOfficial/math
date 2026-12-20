import ReciprocalSums.Descent.ComplexMultiplication.CMDeltaTable
import ReciprocalSums.Descent.TateModules.TateFinite

/-! Read the same residual test directly from the actual Legendre
curve on the right hand side of the old N-table. The place and the
ordinary branch are fixed by that same CM orbit, not chosen at j. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame
open Velu Tate IsUltrametricDist
open scoped Classical nonZeroDivisors
local notation "K₂" => ℂ_[2]
variable {ι : AA →+* ℂ} {N n k p q : ℕ} (T : Tables ι N)

/-- The j attached by mathlib to the marked bottom elliptic curve. -/
def jm : AA :=
  let _ := ReciprocalSums.EllipticCurves.elliptic T.bot.nz T.bot.no
  (ReciprocalSums.EllipticCurves.E T.bot.μ).j

theorem c4 (m : AA) : (ReciprocalSums.EllipticCurves.E m).c₄ = 16*(1-m+m^2) := by
  simp only [ReciprocalSums.EllipticCurves.E,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
  ring

theorem branch_point {t : Plane 2} (hn : t ≠ 0) :
    ab T t*(ab T t-1)*(ab T t-T.bot.μ)=0 := by
  have nz := (zed_zero T t).not.mpr hn
  have ha : (2:ℕ) • zed T t ∈ T.tgt.lattice := by
    exact (T.bot.D.order ι T.bot.eq (Frame.divide T.tgt 2 (pick T.tgt 2 t)) 2).mp
      (T.bot.torsion t)
  rw [two_smul] at ha
  have m := WP.standard T.tgt
  have h := WP.cubic_x T.tgt m.na m.ta m.nb m.tb m.ba nz
  rw [WP.zero_two T.tgt ha,zero_div,zero_pow (by decide : 2≠0)] at h
  have he := (mul_eq_zero.mp h.symm).resolve_left (sub_ne_zero.mpr m.ba)
  apply ι.injective
  rw [map_mul,map_mul,map_sub,map_sub,map_one,map_zero,on_point T t hn,T.bot.eq]
  linear_combination he / 4

theorem j_core (t : Plane 2) (ht : t ≠ 0) :
    let u := WD.kappa (ab T t) T.bot.μ
    jm T = (u+16)^3/u := by
  let y := T.bot.μ
  let x := ab T t
  let a := WD.A x y
  let b := WD.B x y
  have hd : b^2*(a^2-4*b)=y^2*(1-y)^2 := by
    have he : x*(x-1)*(x-y)=0 := branch_point T ht
    unfold a b WD.A WD.B
    linear_combination
      (4*(3*x-1-y)^3+27*x*(x-1)*(x-y)-18*(3*x-1-y)*(3*x^2-2*(1+y)*x+y))*he
  have hc : a^2-3*b=1-y+y^2 := by unfold a b WD.A WD.B; ring
  have hn : b^2*(a^2-4*b)≠0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero 2 T.bot.nz) (pow_ne_zero 2 (sub_ne_zero.mpr T.bot.no.symm))
  have h1 := right_ne_zero_of_mul hn
  have h2 : b ≠ 0 := by
    intro h
    apply hn
    rw [h,zero_pow (by decide : 2≠0),zero_mul]
  dsimp only [jm]
  rw [WeierstrassCurve.j_eq,ReciprocalSums.EllipticCurves.discriminant,c4]
  change (16*y^2*(1-y)^2)⁻¹ * (16*(1-y+y^2))^3 =
    (16*(a^2-4*b)/b + 16)^3/(16*(a^2-4*b)/b)
  rw [mul_assoc (16:AA),←hd,←hc]
  field_simp
  ring

/-- Elimination in the oriented quadratic, not the equation of an
arbitrary backtracking walk. -/
theorem hop_j {F : Type*} [Field F] {x y : F} (hx : x≠0) (hy : y≠0)
    (h : y^2=x*((x+48)*y+4096)) : (x+16)^3/x=(y+256)^3/y^2 := by
  rw [div_eq_div_iff hx (pow_ne_zero _ hy)]
  linear_combination (4096-x*y)*h

theorem eval_j {t : Plane 2} (ht : Active T t)
    (hs : factor T=WD.kappa (ab T t) T.bot.μ) :
    jm T=(factor T+16)^3/factor T := by
  rw [hs];exact j_core T t ht.2

variable {R : Type} [CommRing R] {f : Form p N} (o : Oriented R f)
    {π : R →+* ZMod N} [NeZero N] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : DyadicAt p π) [Fact p.Prime] [Ring.HasFiniteQuotients R]

theorem step_j (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : ℤ_[2]ˣ) (k : ℕ) (H : Marked o π (Tate.H o S.e J.val (k+1) u) T) :
    ι (factor T)=seq S o J.val u k ∧ jm T=(factor T+16)^3/factor T := by
  obtain ⟨t,ht,_⟩ := only_one T o S hd J hi u k H
  obtain ⟨he,hb⟩ := single T o S hd J hi u k H
  exact ⟨he,eval_j T ht (hb t ht).2⟩

theorem previous_j [CharZero R] (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : ℤ_[2]ˣ) (k : ℕ) (Y : Tables ι N)
    (H : Marked o π (Tate.H o S.e J.val (k+2) u) T)
    (HY : Marked o π (Tate.H o S.e J.val (k+1) u) Y) :
    jm Y=(factor T+256)^3/(factor T)^2 := by
  obtain ⟨hx,hj⟩ := step_j Y o S hd J hi u k HY
  have hy := (step_j T o S hd J hi u (k+1) H).1
  have hv (r : ℕ) : seq S o J.val u r≠0 :=
    div_ne_zero (Tate.ne o S.e hd J hi u.isUnit r) (Tate.ne o S.e hd J hi u.isUnit (r+1))
  apply ι.injective
  rw [hj,map_div₀,map_div₀,map_pow,map_pow,map_pow,map_add,map_add,map_ofNat,map_ofNat,hx,hy]
  exact hop_j (hv _) (hv _) (vertical_step o S.e hd J hi u.isUnit k)

theorem unit_formula {x : K₂} (hx : ‖x / 4096‖=1) :
    ‖(x+16)^3/x‖=1 ∧ ‖((x+16)^3/x)⁻¹ - x/4096‖ ≤ 1/256 := by
  let u := x/4096
  let z := 1+256*u
  have hesum : (x+16)^3/x = z^3/u := by
    have hx0 : x ≠ 0 := by intro h; rw [h,zero_div,norm_zero] at hx;exact zero_ne_one hx
    unfold z u
    field_simp
    ring
  have hu : ‖u‖=1 := hx
  have ht : ‖(256:K₂)*u‖=1/256 := by
    rw [show (256:K₂)=2^8 by norm_num,norm_mul,norm_pow,two_norm,hu];norm_num
  have hz : ‖z‖=1 := one_plus (ht.trans_lt (by norm_num))
  have hz3 : ‖z^2+z+1‖ ≤ 1 :=
    add_norm_le (add_norm_le (by rw [norm_pow,hz,one_pow]) hz.le) (by rw [norm_one])
  have hn : z≠0 := by intro h;rw [h,norm_zero] at hz;exact zero_ne_one hz
  have h1 : ‖1-z^3‖ ≤ 1/256 := by
    rw [show 1-z^3=-(256*u)*(z^2+z+1) by unfold z;ring,norm_mul,norm_neg,ht]
    exact mul_le_of_le_one_right (by norm_num) hz3
  rw [hesum]
  constructor
  · rw [norm_div,norm_pow,hu,hz,one_pow,div_one]
  change ‖(z^3/u)⁻¹ - u‖ ≤ _
  rw [inv_div,show u / z^3 - u=u*(1-z^3)/z^3 by field_simp,
    norm_div,norm_mul,hu,norm_pow,hz,one_pow,div_one,one_mul]
  exact h1

variable [CharZero R] {σ : ℂ →+* K₂} (hσ : ∀ z, σ (o.i z) = incl (S.e z))
include hσ

/-- Residue and the actual unit, with the same embedding of the
quadratic order and the same CM point. -/
theorem test (hm : p%8=7) (hd : 2∣N) (J : (Ideal R)⁰) (hi : Clean J.val 2)
    (u : U n) (H : Marked o π (descendant o S.e J.val u (n+2)) T) :
    ‖σ (ι (factor T))/4096‖=1 ∧ ‖σ (ι (jm T))‖ = 1 ∧
    C8 (eisLog σ (etaF o S.e J.val u)) ((σ (ι (jm T)))⁻¹) := by
  obtain ⟨hx,hj⟩ := step_j T o S hd J hi (lift u) (n+1) H
  have hu : ‖σ (ι (factor T))/4096‖=1 := by
    rw [hx];exact vertical_unit S o hσ hd hm J hi (lift u).isUnit (n+1)
  have hl := log_residue S o hσ hd hm J hi (lift u).isUnit (n+1)
  rw [oddValue_at S o _ (lift u).isUnit] at hl
  refine ⟨hu,?_⟩
  simp only [hj,map_div₀,map_pow,map_add,map_ofNat]
  obtain ⟨hu',ht⟩ := unit_formula hu
  refine ⟨hu',C8.trans (y:=σ (ι (factor T))/4096) ?_ ?_⟩
  · rw [hx];exact hl
  apply C8.symm
  unfold C8
  exact ht.trans (by norm_num)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return
