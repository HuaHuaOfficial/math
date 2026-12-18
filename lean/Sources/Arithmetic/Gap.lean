import AstraTypeII

/-! Natural, explicit short-shift scales and the fixed power gap.
Rounding uses integer division throughout. -/
open Finset
open scoped Classical NumberField
noncomputable section
namespace AstraMean.GP

def ambient (J : ℕ) := ((2*J+1:ℕ):ℝ)^2
def modulus (J n : ℕ) := 16*J*n
def innerWidth (n Z : ℕ) := n/Z
def stepWidth (J n Z : ℕ) := n/(J*Z)

structure Gap (J n Z k : ℕ) : Prop where
  pos : 0 < Z
  big : Z ≤ J
  sep : 2*J*Z ≤ n
  power : J*n ≤ stepWidth J n Z ^ (2^k)
  logs : 1+Real.log (4*(J:ℝ)*n) ≤ Z

variable {J n Z k : ℕ}

theorem floor_twice (n d : ℕ) (hd : 0 < d) (h : d ≤ n) : n ≤ 2*d*(n/d) := by
  have h1 : n < (n/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h2 : d ≤ d*(n/d) := Nat.le_mul_of_pos_right _ ((Nat.le_div_iff_mul_le hd).mpr
    (show 1*d ≤ n by simpa))
  rw [add_mul,one_mul,mul_comm (n/d)] at h1
  rw [mul_assoc]
  omega

theorem gap_power {q : ℕ} (hZ : 0 < Z) (hJ : 0 < J) (hn : J*Z ≤ n)
    (hle : 2*q ≤ 2^k) (hsmall : (2*Z)^(2*q) ≤ J*n)
    (hgap : (J*n)*J^q ≤ n^q) : J*n ≤ stepWidth J n Z ^ (2^k) := by
  let H := stepWidth J n Z
  have hd := Nat.mul_pos hJ hZ
  have h0 : 0 < H := by
    exact (Nat.le_div_iff_mul_le hd).mpr (show 1*(J*Z) ≤ n by simpa)
  have h1 : n ≤ J * (2*Z*H) := by
    have h := floor_twice n (J*Z) hd hn
    change n ≤ 2*(J*Z)*H at h
    exact h.trans_eq (by ring)
  have h2 : J*n ≤ (2*Z*H)^q := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hJ q)
    refine hgap.trans ((Nat.pow_le_pow_left h1 q).trans_eq ?_)
    rw [mul_pow,mul_comm]
  have h3 : (J*n)^2 ≤ J*n * H^(2*q) := by
    refine (Nat.pow_le_pow_left h2 2).trans ?_
    rw [← pow_mul,mul_comm q 2,mul_pow]
    exact Nat.mul_le_mul_right _ hsmall
  rw [sq] at h3
  exact (Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hJ (hd.trans_le hn))).trans
    (Nat.pow_le_pow_right h0 hle)

theorem Gap.Jpos (g : Gap J n Z k) : 0 < J := g.pos.trans_le g.big

theorem Gap.step_lower (g : Gap J n Z k) : J*Z ≤ n := by
  refine le_trans ?_ g.sep
  exact Nat.mul_le_mul_right _ (by omega)

theorem Gap.npos (g : Gap J n Z k) : 0 < n :=
  (Nat.mul_pos g.Jpos g.pos).trans_le g.step_lower

theorem Gap.width (g : Gap J n Z k) : J ≤ innerWidth n Z ∧ innerWidth n Z ≤ n :=
  ⟨(Nat.le_div_iff_mul_le g.pos).mpr g.step_lower,Nat.div_le_self _ _⟩

theorem Gap.Hpos (g : Gap J n Z k) : 0 < stepWidth J n Z :=
  (Nat.le_div_iff_mul_le (Nat.mul_pos g.Jpos g.pos)).mpr
    (show 1*(J*Z) ≤ n by simpa using g.step_lower)

theorem Gap.Hhi (_g : Gap J n Z k) : J * Z * stepWidth J n Z ≤ n := by
  exact Nat.mul_div_le n (J*Z)

theorem Gap.HJ (g : Gap J n Z k) : J * stepWidth J n Z ≤ n :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ g.pos)).trans g.Hhi

theorem Gap.Hlo (g : Gap J n Z k) : n ≤ 2*(J*Z)*stepWidth J n Z :=
  floor_twice _ _ (Nat.mul_pos g.Jpos g.pos) g.step_lower

theorem Gap.mlo (g : Gap J n Z k) : n ≤ 2*Z*innerWidth n Z :=
  floor_twice _ _ g.pos ((Nat.le_mul_of_pos_left _ g.Jpos).trans g.step_lower)

theorem Gap.Ppos (g : Gap J n Z k) : 0 < modulus J n := by
  exact Nat.mul_pos (Nat.mul_pos (by decide) g.Jpos) g.npos

theorem modulus_bound (J n : ℕ) : 2*J*n ≤ modulus J n :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 16))

theorem Gap.Xsmall (g : Gap J n Z k) :
    2 * (2*J^2*(2*stepWidth J n Z)) < modulus J n := by
  calc
    _ = 8*J * (J*stepWidth J n Z) := by ring
    _ ≤ 8*J*n := Nat.mul_le_mul_left _ g.HJ
    _ < _ := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right (by decide : 8 < 16) g.Jpos) g.npos

theorem ambient_pos (J : ℕ) : 0 < ambient J := by unfold ambient; positivity

theorem ambient_lower (J : ℕ) : (J:ℝ)^2 ≤ ambient J := by
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show J ≤ 2*J+1 by omega)) _

theorem Geometry.ambient_card {ι : Type} {K : Type*} [Field K] [NumberField K]
    {U : Finset ι} {a : Vector ι} {B : List (Vector ι)}
    {q : ι → Ideal (𝓞 K)} {L d : ℕ}
    (g : Geometry U a B q J L d) : (U.card:ℝ) ≤ ambient J := by
  obtain ⟨ha,hi⟩ := g.vector a (List.mem_cons_self ..)
  have hs : U.card ≤ (square (-(J:ℤ)) (2*J+1)).card :=
    card_le_card_of_injOn a (fun i h => height_square (ha i h)) hi
  rw [square_card,← sq] at hs
  unfold ambient
  exact_mod_cast hs

end AstraMean.GP
#check AstraMean.GP.gap_power
#check AstraMean.GP.Geometry.ambient_card
#print AstraMean.GP.Gap
#print axioms AstraMean.GP.gap_power
#print axioms AstraMean.GP.Gap.Xsmall
#print axioms AstraMean.GP.Geometry.ambient_card
