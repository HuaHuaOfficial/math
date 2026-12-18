import ReceiverDistribution

/-! Primitive character involution and norm-one Tate ratio. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

abbrev U (n : ℕ) := (ZMod (2^(n+2)))ˣ
def flip (n : ℕ) : U n := redU (n+2) (shift_unit (u:=1) isUnit_one n).unit

theorem flip_spec (n : ℕ) (u : ℤ_[2]ˣ) :
    flip n * redU (n+2) u = redU (n+2) (shift_unit u.isUnit n).unit := by
  ext
  change red (n+2) (1+2^(n+1))*red (n+2) u = red (n+2) (u+2^(n+1))
  rw [← map_mul,← sub_eq_zero,← map_sub,red_zero,
    show (1+2^(n+1))*(u:ℤ_[2])-(u+2^(n+1)) = 2^(n+1)*(u-1) by ring,
    pow_succ _ (n+1)]
  exact mul_dvd_mul_left _ (unit_odd u.isUnit)

theorem flip_sq (n : ℕ) : flip n * flip n = 1 := by
  unfold flip
  rw [← map_mul,← map_one (redU (n+2))]
  ext
  change red (n+2) ((1+2^(n+1))*(1+2^(n+1))) = red (n+2) 1
  rw [← sub_eq_zero,← map_sub,red_zero]
  exact ⟨1+2^n,by ring⟩

theorem flip_digit {n : ℕ} (hn : 0 < n) : Dyadic.digit n (flip n) ≠ 0 := by
  have h : ¬ (2:ℤ_[2])^(n+2) ∣ (2:ℤ_[2])^(n+1) := by
    rw [pow_succ _ (n+1)]
    conv => enter [1,2]; rw [← mul_one ((2:ℤ_[2])^(n+1))]
    rw [mul_dvd_mul_iff_left (show (2:ℤ_[2])^(n+1) ≠ 0 from pow_ne_zero _ (by norm_num))]
    rw [even_iff,map_one]
    exact one_ne_zero
  intro he
  rcases (digit_kernel _ _).mp he with h₁|h₂
  · have hz := congrArg Units.val h₁
    change red (n+2) (1+2^(n+1))=1 at hz
    rw [map_add,map_one,add_eq_left,red_zero] at hz
    exact h hz
  have hz := congrArg Units.val h₂
  change red (n+2) (1+2^(n+1))= -1 at hz
  have ht := congrArg (ZMod.castHom (pow_dvd_pow 2 (show 2 ≤ n+2 by omega)) (ZMod (2^2))) hz
  rw [red_compat (show 2 ≤ n+2 by omega),map_neg,map_one,map_add,map_one,
    (red_zero 2 _).mpr (pow_dvd_pow _ (show 2 ≤ n+1 by omega)),add_zero] at ht
  exact (by decide : (1:ZMod 4) ≠ -1) ht

variable {A : Type} [CommRing A] {p N n k : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2]) (I : Ideal A)

theorem H_eq {u v : ℤ_[2]} (hv : red n u=red n v) (hk : k≤n) :
    H o e I k u = H o e I k v := by
  have ht := congrArg (ZMod.castHom (pow_dvd_pow 2 hk) (ZMod (2^k))) hv
  rw [red_compat hk,red_compat hk] at ht
  ext x
  change (x ∈ I ∧ (2:ℤ_[2])^k ∣ diff o e u x) ↔ (x ∈ I ∧ (2:ℤ_[2])^k ∣ diff o e v x)
  simp only [← red_zero,diff,map_sub,map_mul,ht]

theorem H_step (u : ℤ_[2]) (hk : k ≤ n+1) :
    H o e I k (u+2^(n+1)) = H o e I k u := by
  apply H_eq o e I _ hk
  rw [map_add,(red_zero (n+1) _).mpr (dvd_refl _),add_zero]

def V (u : ℤ_[2]) (m k : ℕ) : ℂ := D o e I m u * (((2:ℂ)^k)⁻¹)^12

def E (n : ℕ) (u : ℤ_[2]) : ℂ :=
  V o e I u (n+2) 0 ^ 2 * V o e I u n 2 / V o e I u (n+1) 1 ^ 3

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fact p.Prime] {u : ℤ_[2]}

theorem E_value (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) (hu : IsUnit u) (n : ℕ) :
    E o e J.val n u = -D o e J.val (n+2) u / D o e J.val (n+2) (u+2^(n+1)) := by
  have h₁ := ne o e hd J hi hu (n+1)
  have h₂ := ne o e hd J hi (shift_unit hu n) (n+2)
  have hp := prod o e hd J hi hu n
  unfold E V
  field_simp
  linear_combination D o e J.val (n+2) u * hp

theorem norm (hd : 2∣N) (J : (Ideal A)⁰) (hi : Clean J.val 2) (hu : IsUnit u) (n : ℕ) :
    E o e J.val n u * E o e J.val n (u+2^(n+1)) = 1 := by
  have ht : D o e J.val (n+2) (u+2^(n+1)+2^(n+1)) = D o e J.val (n+2) u := by
    have hx : red (n+2) (u+2^(n+1)+2^(n+1)) = red (n+2) u := by
      rw [← sub_eq_zero,← map_sub,red_zero]
      exact ⟨1,by ring⟩
    unfold D; rw [H_eq o e J.val hx le_rfl]
  rw [E_value o e hd J hi hu,E_value o e hd J hi (shift_unit hu n),ht]
  have h₁ := ne o e hd J hi hu (n+2)
  have h₂ := ne o e hd J hi (shift_unit hu n) (n+2)
  field_simp

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.flip_digit
#print axioms DotsCurve.Center.Receiver.CM.Tate.E_value
#print axioms DotsCurve.Center.Receiver.CM.Tate.norm