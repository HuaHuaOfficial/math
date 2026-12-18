import ReceiverDyadicTable
import ReceiverInverseFourier

/-! Unit-supported finite distributions at every level, with exactly
the geometric Tate values, including the mass and imprimitive levels.
The evaluation of products is tested against any single additive
logarithm. This has no bounded-integrality assertion built in. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) (log : ℂ → K)

def distribution (I : Ideal A) (ψ : AddChar (M n) K) : M n → K :=
  recover ψ (log ∘ finite S o I n)

def down (n : ℕ) : M (n+1) →+* M n :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _

def double (n : ℕ) (j : M n) : M (n+1) :=
  red (n+1) (2*(red_onto n j).choose)

theorem double_red (n : ℕ) (x : ℤ_[2]) :
    double n (red n x) = red (n+1) (2*x) := by
  have h := (red_onto n (red n x)).choose_spec
  rw [← sub_eq_zero,← map_sub,red_zero] at h
  rwa [double,← sub_eq_zero,← map_sub,red_zero,pow_succ',← mul_sub,
    mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])≠0)]

theorem double_mul (n : ℕ) (x : M (n+1)) (j : M n) :
    double n (down n x * j) = x * double n j := by
  obtain ⟨a,rfl⟩ := red_onto (n+1) x
  obtain ⟨b,rfl⟩ := red_onto n j
  rw [show down n (red (n+1) a)=red n a from red_compat (Nat.le_succ _) a,
    ← map_mul,double_red,double_red,← map_mul,mul_left_comm]

theorem exact_table (I : Ideal A) (ψ : AddChar (M n) K) (hp : ψ.IsPrimitive)
    (x : ℤ_[2]) :
    integral ψ (distribution S o log I ψ) (red n x) = log (table S o I n x) := by
  rw [distribution,recover_at ψ hp,Function.comp_apply,finite_red]

theorem compatible (I : Ideal A) (ψ : AddChar (M (n+1)) K) (φ : AddChar (M n) K)
    (hp : ψ.IsPrimitive) (hq : φ.IsPrimitive) (ht : ∀ x, φ x = ψ (double n x)) :
    push (down n) (distribution S o log I ψ) = distribution S o log I φ := by
  refine lower_recover ψ hp φ hq (down n) (double n) ?_ _ _ ?_
  · intro x j;rw [ht,double_mul]
  intro j
  obtain ⟨x,rfl⟩ := red_onto n j
  simp only [Function.comp_apply,double_red,finite_red,twice]

theorem center_mass (I : Ideal A) (ψ : AddChar (M n) K) (hp : ψ.IsPrimitive) :
    (∑ x, distribution S o log I ψ x) = log (S.eis o (I*dyadic S.ω)) := by
  have h := exact_table S o log I ψ hp 0
  simpa only [map_zero,integral,mul_zero,AddChar.map_zero_eq_one,one_mul,zero_at] using h

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem supported (hd : 2∣N) (hm : p%8=7) (J : (Ideal A)⁰) (hi : Clean J.val 2)
    (hlog : ∀ z w, z*w=1 → log z + log w = 0)
    (ψ : AddChar (M (n+1)) K) {x : M (n+1)} (hx : ¬IsUnit x) :
    distribution S o log J.val ψ x = 0 :=
  vanishes ψ _ (fun j => hlog _ _ (finite_pair S o hd hm J hi n j)) hx

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.exact_table
#print axioms DotsCurve.Center.Receiver.CM.Tate.compatible
#print axioms DotsCurve.Center.Receiver.CM.Tate.supported
#print axioms DotsCurve.Center.Receiver.CM.Tate.center_mass