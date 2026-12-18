import ReceiverTateHorizontal
import ReceiverDyadicTable

/-! Individual algebraicity of every CM discriminant ratio before
taking any class product. No value of a cusp form itself is asserted
to be algebraic. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder Ideal
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem back_as_next (hm : p%8=7) (I : (Ideal A)⁰) :
    back S o I.val = jump o (dyadic (1-S.ω)) (I*Dyadic.prime S.ω).val := by
  have hs : Delta (lattice o (span {(2:A)}*I.val)) * (2:ℂ)^12 =
      Delta (lattice o I.val) := by simpa only [map_ofNat] using scale_D o 2 (by norm_num) I.val
  unfold back
  change _ = Delta (lattice o (I.val*dyadic S.ω)) /
    Delta (lattice o (I.val*dyadic S.ω*dyadic (1-S.ω)))
  rw [mul_assoc I.val,dyadic_mul (omega_even hm S.root S.half),mul_comm I.val (span {(2:A)}),
    ← hs]
  generalize Delta (lattice o (I.val*dyadic S.ω))=x
  generalize Delta (lattice o (span {(2:A)}*I.val))=y
  rw [mul_comm y,mul_div_mul_left _ _ (by norm_num : (2:ℂ)^12 ≠ 0)]

def seq (I : Ideal A) (u : ℤ_[2]) (n : ℕ) : ℂ :=
  D o S.e I n u / D o S.e I (n+1) u

theorem zero_D (I : Ideal A) (u : ℤ_[2]) : D o S.e I 0 u= Delta (lattice o I) := by
  have he : H o S.e I 0 u=I.toAddSubgroup := by
    ext x; change (x∈I ∧ (2:ℤ_[2])^0∣diff o S.e u x) ↔ x∈I
    simp
  rw [D,he];rfl

theorem starts (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) : Hop (back S o I.val) (seq S o I.val u 0) := by
  rw [seq,zero_D]
  have h : red 1 u = red 1 1 := (red_one hu).trans (map_one _).symm
  change Hop _ (_ / D o S.e I.val 1 u)
  unfold D
  rw [H_eq o S.e I.val h le_rfl]
  exact vertical_start S o hd hm I hi

theorem eis_as_ratio (I : (Ideal A)⁰) :
    S.eis o I.val = jump o (dyadic (1-S.ω)) I.val ^ 2 /
      jump o (dyadic (1-S.ω)) (I.val * dyadic (1-S.ω)) := by
  rw [DyadicAt.eis,S.v_original,S.v_normal,S.v_normal,DyadicAt.quotientIdeal,
    DyadicAt.quotientIdeal,pow_one,pow_two (dyadic _),← mul_assoc I.val,jump,jump]
  have h : Delta (lattice o (I.val*dyadic (1-S.ω))) ≠ 0 := Delta_ne o (I*Dyadic.prime _)
  have h' : Delta (lattice o (I.val*dyadic (1-S.ω)*dyadic (1-S.ω))) ≠ 0 :=
    Delta_ne o (I*Dyadic.prime _*Dyadic.prime _)
  field_simp

theorem E_as_ratio (hd : 2∣N) (I : (Ideal A)⁰) (hi : Clean I.val 2) {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) :
    E o S.e I.val n u =
      4096 * seq S o I.val u n / seq S o I.val u (n+1)^2 := by
  have h := ne o S.e hd I hi hu (n+1)
  have h' := ne o S.e hd I hi hu (n+2)
  unfold E V seq
  rw [show n+1+1 = n+2 from rfl]
  norm_num
  field_simp
  ring

variable [Module.Finite ℤ A]

theorem vertical (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) : IsIntegral ℚ (seq S o I.val u n) := by
  induction n with
  | zero =>
    apply (starts S o hd hm I hi hu).integral ℚ
    rw [back_as_next S o hm]
    exact horizontal S o hd hm _
  | succ n ih => exact (vertical_step o S.e hd I hi hu n).integral ℚ ih

theorem old_integral (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) : IsIntegral ℚ (S.eis o I.val) := by
  rw [eis_as_ratio,div_eq_mul_inv]
  exact ((horizontal S o hd hm I).pow 2).mul (horizontal S o hd hm (I*Dyadic.prime (1-S.ω))).inv

theorem value_integral (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    {u : ℤ_[2]} (hu : IsUnit u) (n : ℕ) : IsIntegral ℚ (E o S.e I.val n u) := by
  rw [E_as_ratio S o hd I hi hu,div_eq_mul_inv]
  exact ((isIntegral_natCast 4096).mul (vertical S o hd hm I hi hu n)).mul
    ((vertical S o hd hm I hi hu (n+1)).pow 2).inv

theorem table_integral (hd : 2∣N) (hm : p%8=7) (I : (Ideal A)⁰) (hi : Clean I.val 2)
    (m : ℕ) (x : ℤ_[2]) : IsIntegral ℚ (table S o I.val m x) := by
  induction m generalizing x with
  | zero => exact old_integral S o hd hm (I*Dyadic.prime S.ω)
  | succ m ih =>
    rcases even_or_unit x with he|hu
    · obtain ⟨y,rfl⟩ := he;rw [twice];exact ih y
    rw [oddValue_at S o _ hu]
    cases m with
    | zero =>
      change IsIntegral ℚ (first S o I.val)
      rw [eq_inv_of_mul_eq_one_left (first_norm S o hd hm I hi)]
      exact (old_integral S o hd hm (I*Dyadic.prime S.ω)).inv
    | succ n => exact value_integral S o hd hm I hi hu n

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.vertical
#print axioms DotsCurve.Center.Receiver.CM.Tate.table_integral