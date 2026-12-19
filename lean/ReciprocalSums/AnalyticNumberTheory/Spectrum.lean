import ReciprocalSums.AnalyticNumberTheory.Projection
import ReciprocalSums.FiniteFourierAnalysis.FiniteDftParseval
import ReciprocalSums.FiniteFourierAnalysis.FiniteDftShiftPhase
import ReciprocalSums.FiniteFourierAnalysis.TensorFourierTest

open Finset Conjectures.QuadraticPrimes
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.Analysis.InverseTheorem

variable {M : ℕ} [NeZero M]

def packet (M H : ℕ) (f : ℤ → ℝ) (x : ZMod M) : ℂ :=
  ∑ n ∈ Ioc 0 H, if (n:ZMod M) = x then (f n:ℂ) else 0

theorem packet_sum (H : ℕ) (f : ℤ → ℝ) (g : ZMod M → ℂ) :
    ∑ x : ZMod M, packet M H f x * g x = ∑ n ∈ Ioc 0 H, (f n:ℂ) * g n := by
  unfold packet
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun n _ => by simp [ite_mul]

theorem exact_zero {q : ℕ} (hq : 0 < q) (H : ℕ) (f : ℤ → ℝ) (g : ZMod q → ℂ) :
    (∑ n ∈ Ioc 0 H, (center H q f n:ℂ) * g n) = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [← packet_sum]
  refine sum_eq_zero fun a _ => ?_
  have he : packet q H (center H q f) a = 0 := by
    rw [packet,← sum_filter]
    change (∑ n ∈ fiber H a, (center H q f n:ℂ)) = _
    rw [← Complex.ofReal_sum,balanced,Complex.ofReal_zero]
  rw [he,zero_mul]

theorem dft_vanish {q : ℕ} (hq : 0 < q) (H : ℕ) (f : ℤ → ℝ)
    (k : ZMod M) (hk : (q:ZMod M)*k = 0) :
    ZMod.dft (packet M H (center H q f)) k = 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  let g := fun x : ZMod q => (ZMod.stdAddChar (-((x.val:ZMod M)*k)) : ℂ)
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  simp_rw [mul_comm (ZMod.stdAddChar _ : ℂ)]
  rw [packet_sum H _ (fun x : ZMod M => ZMod.stdAddChar (-(x*k)))]
  refine Eq.trans ?_ (exact_zero hq H f g)
  refine sum_congr rfl fun n _ => ?_
  have he : (n:ZMod M)*k = ((n%q:ℕ):ZMod M)*k := by
    conv_lhs => rw [← Nat.mod_add_div n q]
    rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_comm (q:ZMod M),mul_assoc,hk,mul_zero,add_zero]
  simp only [g,ZMod.val_natCast,he]

theorem outside {q : ℕ} (hq : 0 < q) (H : ℕ) (f : ℤ → ℝ) (g : ZMod M → ℂ) :
    (∑ k : ZMod M with (q:ZMod M)*k ≠ 0,
      ZMod.dft (packet M H (center H q f)) k * star (ZMod.dft g k)) =
      (M:ℂ) * ∑ n ∈ Ioc 0 H, (center H q f n:ℂ) * star (g n) := by
  have he := LeventFiniteDftParseval M (packet M H (center H q f)) g
  rw [packet_sum H _ (fun x => star (g x))] at he
  refine Eq.trans (sum_subset (filter_subset _ _) ?_) he
  intro k hk hn
  have hh : (q:ZMod M)*k = 0 := by simpa using hn
  rw [dft_vanish hq H f k hh,zero_mul]

theorem shifted_outside {q : ℕ} (hq : 0 < q) (H : ℕ) (f : ℤ → ℝ)
    (g : ZMod M → ℂ) (a : ZMod M) :
    (∑ k : ZMod M with (q:ZMod M)*k ≠ 0,
      ZMod.dft (packet M H (center H q f)) k *
        star (ZMod.stdAddChar (a*k) * ZMod.dft g k)) =
      (M:ℂ) * ∑ n ∈ Ioc 0 H, (center H q f n:ℂ) * star (g (n+a)) := by
  refine Eq.trans ?_ (outside hq H f (fun x => g (x+a)))
  exact sum_congr rfl fun k _ => by rw [LeventFiniteDftShiftPhase M g a k]

end ReciprocalSums.Analysis.InverseTheorem
end
