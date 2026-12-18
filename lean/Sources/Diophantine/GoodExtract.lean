import DotsGoodProject

/-! Red63. Actual Fourier extraction by the integral projector.
No coefficient at a bad index is fixed. The target period lattice is
unchanged and the scale is multiplied by the single nonzero integer N. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace DotsMod.Projector
open DotsCurve.Center.Receiver.CM.QSeries
open DotsCurve.Center.Receiver.CM.Return.Landing
open UpperHalfPlane Finset ArithmeticFunction
open scoped Classical Real

variable {F : ℍ → ℂ} {b : ℕ → ℂ} {N M r : ℕ} {m : ℚ} {c : ℂ}

def series (b : ℕ → ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n : ℕ => b n * (qt z)^n) (F z)

/-- Includes all prime powers and products **away** from the chosen level.
Constant and bad coefficients are deliberately not given at N>1. -/
def agrees (m : ℚ) (N : ℕ) (c : ℂ) (b : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, N.Coprime n → b n = c*((euler m n:ℂ)/n)

theorem series.packet (hb : series b F) (hr : r ≠ 0) (z : ℍ) :
    HasSum (fun n : ℕ => if r∣n then (r:ℂ)*(b n*(qt z)^n) else 0)
      (packet r F z) := by
  let ζ := Complex.exp (2 * π * Complex.I / r)
  have hz : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp _ hr
  have he (i : Fin r) : qt (shift i z) = qt z * ζ^i.val := by
    unfold qt ζ
    rw [←Complex.exp_nat_mul,←Complex.exp_add]
    change Complex.exp (2*π*Complex.I*((z:ℂ)+i.val/(r:ℂ))) = _
    congr 1
    ring
  let f := fun (i : Fin r) (n : ℕ) => b n * (qt (shift i z))^n
  have hs : HasSum (fun n => ∑ i : Fin r, f i n) (Projector.packet r F z) :=
    hasSum_sum (f:=f) (fun i _ => hb (shift i z))
  refine hs.congr_fun (fun n => ?_)
  simp only [f,he]
  have ht := root_filter hz (qt z) n
  rw [←Fin.sum_univ_eq_sum_range] at ht
  rw [←Finset.mul_sum,ht]
  split <;> ring

private theorem coefficient (hN : N≠0) (n : ℕ) :
    (∑ r ∈ N.divisors, if r∣n then moebius r else 0) =
      if N.Coprime n then (1:ℤ) else 0 := by
  have hd : {r ∈ N.divisors | r∣n} = (N.gcd n).divisors := by
    have h : N.gcd n ≠ 0 := (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hN)).ne'
    ext r
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    simp [h,hN]
  rw [←sum_filter,hd,←coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]

theorem series.clean (hb : series b F) (hN : N≠0) (z : ℍ) :
    HasSum (fun n : ℕ => if N.Coprime n then (N:ℂ)*(b n*(qt z)^n) else 0)
      (clean N F z) := by
  let w (r : ℕ) := moebius r*((N/r:ℕ):ℤ)
  let f := fun (r n : ℕ) => (w r:ℂ) * (if r∣n then (r:ℂ)*(b n*(qt z)^n) else 0)
  have hs : HasSum (fun n => ∑ r ∈ N.divisors, f r n) (Projector.clean N F z) := by
    unfold Projector.clean
    simp only [zsmul_eq_mul]
    exact hasSum_sum (f:=f) (fun r hr =>
      (hb.packet (Nat.pos_of_mem_divisors hr).ne' z).mul_left (w r:ℂ))
  refine hs.congr_fun (fun n => ?_)
  symm
  calc
    (∑ r ∈ N.divisors, f r n) =
        ((∑ r ∈ N.divisors, if r∣n then moebius r else 0 : ℤ):ℂ) *
          ((N:ℂ)*(b n*(qt z)^n)) := by
      rw [Int.cast_sum,sum_mul]
      refine sum_congr rfl (fun r hr => ?_)
      have hd : ((N/r:ℕ):ℂ) * r = N := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hr)
      by_cases h : r∣n
      · simp only [f,w,h,ite_true,Int.cast_mul,Int.cast_natCast]
        rw [mul_assoc,←mul_assoc ((N/r:ℕ):ℂ),hd]
      · simp [f,h]
    _ = _ := by rw [coefficient hN];split <;> simp

theorem agrees.read (ha : agrees m N c b) (hN : 1<N) (n : ℕ) :
    (if N.Coprime n then b n else 0) = c * coeff m (N^2) 0 n := by
  by_cases h : N.Coprime n
  · rw [ite_eq_left h,ha n h,coeff]
    have hn : n ≠ 0 := by intro he; rw [he,Nat.coprime_zero_right] at h; omega
    have e : a m (N^2) 0 n = euler m n := by
      rw [a,ite_eq_right hn,euler]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
      have h₃ : ¬p ∣ N^2 :=
        fun h₄ => h₁.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (h₁.dvd_of_dvd_pow h₄) h₂)
      rw [factor,ite_eq_right h₃]
    rw [e]
  · rw [ite_eq_right h,coeff]
    obtain ⟨p,hp,hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp
      (show Nat.gcd N n ≠ 1 from h)
    have h₁ := dvd_trans hd (Nat.gcd_dvd_left N n)
    obtain ⟨k,rfl⟩ := dvd_trans hd (Nat.gcd_dvd_right N n)
    let _ : Fact p.Prime := ⟨hp⟩
    rw [a_bad (dvd_pow h₁ (by decide : (2:ℕ)≠0))]
    simp

theorem clean_value (hN : 1<N) (hb : series b F) (ha : agrees m N c b) (z : ℍ) :
    clean N F z = (N:ℂ)*c*eichler m (N^2) 0 z := by
  have h : Allow (N^2) 0 := by intro p _ _;simp
  refine (hb.clean (by omega : N≠0) z).unique ?_
  refine ((absolutely m h (qt_small z.im_pos)).hasSum.mul_left ((N:ℂ)*c)).congr_fun
    (fun n => ?_)
  have he := ha.read hN n
  by_cases hh : N.Coprime n
  · rw [ite_eq_left hh] at he ⊢
    rw [he]
    ring
  · rw [ite_eq_right hh] at he ⊢
    linear_combination (N:ℂ) * (qt z)^n * he

theorem law.good (hN : 1<N) (hm : M∣N) {G : AddSubgroup ℂ}
    (hf : law M G F) (hb : series b F) (ha : agrees m N c b) :
    law (N^2) G (fun z => arg m (N^2) 0 ((N:ℂ)*c) z) := by
  have e : Projector.clean N F = fun z : ℍ => arg m (N^2) 0 ((N:ℂ)*c) z :=
    funext (clean_value hN hb ha)
  rw [←e]
  exact hf.clean hm

end DotsMod.Projector
#print axioms DotsMod.Projector.series.clean
#print axioms DotsMod.Projector.agrees.read
#print axioms DotsMod.Projector.clean_value
#print axioms DotsMod.Projector.law.good