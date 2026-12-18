import DotsFrobeniusOrder

/-! CP155. A single simultaneous identity for the two oriented
depletion products and the scalar Frobenius factors in characteristic
two. The finite order is calculated, not supplied as a hypothesis. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries
variable {k : Type*} [Field k] [CharP k 2] (ρ : ℤ_[2] →+* k)

def depleted (q : ℕ) (b : ℤ_[2]) : PowerSeries k :=
  1 - C (((q:k)+1)/(q:k)) * gammaSeries ρ b + C ((q:k)⁻¹) * gammaSeries ρ (b+b)

def scalarPair (b : ℤ_[2]) : PowerSeries k :=
  (gammaSeries ρ b - 1)^2 * (gammaSeries ρ (-b) - 1)^2

def arithmetic (S : Finset ℕ) (b : ℕ → ℤ_[2]) : PowerSeries k :=
  ∏ q ∈ S, scalarPair ρ (b q)

def measures (S : Finset ℕ) (b : ℕ → ℤ_[2]) : PowerSeries k :=
  ∏ q ∈ S, (depleted ρ q (b q) * depleted ρ q (-b q))

theorem depleted_eq {q : ℕ} (hq : Odd q) (b : ℤ_[2]) :
    depleted ρ q b = (gammaSeries ρ b-1)^2 := by
  have h₂ : (2:k) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero k 2
  have h₂' : (2:PowerSeries k) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C (R:=k)) h₂
  have ho : (q:k) = 1 := by
    obtain ⟨n,rfl⟩ := hq
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,h₂,zero_mul,zero_add]
  rw [depleted,gamma_add,ho,one_add_one_eq_two,h₂,zero_div,inv_one,map_zero,map_one,
    zero_mul,sub_zero,one_mul,sub_sq,h₂']
  ring

theorem same_product {S : Finset ℕ} {b : ℕ → ℤ_[2]} (h : ∀ q ∈ S, Odd q) :
    measures ρ S b = arithmetic ρ S b := by
  apply Finset.prod_congr rfl
  intro q hq
  rw [depleted_eq ρ (h q hq),depleted_eq ρ (h q hq)]
  rfl

theorem scalar_order {b : ℤ_[2]} (hb : b ≠ 0) :
    order (scalarPair ρ b) = ↑(4 * 2^b.valuation : ℕ) := by
  have he : (-b).valuation = b.valuation := by
    have h := congrArg PadicInt.valuation (neg_sq b)
    simp only [PadicInt.valuation_pow] at h
    omega
  rw [scalarPair,order_mul,order_pow,order_pow,gamma_order ρ hb,
    gamma_order ρ (neg_ne_zero.mpr hb),he,nsmul_eq_mul]
  push_cast
  ring

theorem arithmetic_order {S : Finset ℕ} {b : ℕ → ℤ_[2]} (h : ∀ q ∈ S, b q ≠ 0) :
    order (arithmetic ρ S b) = ↑(∑ q ∈ S, 4 * 2^(b q).valuation : ℕ) := by
  rw [arithmetic,order_prod,Nat.cast_sum]
  exact Finset.sum_congr rfl fun q hq => scalar_order ρ (h q hq)

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.same_product
#print axioms DotsCurve.Horizontal.arithmetic_order