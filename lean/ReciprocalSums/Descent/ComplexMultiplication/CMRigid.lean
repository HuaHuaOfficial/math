import ReciprocalSums.Descent.ComplexMultiplication.CMDeletion
import ReciprocalSums.Descent.ComplexMultiplication.CMComparison

/-! A finite cusp test which *does* pass to CM values.
The simultaneous representation and the order-without-collisions
requirement are part of the statement, not assumed for all functions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open Tate IsUltrametricDist
open scoped Classical ENat
local notation "P₂" => PowerSeries (ZMod 2)
local notation "K₂" => ℂ_[2]

def reducedJ : P₂ := residue inverseJ

theorem ordJ : reducedJ.order = 1 := by
  change (residue inverseJ).order = ↑(1:ℕ)
  rw [PowerSeries.order_eq_nat]
  constructor
  · rw [at_two,ite_eq_left (by decide),odd_sigma _ (by decide),
      ite_eq_left (show IsSquare (1:ℕ) from ⟨1,rfl⟩)]
    exact one_ne_zero
  intro i hi
  rw [show i=0 by omega,at_two,ite_eq_right (by decide : ¬Odd (0:ℕ))]

def col (r : ℕ) : P₂ := if h : r ≠ 0 then PowerSeries.expand r h reducedJ else 0

theorem ord_col {r : ℕ} (hr : r ≠ 0) : (col r).order = r := by
  rw [col,dite_eq_left hr,PowerSeries.order_expand,ordJ,nsmul_eq_mul,mul_one]

def reduceCoeff : ℤ_[2] →+* P₂ := PowerSeries.C.comp PadicInt.toZMod

/-- The smallest weight carrying a NONZERO RESIDUE cannot cancel.
Even coefficients of smaller weight vanish in full before taking this coefficient. -/
theorem first {I : Type} [Fintype I] {w : I → ℕ} {Q : I → P₂}
    (hw : Function.Injective w) (ho : ∀ i, (Q i).order = w i) (c : I → ℤ_[2])
    (h : ∑ i, reduceCoeff (c i) * Q i = 0) :
    ∀ i, PadicInt.toZMod (c i) = 0 := by
  intro i
  by_contra hi
  let s := Finset.univ.filter fun j => PadicInt.toZMod (c j) ≠ 0
  have hn : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image s w hn
  have hk0 := (Finset.mem_filter.mp hk).2
  have he := congrArg (PowerSeries.coeff (w k)) h
  simp only [map_sum,map_zero,reduceCoeff,RingHom.comp_apply,PowerSeries.coeff_C_mul] at he
  rw [Finset.sum_eq_single k] at he
  · exact mul_ne_zero hk0 (PowerSeries.order_eq_nat.mp (ho k)).1 he
  · intro j _ hne
    by_cases hz : PadicInt.toZMod (c j) = 0
    · rw [hz,zero_mul]
    have hj : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have hlt := lt_of_le_of_ne (hmin j hj) (mt (fun heq => hw heq) hne.symm)
    rw [(PowerSeries.order_eq_nat.mp (ho j)).2 _ hlt,mul_zero]
  · simp

theorem even_norm {z : ℤ_[2]} (hz : PadicInt.toZMod z = 0) : ‖incl z‖ ≤ 1/2 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,Nat.cast_ofNat] at hz
  obtain ⟨k,rfl⟩ := hz
  rw [map_mul,map_ofNat,norm_mul,two_norm,incl_norm]
  exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)

theorem detect {I : Type} [Fintype I] {w : I → ℕ} {Q : I → P₂}
    (hw : Function.Injective w) (ho : ∀ i, (Q i).order = w i) (c : I → ℤ_[2])
    (h : ∑ i, reduceCoeff (c i) * Q i = 0)
    (Y : I → K₂) (hy : ∀ i, ‖Y i‖ ≤ 1) :
    ‖∑ i, incl (c i) * Y i‖ ≤ 1/2 := by
  apply Half.ultra _ _ (by norm_num)
  intro i _
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hy i)).trans (even_norm (first hw ho c h i))

/-- Monomials in q↦j(q)⁻¹ and q↦j(q^r)⁻¹. -/
def rectEval {R : Type} [CommRing R] (f : ℤ_[2] →+* R)
    {r k : ℕ} (c : Fin r × Fin k → ℤ_[2]) (x y : R) :=
  ∑ i, f (c i) * (x ^ i.1.val * y ^ i.2.val)

def code {r k : ℕ} (i : Fin r × Fin k) : ℕ := i.1.val + r*i.2.val

theorem code_inj {r k : ℕ} : Function.Injective (@code r k) := by
  intro i j h
  unfold code at h
  have he := congrArg (· % r) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.1.isLt,Nat.mod_eq_of_lt j.1.isLt] at he
  rw [he] at h
  have hn : r ≠ 0 := Nat.ne_of_gt (Nat.zero_le i.1.val |>.trans_lt i.1.isLt)
  exact Prod.ext (Fin.ext he) (Fin.ext (mul_left_cancel₀ hn (Nat.add_left_cancel h)))

theorem rect {r k : ℕ} (hr : r ≠ 0) (c : Fin r × Fin k → ℤ_[2])
    (h : rectEval reduceCoeff c reducedJ (col r) = 0)
    {x y : K₂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖rectEval incl c x y‖ ≤ 1/2 := by
  refine detect (Q:=fun i : Fin r × Fin k => reducedJ ^ i.1.val * col r ^ i.2.val)
    code_inj ?_ c h (fun i => x^i.1.val * y^i.2.val) ?_
  · intro i
    rw [PowerSeries.order_mul,PowerSeries.order_pow,PowerSeries.order_pow,ordJ,ord_col hr,
      code,Nat.cast_add,Nat.cast_mul,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    rw [mul_comm (r:ℕ∞)]
  intro i
  rw [norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ ‖x‖ ^ i.1.val) (pow_le_one₀ (norm_nonneg _) hy)).trans
    (pow_le_one₀ (norm_nonneg _) hx)

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {n p N q : ℕ} {π : A →+* ZMod N} {f : Form p N} [NeZero N]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ z, σ (o.i z) = incl (S.e z))
    (B : Reps A N q) (hd : 2∣N) (hm : p%8=7)
include hσ hd hm

/-- Both chart values are from the actual disk at the fixed place.
The result tests a degree < r numerator, not a claim that a given
pair of disk points is related by a specific r-isogeny. -/
theorem disk_rect {r k : ℕ} (hr : r ≠ 0) (c : Fin r × Fin k → ℤ_[2])
    (h : rectEval reduceCoeff c reducedJ (col r) = 0)
    (D : Fibre S.e o n) (d e : Disk A n) :
    ‖rectEval incl c (σ (Return.ji (D.genuine π B d))) (σ (Return.ji (D.genuine π B e)))‖ ≤
      1/2 :=
  rect hr c h (Return.crossed o S hσ hm hd D B d).1.le (Return.crossed o S hσ hm hd D B e).1.le

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
