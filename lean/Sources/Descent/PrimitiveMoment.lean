import ReceiverFourier
import ReceiverTateFibre

/-! Exact finite primitive moments, with *both* lowerings eliminated
on true CM points. This does not assume or assert the existence of
one integral disk measure realizing all these finite transforms. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {n : ℕ} {K : Type*} [Field K] [CharZero K]
variable (θ : AddChar (ZMod (2^n)) K) (ψ : AddChar (R n) K)

def raw (G : U n → K) (x : R n) : K :=
  (∑ u : U n, ψ (-(x*(u:R n))) * G u)/Fintype.card (R n)

def moment (G : U n → K) : K :=
  ∑ x : R n, invChar θ x * raw ψ G x

def sum (G : U n → K) := ∑ u : U n, char θ u * G u

theorem fourier (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive) (G : U n → K) :
    kernel θ ψ 1 * moment θ ψ G = sum θ G := by
  unfold moment raw sum
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,← support θ ψ hn ht,← mul_div_assoc,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp_rw [← mul_assoc,← Finset.sum_div,← Finset.sum_mul,invert θ ψ hz]
  have hc : (Fintype.card (R n):K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp

theorem anti (hn : 0<n) (ht : θ.IsPrimitive) {F : U n → K}
    (h : ∀ u : U n, F (flip n*u)=F u) : sum θ F = 0 := by
  have he : char θ (flip n) * sum θ F = sum θ F := by
    unfold sum
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft (flip n)) (fun u : U n => char θ u * F u))
    refine Finset.sum_congr rfl (fun u _ => ?_)
    change _ = char θ (flip n*u) * F (flip n*u)
    rw [char_mul,mul_assoc,h]
  rw [← sub_eq_zero,← sub_one_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (char_flip θ hn ht))

variable {A : Type} [CommRing A] {p N : ℕ} {f : Form p N}
variable (o : Oriented A f) (e : A →+* ℤ_[2]) (I : Ideal A)

def modified (G : U n → K) (L : AddSubgroup A → AddSubgroup A → K) (u : U n) : K :=
  G u+L (descendant o e I u (n+1)) (descendant o e I u n)

theorem deplete (hn : 0<n) (ht : θ.IsPrimitive) (G : U n → K)
    (L : AddSubgroup A → AddSubgroup A → K) :
    sum θ (modified o e I G L) = sum θ G := by
  let V := fun u : U n => L (descendant o e I u (n+1)) (descendant o e I u n)
  have hv : sum θ V = 0 := anti θ hn ht (fun u => by
    dsimp only [V]
    rw [projected o e I _ le_rfl,projected o e I _ (by omega)])
  unfold sum modified
  simp_rw [mul_add,Finset.sum_add_distrib]
  exact add_eq_left.mpr hv

theorem interpolate (hn : 0<n) (ht : θ.IsPrimitive) (hz : ψ.IsPrimitive)
    (G : U n → K) (L : AddSubgroup A → AddSubgroup A → K) :
    kernel θ ψ 1 * moment θ ψ (modified o e I G L) = sum θ G := by
  rw [fourier θ ψ hn ht hz,deplete θ o e I hn ht]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.fourier
#print axioms DotsCurve.Center.Receiver.CM.Tate.anti
#print axioms DotsCurve.Center.Receiver.CM.Tate.interpolate