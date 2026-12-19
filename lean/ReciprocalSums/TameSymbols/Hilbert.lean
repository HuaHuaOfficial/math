import ReciprocalSums.TameSymbols.Conjugation
import ReciprocalSums.Arithmetic.Jacobi
import ReciprocalSums.Arithmetic.Steinberg

/-!
# The two tame generators pair nontrivially with the auxiliary prime

Only the residue of the conjugate generator is needed. The first
generator is recovered from the product identity, without assuming
the split prime itself principal.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.HilbertSymbols ReciprocalSums.Diophantine.Parity
variable {r : ℕ} [hr : Fact r.Prime]

theorem residue_nonsquare {x : ℤ_[r]} (hx : ¬IsSquare (PadicInt.toZMod x)) :
    ‖(x:ℚ_[r])‖=1 ∧ ¬IsSquare (x:ℚ_[r]) := by
  have hx0 : PadicInt.toZMod x≠0 := by intro he;apply hx;rw [he];exact IsSquare.zero
  have hu := (Sq.mod_unit _).mp hx0
  refine ⟨hu,?_⟩
  intro he
  obtain ⟨a,ha⟩ := (isSquare_iff_exists_sq _).mp he
  have h : ‖a‖≤1 := by
    have h' : ‖(x:ℚ_[r])‖=1 := hu
    rw [ha,norm_pow] at h'
    nlinarith [_root_.norm_nonneg a]
  let z : ℤ_[r] := ⟨a,h⟩
  have hz : x=z^2 := PadicInt.ext ha
  exact hx (hz.symm ▸ (IsSquare.sq z).map PadicInt.toZMod)

theorem aux_self (h : r%8=1) : H (r:ℚ_[r]) (r:ℚ_[r])=0 := by
  have h₀ : r≠2 := by omega
  have ho := hr.out.odd_of_ne_two h₀
  have h1 : r%4≠3 := by omega
  rw [self,at_neg_one h₀,H_two,Htwo,eps_odd ho,ite_eq_right h1,
    ord_odd_unit ho,ord_unit (show ‖(-1:ℚ_[2])‖=1 by simp)]
  ring

theorem aux_power (h : r%8=1) (n : ℕ) : H (r:ℚ_[r]) ((r:ℚ_[r])^n)=0 := by
  have hn : (r:ℚ_[r])≠0 := Nat.cast_ne_zero.mpr hr.out.ne_zero
  induction n with
  | zero => rw [pow_zero,square_right _ one_ne_zero IsSquare.one]
  | succ n ih => rw [pow_succ,mul_right _ (pow_ne_zero n hn) hn,ih,aux_self h,zero_add]

theorem aux_pair {x y : ℚ_[r]} {n : ℕ} (h : r%8=1)
    (he : x*y=(r:ℚ_[r])^n) (hu : ‖y‖=1) (hy : ¬IsSquare y) :
    H (r:ℚ_[r]) x=1 ∧ H (r:ℚ_[r]) y=1 := by
  have ho : Odd (r:ℚ_[r]).valuation := by rw [Padic.valuation_p];exact odd_one
  have h₂ := odd_nonsquare (by omega : r≠2) ho hu hy
  have hn := mul_ne_zero_iff.mp (show x*y≠0 by
    rw [he];exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.out.ne_zero))
  have hh := aux_power h n
  rw [←he,mul_right _ hn.1 hn.2,h₂] at hh
  exact ⟨(eq_neg_of_add_eq_zero_left hh).trans (bit_neg _),h₂⟩

variable {A : Type*} [CommRing A] [IsDomain A]
    [Algebra.IsQuadraticExtension ℤ A] {x : A} {n : ℕ}

theorem tame_pair (hm : r%8=1) (he : Algebra.norm ℤ x=(r:ℤ)^n)
    {f : A →+* ZMod r} (hns : ¬IsSquare (f (bar A x)))
    {g : A →+* ℤ_[r]} (hg : ∀ a, PadicInt.toZMod (g a)=f a) :
    H (r:ℚ_[r]) (g x:ℚ_[r])=1 ∧ H (r:ℚ_[r]) (g (bar A x):ℚ_[r])=1 := by
  rw [←hg] at hns
  obtain ⟨hu,hy⟩ := residue_nonsquare hns
  apply aux_pair (n:=n) hm _ hu hy
  rw [←PadicInt.coe_mul,←map_mul,norm_bar,he,Int.cast_pow,Int.cast_natCast,
    map_pow,map_natCast,PadicInt.coe_pow,PadicInt.coe_natCast]

end ReciprocalSums.TameSymbols
