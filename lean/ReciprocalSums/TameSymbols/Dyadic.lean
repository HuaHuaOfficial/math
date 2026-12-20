import ReciprocalSums.TameSymbols.Conjugation
import ReciprocalSums.ScalarActions.Divisors
import ReciprocalSums.ScalarActions.Every

/-!
# A dyadic class with local radical 5 at one place is odd at its conjugate

The dyadic generator has norm 2 to the odd class number. At one place
its unit part has the nontrivial mod-eight bit. Its sign can be chosen
to give radical 5, without changing its conjugate valuation.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open ReciprocalSums.Arithmetic.Scalar ReciprocalSums.HilbertSymbols ReciprocalSums.QuadraticOrders
open scoped Classical

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    {d : ℕ} {δ ω : A}

theorem single_generator (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ)
    {g : A →+* ℤ_[2]} (hg : (2:ℤ_[2])∣g ω) :
    ∃ y : A, y*bar A y=2^Fintype.card (ClassGroup A) ∧
      ‖(g y:ℚ_[2])‖=1 ∧ omg (g y:ℚ_[2])=1 := by
  obtain ⟨x,b,hx,hn,_,he,_,hb⟩ := generator hd (by omega) hδ hw
  obtain ⟨hh,_,ht⟩ := norm_residue hm hd7 (class_odd hd hδ hw) hb he
  exact ⟨bar A x,by rw [bar_bar,mul_comm];exact conj_divides hn,
    conjugate_omg hh hx ht hg⟩

theorem adapted_generator (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2=-(d:A)) (hw : 2*ω=1+δ) (F : A →+* ℚ_[2]) :
    ∃ y : A, y*bar A y=2^Fintype.card (ClassGroup A) ∧
      ‖F y‖=1 ∧ eps (F y)=0 ∧ omg (F y)=1 := by
  obtain ⟨g,hg⟩ := order_factor F
  have hh := map_dvd g (omega_even (by omega : d%8=7) hδ hw)
  rw [map_mul,map_ofNat] at hh
  have h2 : Prime (2:ℤ_[2]) := by simpa using (PadicInt.prime_p (p:=2))
  have h : ∃ y : A, y*bar A y=2^Fintype.card (ClassGroup A) ∧
      ‖(g y:ℚ_[2])‖=1 ∧ omg (g y:ℚ_[2])=1 := by
    rcases h2.dvd_or_dvd hh with he|he
    · exact single_generator hd hm hd7 hδ hw he
    exact single_generator hd hm hd7 (show (-δ)^2=-(d:A) by rw [neg_sq,hδ])
      (show 2*(1-ω)=1+ -δ by linear_combination -hw) he
  obtain ⟨y,hy,h1,he⟩ := h
  rw [←hg] at h1 he
  by_cases hz : eps (F y)=0
  · exact ⟨y,hy,h1,hz,he⟩
  have hy0 := norm_ne_zero_iff.mp (h1.trans_ne one_ne_zero)
  have hn : (-1:ℚ_[2])≠0 := by norm_num
  refine ⟨-y,by rw [map_neg,neg_mul_neg,hy],by rw [map_neg,norm_neg,h1],?_,?_⟩
  · rw [map_neg,←neg_one_mul (F y),eps_mul hn hy0,eps_neg_one]
    exact (by decide : ∀ a : ZMod 2, a≠0 → 1+a=0) _ hz
  rw [map_neg,←neg_one_mul (F y),omg_mul hn hy0,omg_neg_one,zero_add,he]

theorem ord_two_odd {n : ℕ} (hn : Odd n) : ord ((2:ℚ_[2])^n)=1 := by
  obtain ⟨k,hk⟩ := hn
  have h : (2:ℚ_[2])≠0 := by norm_num
  rw [hk,mul_comm 2 k,pow_succ,pow_mul,sq,
    ord_mul (mul_ne_zero (pow_ne_zero k h) (pow_ne_zero k h)) h,
    ord_mul (pow_ne_zero k h) (pow_ne_zero k h),twice,zero_add,ord_two]

end ReciprocalSums.TameSymbols
