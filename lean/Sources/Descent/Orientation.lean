import ReceiverLogUnit
import ReceiverOrder

/-! Match the split 2-adic orientation with an honest finite level
projection. For every dyadic sublevel, the kernel is the exact ideal
power, not just an equality at the first residue field. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM
open AstraQuadraticOrder Algebra NumberField Ideal
open scoped Classical nonZeroDivisors

variable {A : Type} [CommRing A] {ω r : A} {p N : ℕ}

theorem oriented_two (hr : r^2 = -(p:A)) (hw : 2*ω=1+r)
    (π₂ : A →+* ZMod 2) :
    ∃ r' ω' : A, r'^2 = -(p:A) ∧ 2*ω'=1+r' ∧ π₂ ω'=0 := by
  rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) (π₂ ω) with h|h
  · exact ⟨r,ω,hr,hw,h⟩
  exact ⟨-r,1-ω,by simpa using hr,by linear_combination -hw,by simp [h]⟩

theorem even_projection (πN : A →+* ZMod N) (hd : 2 ∣ N)
    (h : (ZMod.castHom hd (ZMod 2)) (πN ω) = 0) :
    (2:ZMod N) ∣ πN ω := by
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (πN ω)
  rw [← hb,map_intCast,CharP.intCast_eq_zero_iff (ZMod 2) 2] at h
  obtain ⟨t,rfl⟩ := h
  rw [← hb,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat]
  exact dvd_mul_right _ _

theorem dyadic_in_kernel {n : ℕ} (e : A →+* ZMod (2^n)) (h : (2:ZMod (2^n)) ∣ e ω) :
    dyadic ω^n ≤ RingHom.ker e := by
  have he : Ideal.map e (dyadic ω^n) = ⊥ := by
    rw [Ideal.map_pow,dyadic,Ideal.map_sup,Ideal.map_span,Ideal.map_span,
      Set.image_singleton,Set.image_singleton,map_ofNat,
      sup_eq_left.mpr (span_singleton_le_span_singleton.mpr h),span_singleton_pow,
      span_singleton_eq_bot]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using (CharP.cast_eq_zero (ZMod (2^n)) (2^n))
  intro x hx
  have ha := Ideal.mem_map_of_mem e hx
  rw [he] at ha
  exact ha

variable [IsDedekindDomain A] [Infinite A]

theorem dyadic_kernel {n : ℕ} (hnorm : absNorm (dyadic ω) = 2)
    (e : A →+* ZMod (2^n)) (h : (2:ZMod (2^n)) ∣ e ω) :
    dyadic ω^n = RingHom.ker e := by
  have he : Function.Surjective e := fun u => by
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective u
    exact ⟨t,map_intCast _ _⟩
  have hk : absNorm (RingHom.ker e) = 2^n := by
    rw [absNorm_eq_natCard,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective he).toEquiv,
      Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr (dyadic_in_kernel e h)
  have h := congrArg (absNorm (S:=A)) hI
  rw [map_pow,hnorm,map_mul,hk] at h
  have ht := absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^n)
    (h.symm.trans (mul_one _).symm))
  rw [hI,ht,Ideal.mul_top]

omit [Infinite A] in
theorem conj_power {n : ℕ} {x y : A} (h : (2:A)∣ω*(1-ω)) (h₂ : (2:A) ≠ 0)
    (hx : dyadic ω^n=span {x}) (hy : x*y=2^n) :
    dyadic (1-ω)^n = span {y} := by
  have nx : x ≠ 0 := left_ne_zero_of_mul (hy.symm ▸ pow_ne_zero n h₂)
  apply mul_left_cancel₀ (show span {x} ≠ 0 from fun hx0 => nx (span_singleton_eq_bot.mp hx0))
  rw [span_singleton_mul_span_singleton,← hx,← mul_pow,dyadic_mul h,span_singleton_pow,hy]

end DotsCurve.Center.Receiver.CM
#print axioms DotsCurve.Center.Receiver.CM.oriented_two
#print axioms DotsCurve.Center.Receiver.CM.dyadic_kernel
#print axioms DotsCurve.Center.Receiver.CM.conj_power