import ReciprocalSums.LocalFields.OneLocal

/-! The fixed part of the elementary two-extension unramified
outside the dyadic places. A conjugation-invariant sign lifts
to a rational sign supported at two and the discriminant prime. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule G5.RootChar
open scoped Classical

variable {d : ℕ} {δ i z : ZI}

theorem divisors_two_prime {n : ℕ} (hd : d.Prime) (h : n ∣ 2*d) :
    n=1 ∨ n=2 ∨ n=d ∨ n=2*d := by
  by_cases h2 : 2∣n
  · obtain ⟨b,rfl⟩ := h2
    have hb := (Nat.dvd_prime hd).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp h)
    rcases hb with hh|hh
    · exact Or.inr (Or.inl (by rw [hh,mul_one]))
    exact Or.inr (Or.inr (Or.inr (by rw [hh])))
  have hc : Nat.Coprime 2 n := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  rcases (Nat.dvd_prime hd).mp (hc.symm.dvd_of_dvd_mul_left h) with he|he
  · exact Or.inl he
  exact Or.inr (Or.inr (Or.inl he))

theorem small_square_fixed {n : ℤ} {y : ZI} {x : GI}
    (hd : d.Prime) (hr : δ^2= -(d:ZI)) (hi : i^2= -1) (hz : z^2=2)
    (h : n.natAbs∣2*d) (hy : y^2=(n:ZI))
    (hx : x • δ=δ) (hxi : x • i=i) (hxz : x • z=z) : x • y=y := by
  have he : ∃ b : ZI, b^2=(n.natAbs:ZI) ∧ x • b=b := by
    rcases divisors_two_prime hd h with e|e|e|e
    · exact ⟨1,by rw [e];simp,smul_one _⟩
    · exact ⟨z,by rw [e];simpa,hxz⟩
    · exact ⟨i*δ,by rw [mul_pow,hi,hr,e];ring,by rw [i_mul,hxi,hx]⟩
    exact ⟨z*(i*δ),by rw [mul_pow,mul_pow,hz,hi,hr,e];push_cast;ring,
      by rw [i_mul,i_mul,hxz,hxi,hx]⟩
  obtain ⟨b,hb,hb'⟩ := he
  rcases natAbs_cases (n:=n) rfl with hm|hm
  · apply same_square_fixed _ x hb'
    rw [hy,hb]
    simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a:ZI)) hm
  apply same_square_fixed (s:=i*b) _ x (by rw [i_mul,hxi,hb'])
  rw [hy,mul_pow,hi,hb,neg_one_mul]
  simpa using congrArg (fun a : ℤ => (a:ZI)) hm

theorem odd_rational_fixed (hd : d.Prime)
    (hr : δ^2= -(d:ZI)) (hi : i^2= -1) (hz : z^2=2)
    {ψ : GI →* Bit} (hc : Continuous ψ)
    (ho : ∀ p : ℕ, p.Prime → ¬p∣2 → p≠d → ∀ σ, AtInertia p σ → ψ σ=1)
    (x : base δ) (hxi : x.val • i=i) (hxz : x.val • z=z) : ψ x.val=1 := by
  obtain ⟨n,_,hs,hN,y,hy⟩ := G5.RootChar.finite_support ψ hc {2,d} (by
    intro p hp he
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
    exact ho p hp (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he.1) he.2)
  have hn : n.natAbs ∣ 2*d := ReciprocalSums.Diophantine.Parity.dvd_support hs (by
    intro p hp hm
    have h := hN p hp hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with e|e
    · rw [e]
      exact dvd_mul_right _ _
    rw [e]
    exact dvd_mul_left _ _)
  exact (hy.2 _).mpr (small_square_fixed hd hr hi hz hn hy.1 x.property hxi hxz)

end ReciprocalSums.OnePlace
