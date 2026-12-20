import ReciprocalSums.TraceDivisibility.Strict

/-! On a chosen companion the extension homomorphism is a genuine
bijection of point groups, not just an isomorphism modulo powers of 2.
Moreover both torsion subgroups have exponent 2. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}


theorem cut_no_odd (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {d : ℕ} (ho : Odd d) (P : Points (fieldParam χ m))
    (ht : d • P=0) : P=0 := by
  obtain ⟨j⟩ := dyadic_embedding h hd
  have hj : j.toRingHom (fieldParam χ m)=(m:ℚ_[2]) :=
    (j.commutes _).trans (by simp)
  let F := pointHom j.toRingHom hj
  have hi : Function.Injective F := onPoints_injective j.toRingHom hj
  apply hi
  rw [map_zero]
  exact dyadic_no_odd (sample_dyadic s) (Rat.cast_ne_zero.mpr s.gates.1.ne')
    (by exact_mod_cast s.gates.2.1.ne) ho _ (by rw [← map_nsmul,ht,map_zero])

theorem all_rational (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Function.Bijective (extend χ m) := by
  refine ⟨extend_inj χ m,?_⟩
  intro P
  obtain ⟨τ,hτ⟩ : ∃ τ, χ τ≠1 := by
    by_contra! hh
    have he : χ=1 := by ext σ : 1; exact hh σ
    have hq : IsSquare (-(p:ℚ)) := by simpa using (hd.eq_iff cuts_one).mp he
    exact (neg_neg_of_pos (by exact_mod_cast hP.out.pos : (0:ℚ)<p)).not_ge hq.nonneg
  obtain ⟨T,V,d,he,ho,ht,-⟩ := odd_correction s h hd hτ P
  exact ⟨T,by rw [he,cut_no_odd s h hd ho _ ht,add_zero]⟩

def integralIso (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) : Points m ≃+ Points (fieldParam χ m) :=
  AddEquiv.ofBijective (extend χ m) (all_rational s h hd)

theorem cut_torsion (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {P : Points (fieldParam χ m)} (ht : IsOfFinAddOrder P) :
    (2:ℕ) • P=0 := by
  obtain ⟨k,hk,hkP⟩ := ht.exists_nsmul_eq_zero
  obtain ⟨n,d,ho,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
  obtain ⟨hn,hl,hs,hu⟩ := geom_values s hd hP.out
  rw [mul_comm,mul_smul] at hkP
  exact primary_two hn hl hs hu (cut_no_odd s h hd ho _ hkP)

theorem geometric_equality (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) (P : Geom m) :
    P ∈ overQuadratic m χ ↔ ∃ Q : Points m, base m Q=P := by
  rw [cut_points]
  constructor
  · rintro ⟨T,rfl⟩
    obtain ⟨U,rfl⟩ := (all_rational s h hd).2 T
    exact ⟨U,(over_extend χ U).symm⟩
  rintro ⟨Q,rfl⟩
  exact ⟨_,over_extend χ Q⟩

end ReciprocalSums.TraceDivisibility
