import ReciprocalSums.ModularProjectors.GoodSlice
import ReciprocalSums.CMForms.CMOrder

/-! Same-curve input to the actual AxisPair. The assertions about
the unknown map below are hypotheses, never axioms or an unconditional
modularity result. No Hecke relation is required at a finite set of primes,
and no Euler coefficient, nonramification order, bad-prime table, exact
translation or regularity at the other cusps is prescribed. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.ModularForms.Projector Return.Landing QSeries UpperHalfPlane ReciprocalSums.Selmer
open scoped Classical MatrixGroups

variable {M D N r : ℕ} {m δ : ℚ} {L : PeriodPair} {α β : ℂ}
  (E : ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
  {F : ℍ → ℂ} {b : ℕ → ℂ}

/-- A single coefficient suffices. Its index r is not assumed to be one,
and it may be supported entirely at the primes to be deleted. -/
theorem modular_of_branches (hN : 1<N) (hm : M∣N) (hr : 0<r) (hrN : r∣N)
    (hs : series b F) (hc : b r=(δ:ℂ)/E.r)
    (hi : Invariant M (fun z => periodMap E he (F z)))
    (hh : Eigen m N (fun z => periodMap E he (F z))) :
    Modular (m:=m) E (N^2) 0 ((N:ℚ)*r*δ) := by
  have hl : ReciprocalSums.ModularForms.Projector.law M L.lattice.toAddSubgroup F :=
    fun γ hg z => (period_kernel E he _).mp (by
      rw [map_sub,sub_eq_zero]
      exact hi γ hg z)
  have ha := (hh.away (period_kernel E he) hs).slice hr hrN
  have hb := ha.read hN (c:=(r:ℂ)*((δ:ℂ)/E.r)) (by rw [mul_one,hc])
  have hp := (hl.slice hr hrN hm).good hN (dvd_refl _) (hs.slice hr) hb
  have heq : (((N:ℚ)*r*δ:ℚ):ℂ)/E.r = (N:ℂ)*((r:ℂ)*((δ:ℂ)/E.r)) := by
    push_cast
    ring
  unfold Modular
  rw [heq]
  exact hp

theorem modular_nonconstant (hm : 0<M) (hd : 0<D)
    (hs : series b F)
    (hQ : ∀ n : ℕ, n≠0 → ∃ t:ℚ, b n=(t:ℂ)/E.r)
    (hn : ∃ z w, periodMap E he (F z) ≠ periodMap E he (F w))
    (hi : Invariant M (fun z => periodMap E he (F z)))
    (hh : Eigen m D (fun z => periodMap E he (F z))) :
    ∃ K : ℕ, 0<K ∧ 2∣K ∧ M∣K ∧ D∣K ∧ supports m K ∧
      ∀ N : ℕ, 0<N → K∣N → ∃ δ:ℚ, δ ≠ 0 ∧ Modular (m:=m) E (N^2) 0 δ := by
  have hnz : ∃ r : ℕ, 0<r ∧ b r ≠ 0 := by
    by_contra! hl
    have hc (z : ℍ) : F z=b 0 := by
      rw [←(hs z).tsum_eq,tsum_eq_single 0]
      · simp
      · intro n h
        rw [hl n (Nat.pos_of_ne_zero h),zero_mul]
    obtain ⟨z,w,h⟩ := hn
    exact h (by rw [hc z,hc w])
  obtain ⟨r,hr,hr'⟩ := hnz
  obtain ⟨d,hb⟩ := hQ r hr.ne'
  have hd' : d≠0 := by intro hz;apply hr';simp [hb,hz]
  have hm₀ : m≠0 := by
    intro hz
    exact E.valid.1 (he.trans (by simp [hz]))
  have hm₁ : m≠1 := by
    intro hz
    exact E.valid.2 (he.trans (by simp [hz]))
  let K := 2*M*D*bad m*r
  have hx : 2∣K := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_right _ _) _) _) _
  have hy : M∣K := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_left _ _) _) _) _
  have hw : D∣K := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hv : bad m ∣ K := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hz : r∣K := dvd_mul_left _ _
  have hdK : 0<K := by have := bad_pos hm₀ hm₁; unfold K;positivity
  refine ⟨K,hdK,hx,hy,hw,fun p _ h => h.trans hv,?_⟩
  intro N hp hKN
  have hn : 1<N := lt_of_lt_of_le (by decide : 1<2)
    (Nat.le_of_dvd hp (hx.trans hKN))
  have hh' : Eigen m N (fun z => periodMap E he (F z)) :=
    fun q _ hq => hh q (fun h => hq ((h.trans hw).trans hKN))
  refine ⟨(N:ℚ)*r*d,?_,modular_of_branches E he hn (hy.trans hKN) hr (hz.trans hKN)
    hs hb hi hh'⟩
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
    (Nat.cast_ne_zero.mpr hr.ne')) hd'

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
