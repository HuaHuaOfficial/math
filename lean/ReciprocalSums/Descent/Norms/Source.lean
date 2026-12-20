import ReciprocalSums.Descent.Norms.Orbit
import ReciprocalSums.ModularProjectors.GoodModular

/-! One actual rational chart and one actual Γ₀ level work simultaneously
for every height, every auxiliary prime avoiding that level, and every
large conductor primitive character. The input is the primitive-character bound, not a
nonvanishing hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open ReciprocalSums.ModularForms.Projector AxisPair Tate Velu UpperHalfPlane Filter Return.Landing
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders NumberField
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors TensorProduct MatrixGroups

variable {m ε δ:ℚ} {N K B D:ℕ} {L:PeriodPair} {α β:ℂ}
  (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β) (he:WP.lam L α β=(m:ℂ))

def Across (m:ℚ) (N:ℕ) (M:Model) : Prop :=
  ∀ (T q:ℕ) [Fact q.Prime], q≠2 → q.Coprime N →
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ)
        (c:CompanionData (T+q+4*N) m p χ),
        letI := cut_number_field c.2.2.2.2.1
        ∃ X:WithEis (cutField χ) p N q, Survives m M X

theorem across_period [NeZero N] (hN:1<N) (support:supports m N)
    (s:Sample K ε m) (hd:δ≠0) (hp:Modular (m:=m) E N 0 δ)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∃ (δ':ℚ) (M:Model), δ'≠0 ∧ ‖(δ':ℚ_[2])‖≤1 ∧ Match E M m δ' N ∧
      Param M m hN 0 (periodMap E he) ((δ':ℂ)/E.r) ∧ Across m N M := by
  obtain ⟨δ',hδ',hu',hP⟩ := normalize E hd hp
  obtain ⟨M,hM⟩ := match_period E he hN hδ' hP
  refine ⟨δ',M,hδ',hu',hM,(param_at_infty E he hN (allow_zero N) hδ' hM).1,?_⟩
  intro T q hq₀ hq hn
  obtain ⟨r,hr,χ,c,hx⟩ := sample_eis s T (by omega : 0<N)
    (support 2 Nat.prime_two (bad_even m)) hq hn
  let := cut_number_field c.2.2.2.2.1
  let := quadratic_order (cut_degree c.2.2.2.2.1)
  obtain ⟨X⟩ := hx
  have hm : r%8=7 := by have := c.2.1; omega
  have hu := (cut_arithmetic hr.out (by have := c.2.1; omega) c.2.2.2.2.1).2
  exact ⟨r,hr,χ,c,X,true_orbit E X hm hu hN support s he hδ' hu' hM hc⟩

theorem from_map (s:Sample K ε m) (hb:0<B) (hd:0<D)
    {F:ℍ→ℂ} {b:ℕ→ℂ} (hs:series b F)
    (hQ : ∀ n : ℕ, n≠0 → ∃ t:ℚ, b n=(t:ℂ)/E.r)
    (hn : ∃ z w, periodMap E he (F z) ≠ periodMap E he (F w))
    (hi : Invariant B (fun z => periodMap E he (F z)))
    (hh : Eigen m D (fun z => periodMap E he (F z))) :
    ∃ d:ℕ, 0<d ∧ 2∣d ∧ B∣d ∧ D∣d ∧ supports m d ∧
    ∀ r:ℕ, 0<r → d∣r →
    ∃ (hN:1<r^2) (δ:ℚ) (M:Model), δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match E M m δ (r^2) ∧
      Param M m hN 0 (periodMap E he) ((δ:ℂ)/E.r) ∧ Across m (r^2) M := by
  obtain ⟨d,hd,h2,hb',hd',hsup,h⟩ := modular_nonconstant E he hb hd hs hQ hn hi hh
  refine ⟨d,hd,h2,hb',hd',hsup,?_⟩
  intro r hr hrd
  have hr1 : 1<r := Nat.le_of_dvd hr (h2.trans hrd)
  have hp : 1<r^2 := one_lt_pow₀ hr1 (by decide)
  have hs' : supports m (r^2) := by
    intro p hP h
    exact ((hsup p hP h).trans hrd).trans (dvd_pow_self r (by decide : 2≠0))
  letI : NeZero (r^2) := ⟨by positivity⟩
  obtain ⟨δ,hδ,hp'⟩ := h r hr hrd
  exact ⟨hp,across_period E he hp hs' s hδ hp' (wide r)⟩

-- In particular, the auxiliary-prime universal quantifier is inhabited.
theorem Across.unbounded {M:Model} (ha:Across m N M) (hN:0<N) (T:ℕ) :
      ∃ (q:ℕ) (_:Fact q.Prime), T<q ∧ q≠2 ∧ q.Coprime N ∧
      ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ)
        (c:CompanionData (T+q+4*N) m p χ),
        letI := cut_number_field c.2.2.2.2.1
        ∃ X:WithEis (cutField χ) p N q, Survives m M X := by
  obtain ⟨q,hq,hq'⟩ := Nat.exists_infinite_primes (T+N+3)
  have hn : q.Coprime N := hq'.coprime_iff_not_dvd.mpr
    (fun h => (show N<q by omega).not_ge (Nat.le_of_dvd hN h))
  letI : Fact q.Prime := ⟨hq'⟩
  exact ⟨q,inferInstance,by omega,by omega,hn,ha T q (by omega) hn⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
