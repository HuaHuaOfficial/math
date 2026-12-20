import ReciprocalSums.DescentCohomology.CTDock
import ReciprocalSums.Descent.FreyCurves.Route

/-!
# Single choice of auxiliary quadratic field for the arithmetic and analytic rows

The order of choices is D, level, chart, q, p, height, split primes.
A separate existential result on disk nonvanishing is NOT used to
select the imaginary quadratic field. The only added premise in the
last theorem concerns a map on the actual semistable companion.
-/
set_option autoImplicit false
set_option maxHeartbeats 2450000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic
open CM CM.Velu CM.Return.Landing CM.QSeries CM.QSeries.Quay
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {k N p q T : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

theorem same_tame (s : Sample k ε m) (hN:1<N) (hs:supports m N) :
    (tame N ∪ divisors (ReciprocalSums.DescentCohomology.Geometry.bad m)) ∪ divisors (m.den*m.num.natAbs)=tame N := by
  have hm := (ReciprocalSums.DescentCohomology.Geometry.numerator s).2.1
  have hp := Rat.num_pos.mpr s.gates.1
  have he : (m.num-m.den).natAbs=m.den-m.num.natAbs := by omega
  have hd : QSeries.bad m=2*ReciprocalSums.DescentCohomology.Geometry.bad m := by
    rw [QSeries.bad,ReciprocalSums.DescentCohomology.Geometry.bad,he]
    ring
  have hh (n:ℕ) (hn:n ∣ ReciprocalSums.DescentCohomology.Geometry.bad m) : divisors n ⊆ tame N := by
    intro p h
    obtain ⟨ho,hp'⟩ := Finset.mem_erase.mp h
    obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp'
    have hd' : p∣QSeries.bad m := by rw [hd]; exact dvd_mul_of_dvd_right (hpd.trans hn) 2
    exact Finset.mem_erase.mpr ⟨ho,Nat.mem_primeFactors.mpr
      ⟨hpr,hs p hpr hd',by omega⟩⟩
  rw [Finset.union_eq_left.mpr (hh _ (dvd_refl _)),
    Finset.union_eq_left.mpr (hh _ (dvd_mul_right _ _))]

def Joined (s:Sample k ε m) (N:ℕ) [NeZero N] (δ:ℚ) (M:Model)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ ιc:AA→+*ℂ, ∀ (T q:ℕ) [Fact q.Prime],q≠2 → q.Coprime N →
  ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (_:CompanionData (T+q+4*N) m p χ)
    (hχ:Cuts (-(p:ℚ)) χ),
    letI := cut_number_field hχ
    letI := quadratic_order (cut_degree hχ)
    7<p ∧ (∀ r∈tame N,r<p ∧ r∣p+1) ∧ CutMatrix s hχ (tame N) ∧
    StrictFamily m hχ (tame N) ∧ ReciprocalSums.DescentCohomology.Stage.Prism s hχ (tame N) ∧
    ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ AxisPair.Ray.Realized χ m M X ιc ∧
      ∀ (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (l:ℕ→ℕ) (v:ℕ→cutGroup χ),
        AxisPair.Ray.Gauged χ m p ψ l v → AxisPair.Ray.Moored χ m δ ψ l v X M ιc V c

theorem joined [NeZero N] (s:Sample k ε m) (D:Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (hN:1<N) (hs:supports m N)
    (hc:(tame N).toList.prod^2 ∣ N)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) {M:Model} (h:Match D M m δ N)
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} (hM:Param M m hN 0 V c) :
    Joined s N δ M V c := by
  obtain ⟨τ,ht⟩ := real_exists
  obtain ⟨ιc,hιc⟩ := ht
  refine ⟨ιc.toRingHom,?_⟩
  intro T q hq hq' hn
  have hz := ReciprocalSums.DescentCohomology.Stage.prism (S:=tame N) s (T+q+4*N) (divisors_spec (n:=N))
  dsimp only at hz
  rw [same_tame s hN hs] at hz
  obtain ⟨p,hp,χ,hP,hχ,h7,hb,hC,hF,hR⟩ := hz
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  have hN₀ : 0<N := by omega
  have h2 := hs 2 Nat.prime_two (bad_even m)
  obtain ⟨Y⟩ := companion_trace hP hN₀ (fun _ _ hu =>
    (Nat.le_of_dvd (by positivity) hu).trans (Nat.le_add_left _ _)) hq' (by omega) hn
  obtain ⟨X,_⟩ := augment hP h7 h2 Y
  have ho : p%8=7 := by have := hP.2.1; omega
  have hu := (cut_arithmetic hp.out ho hχ).2
  have ha := true_orbit D X ho hu hN hs s he hd hδ h hc
  have hr := AxisPair.Ray.realized X ho hχ hu ha ιc.toRingHom hιc ⟨ιc,hιc⟩
  have hsq : IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))) := by
    rw [map_neg,map_natCast]
    exact hP.2.2.2.1 2 (by omega)
  refine ⟨p,hp,χ,hP,hχ,h7,hb,hC,hF,hR,X,ha,hr,?_⟩
  intro ψ l v hG
  exact AxisPair.Ray.moored D s ho hχ hsq hu hN hs he hd hδ h hc hM hr hG

def Family (s:Sample k ε m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) : Prop :=
  ∃ d:ℕ, 0<d ∧ 2∣d ∧ supports m d ∧ ∀ r:ℕ, 0<r → d∣r →
    ∃ (hN:1<r^2) (δ:ℚ) (M:Model),
      letI : NeZero (r^2) := ⟨(lt_trans Nat.zero_lt_one hN).ne'⟩
      δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match D M m δ (r^2) ∧
        Param M m hN 0 (periodMap D he) ((δ:ℂ)/D.r) ∧
          Joined s (r^2) δ M (periodMap D he) ((δ:ℂ)/D.r)

theorem same_family (s:Sample k ε m) (D:Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (h:High m D he) : Family s D he := by
  obtain ⟨d,hd,h2,hs,hM⟩ := h
  refine ⟨d,hd,h2,hs,?_⟩
  intro r hr hn
  obtain ⟨hN,δ,M,hδ,hb,hc,hp,-⟩ := hM r hr hn
  letI : NeZero (r^2) := ⟨by positivity⟩
  have hs' : supports m (r^2) := by
    intro p hP h
    exact ((hs p hP h).trans hn).trans (dvd_pow_self r (by decide : 2≠0))
  exact ⟨hN,δ,M,hδ,hb,hc,hp,joined s D he hN hs' (wide r) hδ hb hc hp⟩

theorem same_route (s:Sample k ε m) :
    ∃ d X Y T U V:ℕ, ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (P:PeriodPair) (a b:ℂ) (D:Mark P a b) (he:WP.lam P a b=(m:ℂ)),
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧
        ((HasMap (curve d X Y U V) ∨ Weak (curve d X Y U V)) → Family s D he) := by
  obtain ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,h⟩ := either_route s
  exact ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,fun H=>same_family s D he (h H)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
