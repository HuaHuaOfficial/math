import ReciprocalSums.DescentCohomology.CTPier
import ReciprocalSums.ComplexMultiplication.CMOrder

/-!
# Matching the honest old-prime exponents on the same companion

The low two digits suffice because the original companion selection
places *every* old Frobenius in one of the nonzero classes mod 4.
This does not claim full Artin reciprocity, nor vary the quadratic field
between the arithmetic presentation and the analytic CM reading.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
open scoped Classical
namespace ReciprocalSums.DescentCohomology.Stage
open ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves NumberField ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.DescentCohomology.Geometry ReciprocalSums.DescentCohomology.Decomposition

variable {k d N q : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem prism_selected (s : Sample k ε m) (T : ℕ)
    (hS : ∀ p∈S, p.Prime ∧ ¬p∣2)
    (hBad : divisors (bad m) ⊆ S)
    (hden : divisors (m.den*m.num.natAbs) ⊆ S) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ ReciprocalSums.CMCharacters.Selected d S ∧
      (∀ q ∈ S, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ S ∧ StrictFamily m hχ S ∧ Prism s hχ S := by
  obtain ⟨p,hp,χ,hP,hχ,h7,hsel,hM,_,hv⟩ := ReciprocalSums.CMCharacters.sample_selected s T hS
  have hm := hP.2.1
  have hs := saturated_of_visible hχ hp.out hm h7 hS hv
  have hdet := detection_family s.gates.1 s.gates.2.1 hden hs
  have ht := strict_family s.gates.1 s.gates.2.1 hden hdet
  have hb : ∀ r∈S, r<p ∧ r∣p+1 := by
    obtain ⟨a,b,_,_,_,_,h⟩ := hsel
    exact fun r hr => ⟨(h r hr).2.2.1,(h r hr).2.2.2.1⟩
  have hcouple := couple s hp.out hm h7 hχ hS hBad (fun r hr => (hb r hr).1) hM hv ht
  exact ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hM,ht,
    lens s (by omega) hχ (signal s hp.out hm hχ hS hcouple)⟩

open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame WithEis)

variable {W : Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    [Fact d.Prime] [Fact q.Prime] {X : WithEis W d N q} {b : ℕ → ℤ_[2]}

theorem marked_tally (hχ : Cuts (-(d:ℚ)) χ) (hm : d%16=7)
    (hsel : ReciprocalSums.CMCharacters.Selected d (tame N))
    (hu : ∀ y : 𝓞 W, IsUnit y → y=1 ∨ y= -1) (hb : X.Marked b)
    {θ : (cutField χ).fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {ψ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} (hv : Visible (cutGroup χ) (tame N) ψ)
    (hh : ∀ (t : (cutField χ).fixingSubgroup) (t' : cutGroup χ), t.val=t'.val → θ t=ψ t')
    (x : Old (product (tame N)) → (cutField χ).fixingSubgroup)
    (hf : ∀ r, AbsoluteFrob r.val (x r).val) :
    2 * ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.charge (fun r => -b r) (tame N).toList =
      4 * ∑ r, 2^(θ (x r)).toAdd.valuation := by
  have hset : divisors (product (tame N))=tame N := by
    change divisors (product (divisors N))=divisors N
    rw [divisors,product,Nat.primeFactors_prod (fun r hr => (divisors_spec (n:=N) r hr).1)]
    exact Finset.erase_eq_of_notMem (Finset.notMem_erase _ _)
  have he (r : Old (product (tame N))) :
      (-b r.val).valuation=(θ (x r)).toAdd.valuation := by
    let t : cutGroup χ := ⟨(x r).val,by
      rw [←ReciprocalSums.EllipticCurves.Center.cut_fixing χ]
      exact (x r).property⟩
    have hr : r.val∈tame N := (prod_good (S:=tame N) (divisors_spec (n:=N))).2 r.property
    have h₀ := (ReciprocalSums.CMCharacters.marked_agrees hχ hm hsel hu hb hv hr (g:=t) (hf r)).2.2.2.1
    have hneg := congrArg (PadicInt.valuation (p:=2)) (neg_sq (b r.val))
    rw [PadicInt.valuation_pow,PadicInt.valuation_pow] at hneg
    rw [hh (x r) t rfl,←h₀]
    omega
  have heq : ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.charge (fun r => -b r) (tame N).toList =
      ∑ r : Old (product (tame N)), 2^((-b r.val).valuation+1) := by
    unfold ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.charge
    rw [Finset.sum_map_toList]
    refine Eq.trans ?_ (Finset.sum_coe_sort (divisors (product (tame N)))
      (fun r => (2:ℕ)^((-b r).valuation+1))).symm
    rw [hset]
  rw [heq,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [he r,pow_succ]
  ring
end ReciprocalSums.DescentCohomology.Stage

namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey
open UpperHalfPlane WeierstrassCurve ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves.Center.Receiver.CM CM.Velu CM.Return.Landing CM.QSeries CM.QSeries.Quay
open ReciprocalSums.ResidualRepresentations ReciprocalSums.Primary ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.TateImage NumberField ReciprocalSums.EllipticCurves.FrobProof.Triples
open scoped Classical

variable {k N p q T : ℕ} {m ε δ : ℚ} {L : PeriodPair} {α β : ℂ}

def Tuned (s:Sample k ε m) (N:ℕ) [NeZero N] (δ:ℚ) (M:Model)
    (V:ℂ→+Points (m:ℂ)) (c:ℂ) : Prop :=
  ∃ ιc:AA→+*ℂ, ∀ (T q:ℕ) [Fact q.Prime],q≠2 → q.Coprime N →
  ∃ (p:ℕ) (_:Fact p.Prime) (χ:Quad ℚ) (_:CompanionData (T+q+4*N) m p χ)
    (hχ:Cuts (-(p:ℚ)) χ),
    letI := cut_number_field hχ
    letI := quadratic_order (cut_degree hχ)
    7<p ∧ ReciprocalSums.CMCharacters.Selected p (tame N) ∧ (∀ r∈tame N,r<p ∧ r∣p+1) ∧ CutMatrix s hχ (tame N) ∧
    StrictFamily m hχ (tame N) ∧ ReciprocalSums.DescentCohomology.Stage.Prism s hχ (tame N) ∧
    ∃ X:WithEis (cutField χ) p N q, Survives m M X ∧ AxisPair.Ray.Realized χ m M X ιc ∧
      ∀ (ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic) (l:ℕ→ℕ) (v:ℕ→cutGroup χ),
        AxisPair.Ray.Gauged χ m p ψ l v → AxisPair.Ray.Moored χ m δ ψ l v X M ιc V c

theorem tuned [NeZero N] (s:Sample k ε m) (D:Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (hN:1<N) (hs:supports m N)
    (hc:(tame N).toList.prod^2 ∣ N)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) {M:Model} (h:Match D M m δ N)
    {V:ℂ→+Points (m:ℂ)} {c:ℂ} (hM:Param M m hN 0 V c) :
    Tuned s N δ M V c := by
  obtain ⟨τ,ht⟩ := real_exists
  obtain ⟨ιc,hιc⟩ := ht
  refine ⟨ιc.toRingHom,?_⟩
  intro T q hq hq' hn
  have hₛ := same_tame s hN hs
  have h₁ : divisors (m.den*m.num.natAbs) ⊆ tame N := by
    intro r hr
    rw [←hₛ]
    exact Finset.mem_union.mpr (.inr hr)
  have h₂ : divisors (ReciprocalSums.DescentCohomology.Geometry.bad m) ⊆ tame N := by
    intro r hr
    rw [←hₛ]
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hr)))
  obtain ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hC,hF,hR⟩ :=
    ReciprocalSums.DescentCohomology.Stage.prism_selected (S:=tame N) s (T+q+4*N) (divisors_spec (n:=N)) h₂ h₁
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
  refine ⟨p,hp,χ,hP,hχ,h7,hsel,hb,hC,hF,hR,X,ha,hr,?_⟩
  intro ψ l v hG
  exact AxisPair.Ray.moored D s ho hχ hsq hu hN hs he hd hδ h hc hM hr hG

def TunedFamily (s:Sample k ε m) (D:Mark L α β) (he:WP.lam L α β=(m:ℂ)) : Prop :=
  ∃ d:ℕ, 0<d ∧ 2∣d ∧ supports m d ∧ ∀ r:ℕ, 0<r → d∣r →
    ∃ (hN:1<r^2) (δ:ℚ) (M:Model),
      letI : NeZero (r^2) := ⟨(lt_trans Nat.zero_lt_one hN).ne'⟩
      δ≠0 ∧ ‖(δ:ℚ_[2])‖≤1 ∧ Match D M m δ (r^2) ∧
        Param M m hN 0 (periodMap D he) ((δ:ℂ)/D.r) ∧
          Tuned s (r^2) δ M (periodMap D he) ((δ:ℂ)/D.r)

theorem tuned_family (s:Sample k ε m) (D:Mark L α β)
    (he:WP.lam L α β=(m:ℂ)) (h:High m D he) : TunedFamily s D he := by
  obtain ⟨d,hd,h2,hs,hM⟩ := h
  refine ⟨d,hd,h2,hs,?_⟩
  intro r hr hn
  obtain ⟨hN,δ,M,hδ,hb,hc,hp,-⟩ := hM r hr hn
  letI : NeZero (r^2) := ⟨by positivity⟩
  have hs' : supports m (r^2) := by
    intro p hP h
    exact ((hs p hP h).trans hn).trans (dvd_pow_self r (by decide : 2≠0))
  exact ⟨hN,δ,M,hδ,hb,hc,hp,tuned s D he hN hs' (wide r) hδ hb hc hp⟩

theorem tuned_route (s:Sample k ε m) :
    ∃ d X Y T U V:ℕ, ReciprocalSums.Diophantine.Parity.Frame d X Y T U V m ∧
      Stable (curve d X Y U V) ∧
      ∃ (P:PeriodPair) (a b:ℂ) (D:Mark P a b) (he:WP.lam P a b=(m:ℂ)),
        (∃ C:VariableChange ℂ, C • ((curve d X Y U V).map (Int.castRingHom ℂ)) =
          ReciprocalSums.EllipticCurves.E (m:ℂ)) ∧
        ((HasMap (curve d X Y U V) ∨ Weak (curve d X Y U V)) → TunedFamily s D he) := by
  obtain ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,h⟩ := either_route s
  exact ⟨d,X,Y,T,U,V,fr,st,P,a,b,D,he,hw,fun H=>tuned_family s D he (h H)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey
end
