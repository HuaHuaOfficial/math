import ReciprocalSums.LocalRamification.RamGauss
import ReciprocalSums.Descent.Norms.Exceptional
import ReciprocalSums.Descent.Norms.Branch

/-! A primitive denominator is a true unit at all sufficiently high
dyadic CM records, for every embedding once p exceeds a fixed threshold.
This is exact modulo the maximal ideal, not a lower bound approaching one. -/
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

variable {N : ℕ} [NeZero N]
theorem light_unit (hd:2∣N) {b:room N} (hb:light N b≠0) :
    ∃ B:ℕ, ∀ {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
        {p:ℕ} {f:Form p N} (o:Oriented A f) {π : A→+*ZMod N}
        (S:DyadicAt p π) [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
        [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] {σ:ℂ→+*K₂},
        (∀ x, σ (o.i x)=incl (S.e x)) → B<p → p%8=7 → Fans π →
        ∀ᶠ z in levels o S, regular N z ∧ ‖place σ N z b‖=1 := by
  obtain ⟨e,d,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hN : N=d*2^e := he.trans (mul_comm _ _)
  have hd' : d∣N := ⟨_,hN⟩
  obtain ⟨P,hP,h⟩ := exceptional hN ho hb
  obtain ⟨B,hB⟩ := Tate.DyadicMarker.vertical_uniform hP
  refine ⟨B,?_⟩
  intro A _ _ _ p f o π S _ _ _ _ _ σ hσ hp hm hfans
  have heval : ∀ᶠ z in levels o S,
      ‖P.eval₂ (Int.castRingHom K₂) (σ (chartFn (multiple z d ho)))‖=1 := by
    apply (overs o S _).mpr
    refine ⟨0,?_⟩
    intro n hn D I u y v z hi hf hz
    obtain ⟨J,hJ,hj⟩ := hf.down hi hd hfans hz ho (dvd_trans hd' (dvd_mul_left _ _))
    have h₀ : multiple z d ho = stretch z 0 d ho := by
      apply UpperHalfPlane.ext
      change (d:ℂ)*z=(2:ℂ)^0*d*z
      rw [pow_zero,one_mul]
    have hi' : chartFn (stretch z 0 d ho)=cusp (Tate.Lat o S.e J (Tate.lift u) (n+3-0)) := by
      have h' := hj 0 (by simp) (by omega)
      change chartFn _ = cusp ((descendant o S.e J u (n+3-0)).map o.i.toAddMonoidHom)
      rw [←inv_inv (Return.cusp _),h'.j]
      unfold chartFn Landing.jj
      rw [inv_div]
    rw [h₀,hi',Nat.sub_zero]
    exact hB S o hσ hp hd hm J hJ (Tate.lift u) (n+1)
  filter_upwards [exists_site o S hσ hm hd hfans, heval] with z hz hez
  refine ⟨all_regular hz,le_antisymm (small hz b) (le_of_not_gt ?_)⟩
  intro hbad
  have hx := h _ (small hz) (rise hz) hbad
  rw [place_live (all_regular hz) σ hd'] at hx
  exact hez.not_lt hx

theorem ordinary_ratio {M:Model} {m δ:ℚ} {L:PeriodPair} {α β:ℂ}
    (E:ReciprocalSums.ComplexMultiplication.Analytic.Mark L α β)
    (hN:1<N) (support:supports m N) (hm:‖1-(m:ℚ_[2])‖<1)
    (he:WP.lam L α β=(m:ℂ)) (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1)
    (h:Match E M m δ N) :
    ∃ (a b:room N) (B:ℕ), light N b≠0 ∧ light N a=light N b*deprived N ∧
      ∀ {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
        {p:ℕ} {f:Form p N} (o:Oriented A f) {π : A→+*ZMod N}
        (S:DyadicAt p π) [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
        [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] {σ:ℂ→+*K₂},
        (∀ x, σ (o.i x)=incl (S.e x)) → B<p → p%8=7 → Fans π →
        ∀ᶠ z in levels o S, regular N z ∧ ‖place σ N z b‖=1 ∧
          place σ N z a=place σ N z b * σ (scalar M N δ z) := by
  have h2 := support 2 Nat.prime_two (bad_even m)
  obtain ⟨x,y,W,hy,hxy,hw,hn,ht⟩ := start E hN support hm he hd hδ h
  obtain ⟨e,r,hr,he'⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  obtain ⟨a,b,hb,ha,hh⟩ := remove (he'.trans (mul_comm _ _)) hr x y hy hxy
  obtain ⟨B,hB⟩ := light_unit h2 hb
  refine ⟨a,b,B,hb,by rw [ha,hw],?_⟩
  intro A _ _ _ p f o π S _ _ _ _ _ σ hσ hp h8 hfans
  filter_upwards [hB o S hσ hp h8 hfans,regular_tail (o:=o) (S:=S) hN h2 hn] with z hv hu
  refine ⟨hv.1,hv.2,hh _ _ ?_⟩
  rw [place,dite_eq_left hv.1,RingHom.comp_apply,RingHom.comp_apply,ht z hv.1 hu,map_mul]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
