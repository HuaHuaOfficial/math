import ReciprocalSums.LevelStructures.CrossKStart
import ReciprocalSums.Descent.Norms.Branch

/-! Transfer of the period germ to the actual moving polynomial at
every sufficiently deep CM fibre, in the unscaled model. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.AxisPair CM.Tate CM.Velu CM.Dyadic CM.Return CM.QSeries CM.QSeries.Jet
open CM.Return.Landing (Model)
open UpperHalfPlane Filter
open ReciprocalSums.Frobenius (AA)
open scoped Classical Topology nonZeroDivisors TensorProduct
local notation "K₂" => ℂ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] {p N q:ℕ} {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} [NeZero N] {S:DyadicAt p π}
    [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {M:Model} {α β δ:ℚ} (F:ComplexFrame α β)
    {σ:ℂ→+*K₂}

theorem settle (hN:1<N) (hα:α≠0) (hβ:β≠0) (hab:α≠β)
    (support:Series.Supports (E α β) N) (hm:Balanced α β)
    (hd:δ≠0) (hδ:‖(δ:ℚ_[2])‖≤1) (h:F.Match M N 0 δ)
    (hσ:∀ x, σ (o.i x)=incl (S.e x)) (hp:p%8=7) (hfans:Fans π)
    (hc:(tame N).toList.prod^2 ∣ N) :
    ∀ᶠ z in Quay.levels o S, Quay.regular N z ∧
      ‖σ (Quay.scalar M N δ z)-Quay.place σ N z (Quay.depleted N)‖ ≤ 2/3 := by
  have h2 := support.1
  obtain ⟨x,y,W,hy,hxy,hw,hn,ht⟩ := F.start hN hα hβ hab support hm hd hδ h
  obtain ⟨e,r,hr,he'⟩ := Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hu : N=r*2^e := he'.trans (mul_comm _ _)
  have hd' : r∣N := ⟨_,hu⟩
  have hs := Quay.sound o S hσ hp h2 hfans hr hd'
  have hreg : ∀ᶠ z in Quay.levels o S, Quay.regular N z :=
    (Quay.exists_site o S hσ hp h2 hfans).mono (fun _ h' => Quay.all_regular h')
  refine hreg.and (hs.transmit hu hr hc hy hxy hw (fun z => σ (Quay.scalar M N δ z)) ?_)
  change ∀ᶠ z in Quay.levels o S, Quay.place σ N z x=Quay.place σ N z y * σ (Quay.scalar M N δ z)
  filter_upwards [hreg,Quay.regular_tail (o:=o) (S:=S) hN h2 hn] with z hz hv
  rw [Quay.place,dite_eq_left hz,RingHom.comp_apply,RingHom.comp_apply,ht z hz hv,map_mul]

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
