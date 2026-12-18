import DotsCrossHRead
import ReceiverSplitRead

/-! Horizontal images and the vertical trace on each actual basis.
The discarded two indices are precisely the old split kernels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace DotsLift.CrossPrime.Triad
open DotsCurve.Center (cutGroup)
open DotsCurve.Center.Receiver
open CM CM.Tate CM.Dyadic
open CM.AxisPair.Ray (Law)
open CM.Return.Landing (Model newZ)
open AstraSelmer (Quad Cuts)
open G5.AstraFrob (AA AbsoluteFrob)
open NumberField
open scoped Classical TensorProduct nonZeroDivisors

open CM.AxisPair CM.Velu UpperHalfPlane
open CM.QSeries (Allow)
namespace ComplexFrame

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {R:Reps A N q} {M:Model} {α β:ℚ} (F:ComplexFrame α β) {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {D:Fibre S.e o n} {d:CM.Disk A n}
variable (G:OldBasis D R d) {hN:1<N}

theorem axes_old (hα:α≠0) (hβ:β≠0) (hab:α≠β) (ho:p%8=7) (hd:2∣N)
    (hp:F.Param M hN b c) (hs:Safe D N M) (ιc:AA→+*ℂ) :
    Triad.plain ιc α β (Triad.read ιc M α β (D.genuine π R d))=F.periodMap (c*Series.eichler (E α β) N b G.z) := by
  obtain ⟨hz,hj⟩ := G.H.marked_axes hN (R.hN _) G.unit G.ker G.nz G.link
  rw [D.clean_eq π (R.hN _)] at hj
  exact (F.read_at hα hβ hab hp (all_genuine S ho hd D R ιc d) hj
    (hs ((R.hN _).smaller hd) hz)).2

variable [Fact r.Prime] {φ:A→+*ZMod r} {t:ℤ_[2]} {σ:Equiv.Perm (CM.Disk A n)}

theorem axes_horizontal (hα:α≠0) (hβ:β≠0) (hab:α≠β) (ho:p%8=7) (hd:2∣N)
    (hp:F.Param M hN b c) (hs:Safe D N M) (ιc:AA→+*ℂ)
    (hc:r.Coprime N) (hφ:φ G.w≠0) (hσ:D.Translates π R (RingHom.ker φ) t σ) :
    Triad.plain ιc α β (Triad.read ιc M α β (D.genuine π R (σ d))) =
      F.periodMap (c*Series.eichler (E α β) N b (newZ r G.z (G.idx φ))) := by
  obtain ⟨hz,hj⟩ := G.H.at_child hN (R.hN _) G.unit G.ker G.nz G.link φ hφ hc
  rw [←point_child hσ hd hc] at hj
  exact (F.read_at hα hβ hab hp (all_genuine S ho hd D R ιc (σ d)) hj
    (hs (Clean.smaller ((prime_clean φ hc).mul_left (R.hN d.1)) hd) hz)).2

theorem vertical_trace (hα:α≠0) (hβ:β≠0) (hab:α≠β) (ho:p%8=7) (hd:2∣N)
    (hp:F.Param M hN b c) (hs:Safe D N M) (ιc:AA→+*ℂ) (hb:Allow N b)
    (P:Split A r) (hc:r.Coprime N) (h₂:2<r) (hL:P.l G.w≠0) (hR:P.r G.w≠0)
    {τ:Equiv.Perm (CM.Disk A n)} (hσ:D.Translates π R (RingHom.ker P.l) t σ)
    (hτ:D.Translates π R (RingHom.ker P.r) (-t) τ) :
    let Y := Triad.read ιc M α β ∘ D.genuine π R
    Triad.plain ιc α β (Series.pointTrace (E α β) r • Y d - Y (σ d) - Y (τ d)) =
      ∑ i ∈ G.live P, F.periodMap (c*Series.eichler (E α β) N b (newZ r G.z i)) := by
  have hne : G.idx P.r ≠ G.idx P.l := fun h => G.H.two_axes P hL hR h₂ (Option.some.inj h.symm)
  have hn : ¬r∣N := (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc
  let img := fun i:Option (Fin r)=>F.periodMap (c*Series.eichler (E α β) N b (newZ r G.z i))
  have hsum : ∑ i, img i=Series.pointTrace (E α β) r • F.periodMap (c*Series.eichler (E α β) N b G.z) :=
    Series.hecke_image F.periodMap c (E α β) hb hn G.z
  dsimp only [Function.comp_apply]
  rw [map_sub,map_sub,map_zsmul,F.axes_old G hα hβ hab ho hd hp hs ιc,
    F.axes_horizontal G hα hβ hab ho hd hp hs ιc hc hL hσ,F.axes_horizontal G hα hβ hab ho hd hp hs ιc hc hR hτ]
  change Series.pointTrace (E α β) r • F.periodMap (c*Series.eichler (E α β) N b G.z)- img (G.idx P.l) - img (G.idx P.r)
    = ∑ i ∈ G.live P, img i
  rw [←hsum,←Finset.sum_erase_add _ img (Finset.mem_univ (G.idx P.l)),add_sub_cancel_right,
    ←Finset.sum_erase_add _ img (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩),add_sub_cancel_right]
  rfl

end ComplexFrame
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.axes_old
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.axes_horizontal
#print axioms DotsLift.CrossPrime.Triad.ComplexFrame.vertical_trace
