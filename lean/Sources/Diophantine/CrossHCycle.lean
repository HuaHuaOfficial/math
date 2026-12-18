import DotsCrossPHecke
import DotsCrossMTable
import DotsCrossHDrop
import DotsCrossPShift

/-! Actual old and new geometric sums, with no rationality assumption
on the old orbit and with its cut-field invariance kept explicitly. -/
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

open CM.AxisPair (point_child Shape dualJ)
open CM.Return.Landing (bothJ)
open CM.AxisPair.Hilbert (ClearAt Wide algebraic Supplies arrange slice
  shaped_part shaped_pair slice_ideal orbit_axes orbit)
open CM.QSeries (Allow)
open UpperHalfPlane
namespace Hilbert
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {R:Reps A N q} {α β:ℚ} {M:Model} {D₀:ComplexFrame α β} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {D:Fibre S.e o n} {H:AddSubgroup A} {hN:1<N} {χ:Quad ℚ}

theorem read_shape (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param M hN b c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) {z:ℍ} (hw:Wide H)
    (hz:Shape o H z ∧ dualJ (point π o H)=bothJ hN z) :
    Triad.plain ιc α β (Triad.read ιc M α β (point π o H))=D₀.periodMap (c*Series.eichler (E α β) N b z) := by
  obtain ⟨k,hk,h⟩ := hw
  exact (D₀.read_at hα hβ hab hp (algebraic o S ho hχ ιc hk h) hz.2
    (hs ⟨k,hk,h⟩ hz.1)).2

variable [Fact r.Prime] {P:Split A r}

theorem all_slice (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param M hN b c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N)
    (hw:Wide H) (hcover:covered π H) (hx:Supplies P H) :
    (∑d,Triad.read ιc M α β (point π o (slice P H d))) =
      Series.pointTrace (E α β) r • Triad.read ιc M α β (point π o H) := by
  obtain ⟨y,w,z,hy,hwπ,h,hwo,hz⟩ := hw.basis o hN hcover
  obtain ⟨σ,hE⟩ := arrange P hx h
  have he (d:Option (ZMod r)) :=
    read_shape S ho hχ hα hβ hab hp hs ιc (hw.slice P d)
      (shaped_part hN hc hy hwπ hwo hz (σ d) (hE d))
  have h₀ := read_shape S ho hχ hα hβ hab hp hs ιc hw (shaped_pair hN h hy hwπ hwo hz)
  have hi : Function.Injective (Triad.plain ιc α β) :=
    Triad.plain_injective ιc α β
  have hn : ¬r∣N := (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc
  apply hi
  rw [map_zsmul,h₀,map_sum]
  refine (Finset.sum_congr rfl (fun d _=>he d)).trans ?_
  exact (Equiv.sum_comp σ (fun i=>D₀.periodMap (c*Series.eichler (E α β) N b (newZ r z i)))).trans
    (Series.hecke_image D₀.periodMap c (E α β) hb hn z)

theorem old_eigen (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param M hN b c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) :
    newTrace π o R P (Triad.read ιc M α β)=(Series.pointTrace (E α β) r - 2) • oldTrace π o R (Triad.read ιc M α β) := by
  apply eigen_formula π o R P _ hc
  intro i
  rw [hecke_sum]
  have hw : Wide (R.rep i).val.toAddSubgroup := by
    refine ⟨Ideal.absNorm (R.rep i).val,Ideal.absNorm_pos_of_nonZeroDivisors _,fun x=>?_⟩
    exact (R.rep i).val.mul_mem_right x (Ideal.absNorm_mem _)
  have hh := all_slice o S ho hχ hα hβ hab hp hs ιc hb hc hw
    (cover_old π (R.hN i)) (Supplies.ideal P (R.hq i))
  simp_rw [slice_ideal] at hh
  exact hh

theorem disk_eigen (ho:p%8=7) (hd:2∣N) (hχ:Cuts (-(p:ℚ)) χ)
    (hα:α≠0) (hβ:β≠0) (hab:α≠β) (hp:D₀.Param M hN b c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N) (h₂:2<r)
    {a:ClassGroup A→ℤ_[2]} {t:ℤ_[2]} (T:CM.AxisPair.Ray.Siblings D R a P t) (i:CM.Disk A n)
    (hi:Clean (R.rep i.1).val r) :
    descending o π P ιc M α β (D.orbit (R.rep i.1).val i.2) =
      Triad.Ray.trace T (Triad.read ιc M α β ∘ D.genuine π R) i := by
  have ht := all_slice o S ho hχ hα hβ hab hp hs ιc hb hc (Wide.orbit (R.rep i.1) D i.2)
    (D.cover π hd (R.hN _) _) (Supplies.orbit P hi h₂)
  have hL := point_child T.left hd hc i
  have hR := point_child T.right hd hc i
  rw [D.clean_eq π ((prime_clean P.l hc).mul_left (R.hN _))] at hL
  rw [D.clean_eq π ((prime_clean P.r hc).mul_left (R.hN _))] at hR
  obtain ⟨h₁,h₂'⟩ := orbit_axes P hi D i.2
  rw [Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne _ (0:ZMod r),
     h₁,h₂',←hL,←hR] at ht
  change _ = Series.pointTrace (E α β) r • Triad.read ιc M α β (point π o (D.orbit (R.rep i.1).val i.2)) -
    Triad.read ιc M α β (D.genuine π R (T.plus i)) - Triad.read ιc M α β (D.genuine π R (T.minus i))
  rw [←ht]
  unfold descending
  abel

theorem fixed (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Reps A N q) (M:Model) (α β:ℚ) :
    ∀ g:cutGroup χ, (diagram α β).ρ g.val (oldTrace π o P (Triad.read ιc M α β)) =
      oldTrace π o P (Triad.read ιc M α β) := by
  intro g
  obtain ⟨j,hj⟩ := orbit o S ho hχ ιc P g
  unfold oldTrace
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _=>move_value M α β (hj i))).trans
    (Equiv.sum_comp (Equiv.mulLeft j) (fun i=>Triad.read ιc M α β (CM.base π o P i)))

end Hilbert
end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.Hilbert.read_shape
#print axioms DotsLift.CrossPrime.Triad.Hilbert.all_slice
#print axioms DotsLift.CrossPrime.Triad.Hilbert.old_eigen
#print axioms DotsLift.CrossPrime.Triad.Hilbert.disk_eigen
#print axioms DotsLift.CrossPrime.Triad.Hilbert.fixed
