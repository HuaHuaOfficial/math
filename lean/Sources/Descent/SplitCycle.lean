import ReceiverSplitHilbert
import ReceiverSplitShape

/-! For the original conductor 1 and in every deeper dyadic lattice the
vertical terms are actual algebraic CM points indexed by the nonzero slopes.
No separate Galois action, pairing, or trace non-vanishing is assumed here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
open Tate Velu UpperHalfPlane Filter Return Return.Landing QSeries
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage AstraQuadraticOrder DotsCurve.Derivative
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {R:Reps A N q} {m:ℚ} {M:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {D:Fibre S.e o n} {H:AddSubgroup A} {hN:1<N} {χ:Quad ℚ}

theorem read_shape (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) {z:ℍ} (hw:Wide H)
    (hz:Shape o H z ∧ dualJ (point π o H)=bothJ hN z) :
    plain ιc m (read ιc M m (point π o H))=V (c*eichler m N b z) := by
  obtain ⟨k,hk,h⟩ := hw
  exact (read_at hm hl hp (algebraic o S ho hχ ιc hk h) hz.2
    (hs ⟨k,hk,h⟩ hz.1)).2

variable [Fact r.Prime] {P:Split A r}

theorem all_slice (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N)
    (hw:Wide H) (hcover:covered π H) (hx:Supplies P H) :
    (∑d,read ιc M m (point π o (slice P H d))) =
      pointTrace m r • read ιc M m (point π o H) := by
  obtain ⟨y,w,z,hy,hwπ,h,hwo,hz⟩ := hw.basis o hN hcover
  obtain ⟨E,hE⟩ := arrange P hx h
  have he (d:Option (ZMod r)) :=
    read_shape S ho hχ hm hl hp hs ιc (hw.slice P d)
      (shaped_part hN hc hy hwπ hwo hz (E d) (hE d))
  have h₀ := read_shape S ho hχ hm hl hp hs ιc hw (shaped_pair hN h hy hwπ hwo hz)
  have hi : Function.Injective (plain ιc m) :=
    onPoints_injective ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
  have hn : ¬r∣N := (Nat.Prime.coprime_iff_not_dvd (Fact.out:r.Prime)).mp hc
  apply hi
  rw [map_zsmul,h₀,map_sum]
  refine (Finset.sum_congr rfl (fun d _=>he d)).trans ?_
  exact (Equiv.sum_comp E (fun i=>V (c*eichler m N b (newZ r z i)))).trans
    (hecke_image V c m hb hn z)

theorem old_eigen (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) :
    newTrace π o R P (read ιc M m)=(pointTrace m r - 2) • oldTrace π o R (read ιc M m) := by
  apply eigen_formula π o R P _ hc
  intro i
  rw [hecke_sum]
  have hw : Wide (R.rep i).val.toAddSubgroup := by
    refine ⟨Ideal.absNorm (R.rep i).val,Ideal.absNorm_pos_of_nonZeroDivisors _,fun x=>?_⟩
    exact (R.rep i).val.mul_mem_right x (Ideal.absNorm_mem _)
  have hh := all_slice o S ho hχ hm hl hp hs ιc hb hc hw
    (cover_old π (R.hN i)) (Supplies.ideal P (R.hq i))
  simp_rw [slice_ideal] at hh
  exact hh

theorem rational_pair {K:ℕ} {ε:ℚ} (s:Sample K ε m)
    (hcomp:AstraTwisted.Companion (1-m) m p)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N)
    (R:Reps A N r) (P:Split A r) :
    ∃Q:Points m,AstraSelmer.base m Q=oldTrace π o R (read ιc M m) ∧
      AstraSelmer.base m ((pointTrace m r - 2) • Q)=newTrace π o R P (read ιc M m) := by
  obtain ⟨Q,hQ⟩ := rational s hcomp o S ho hχ ιc R M
  refine ⟨Q,hQ,?_⟩
  change AstraSelmer.pointHom (m:=m) (ι ℚ) rfl Q = _ at hQ
  change AstraSelmer.pointHom (m:=m) (ι ℚ) rfl ((pointTrace m r - 2) • Q) = _
  rw [map_zsmul,hQ,old_eigen o S ho hχ hm hl hp hs ιc hb hc]

def descending (o:Oriented A f) (π:A→+*ZMod N) (P:Split A r)
    (ιc:AA→+*ℂ) (M:Model) (m:ℚ) (H:AddSubgroup A) : Geom m :=
  ∑ t:{x:ZMod r // x≠0}, read ιc M m (point π o (slice P H (some t.val)))

theorem disk_eigen (ho:p%8=7) (hd:2∣N) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (hc:r.Coprime N) (h₂:2<r)
    {a:ClassGroup A→ℤ_[2]} {t:ℤ_[2]} (T:Ray.Siblings D R a P t) (i:Disk A n)
    (hi:Clean (R.rep i.1).val r) :
    descending o π P ιc M m (D.orbit (R.rep i.1).val i.2) =
      T.trace (read ιc M m ∘ D.genuine π R) i := by
  have ht := all_slice o S ho hχ hm hl hp hs ιc hb hc (Wide.orbit (R.rep i.1) D i.2)
    (D.cover π hd (R.hN _) _) (Supplies.orbit P hi h₂)
  have hL := point_child T.left hd hc i
  have hR := point_child T.right hd hc i
  rw [D.clean_eq π ((prime_clean P.l hc).mul_left (R.hN _))] at hL
  rw [D.clean_eq π ((prime_clean P.r hc).mul_left (R.hN _))] at hR
  obtain ⟨h₁,h₂'⟩ := orbit_axes P hi D i.2
  rw [Fintype.sum_option,Fintype.sum_eq_add_sum_subtype_ne _ (0:ZMod r),
     h₁,h₂',←hL,←hR] at ht
  change _ = pointTrace m r • read ιc M m (point π o (D.orbit (R.rep i.1).val i.2)) -
    read ιc M m (D.genuine π R (T.plus i)) - read ιc M m (D.genuine π R (T.minus i))
  rw [←ht]
  unfold descending
  abel

#print axioms all_slice
#print axioms old_eigen
#print axioms rational_pair
#print axioms disk_eigen
end DotsCurve.Center.Receiver.CM.AxisPair.Hilbert
