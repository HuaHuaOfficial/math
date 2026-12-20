import ReciprocalSums.LocalEstimates.Disk
import ReciprocalSums.PrimeSelection.CrossPTracks

/-! Odd and dyadic stationarity of full geometric roots, acting on the actual cubic. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Cuts)
open ReciprocalSums.Frobenius (AA AtInertia)
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (Form Oriented DyadicAt Fibre)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing (Model)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour (ladder)
open scoped Classical nonZeroDivisors
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest (Full Hits coordJ std dyadic_all)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] {p N k t ℓ:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J:Ideal A} {H:AddSubgroup A} {ιc:AA→+*ℂ}
   {α β:ℚ} {d:ℤ} {y:A}
variable [IsDedekindDomain A] [CharZero A] [Fact ℓ.Prime]
variable [Ring.HasFiniteQuotients A] [Module.Finite ℤ A] [Module.Free ℤ A]
variable [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Fintype (ClassGroup A)]
theorem full_odd_stationary [NeZero N] (h:Full k I H) (hi:I≠0) (hk:0<k) (hcop:¬ℓ∣k)
    (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val) (M:Model) (α β:ℚ) (d:ℤ) :
    move α β (w^Fintype.card (ClassGroup A)) (readAt M α β d ιc π o H)=readAt M α β d ιc π o H := by
  have hI : I ⊓ RingHom.ker π ≠ 0 := by
    have hN : RingHom.ker π ≠ 0 := by
      intro h₀
      have he : (N:A)∈RingHom.ker π := by rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
      rw [h₀] at he
      exact (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:A)≠0) he
    intro h₀
    exact (mul_ne_zero hi hN) (le_bot_iff.mp (Ideal.mul_le_inf.trans h₀.le))
  unfold readAt
  rw [map_zsmul]
  apply congrArg (fun P:Geom α β=>d • P)
  refine fixed_value M α β ?_
  funext i
  fin_cases i
  · exact h.stationary hi hk hcop o S hm hχ ιc hd hℓ w hg
  exact (h.to_level π).stationary hI hk hcop o S hm hχ ιc hd hℓ w hg

variable {n:ℕ}

theorem stationary_line [NeZero N] (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (D:Fibre S.e o n) (I:(Ideal A)⁰) (u:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U n) (hy:y∈D.orbit I.val u)
    (hk:0<k) (hcop:¬ℓ∣k) (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val)
    (M:Model) (α β:ℚ) (d:ℤ) :
    let V := readAt M α β d ιc π o (ladder (D.orbit I.val u) y k)
    move α β (w^Fintype.card (ClassGroup A)) V=V := by
  have hF : Full (2^(n+2)) I.val (D.orbit I.val u) :=
    ⟨fun x hx=>((D.mem_left _ _).mp hx).1,fun _ hx=>D.conductor_mem hx u⟩
  have ht : ¬ℓ∣2^(n+2) := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hℓ)
      ((show ℓ.Prime from Fact.out).dvd_of_dvd_pow he)
  exact full_odd_stationary (hF.extend_line hy k) (nonZeroDivisors.ne_zero I.property)
    (Nat.mul_pos hk (by positivity)) (fun h=>((show ℓ.Prime from Fact.out).dvd_mul.mp h).elim hcop ht)
    o S hm hχ ιc hd hℓ w hg M α β d


section
variable {w:cutGroup χ}
theorem fixed_geometric [NeZero N] (hh:Hits ιc o k w 1) (h:Full k I H) (hi:I≠0)
    (π:A→+*ZMod N) (M:Model) (α β:ℚ) (d:ℤ) :
    move α β w (readAt M α β d ιc π o H)=readAt M α β d ιc π o H := by
  have hI : I ⊓ RingHom.ker π ≠ 0 := by
    have hN : RingHom.ker π ≠ 0 := by
      intro h₀
      have he : (N:A)∈RingHom.ker π := by rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self]
      rw [h₀] at he
      exact (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:A)≠0) he
    intro h₀
    exact (mul_ne_zero hi hN) (le_bot_iff.mp (Ideal.mul_le_inf.trans h₀.le))
  unfold readAt
  rw [map_zsmul]
  apply congrArg (fun P:Geom α β=>d • P)
  refine fixed_value M α β ?_
  funext i
  fin_cases i
  · exact hh.fix_one hi h
  exact hh.fix_one hI (h.to_level π)

theorem dyadic_line [NeZero N] (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (D:Fibre S.e o n) (I:(Ideal A)⁰) (u:ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate.U n) (hy:y∈D.orbit I.val u)
    (hk:Odd k) (w:cutGroup χ) (hg:AtInertia 2 w.val)
    (hj:w.val (coordJ ιc o (std (2^(n+2)) A))=coordJ ιc o (std (2^(n+2)) A))
    (M:Model) (α β:ℚ) (d:ℤ) :
    let V := readAt M α β d ιc π o (ladder (D.orbit I.val u) y k)
    move α β w V=V := by
  have hF : Full (2^(n+2)) I.val (D.orbit I.val u) :=
    ⟨fun x hx=>((D.mem_left _ _).mp hx).1,fun _ hx=>D.conductor_mem hx u⟩
  exact fixed_geometric (dyadic_all o S hm hχ ιc hd hu hk w hg hj) (hF.extend_line hy k)
    (nonZeroDivisors.ne_zero I.property) π M α β d


end

end ReciprocalSums.CrossPrime.Triad
end
