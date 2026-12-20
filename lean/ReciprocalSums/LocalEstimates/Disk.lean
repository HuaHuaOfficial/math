import ReciprocalSums.LocalEstimates.Unit

/-! The dyadic stationary test is independent of the odd conductor,
the set of auxiliary primes, the ideal class and its representatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Return.Landing.Detour Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t ℓ:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J:Ideal A} {H:AddSubgroup A} {ιc:AA→+*ℂ}
   {m:ℚ} {d:ℤ} {y:A}


open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable [IsDedekindDomain A] [CharZero A] [Fact p.Prime]
  [Ring.HasFiniteQuotients A] [Module.Finite ℤ A]
  [Algebra.IsQuadraticExtension ℤ A] [Fintype (ClassGroup A)]
  {n:ℕ} {w:cutGroup χ}

theorem Hits.geometric [NeZero N] (hh:Hits ιc o k w 1) (h:Full k I H) (hi:I≠0)
    (π:A→+*ZMod N) (M:Model) (m:ℚ) (d:ℤ) :
    move m w (readAt M m d ιc π o H)=readAt M m d ιc π o H := by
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
  apply congrArg (fun P:Geom m=>d • P)
  refine fixed_value M m ?_
  funext i
  fin_cases i
  · exact hh.fix_one hi h
  exact hh.fix_one hI (h.to_level π)

theorem dyadic_all (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (hk:Odd k)
    (w:cutGroup χ) (hg:AtInertia 2 w.val)
    (hj:w.val (coordJ ιc o (std (2^n) A))=coordJ ιc o (std (2^n) A)) :
    Hits ιc o (k*2^n) w 1 := by
  obtain ⟨L,a,b,h,⟨B⟩⟩:=principal_frame o S hm ιc
  have h₁:w.val (coordJ ιc o (std k A))=coordJ ιc o (std k A) :=
    unramified_j o S hm hχ ιc hd w hg hk (fun x=>(std_full k A).2 x Submodule.mem_top)
  have hc:k.Coprime (2^n):=(Nat.coprime_two_right.mpr hk).pow_right n
  exact joint_fix h B (Nat.odd_iff.mpr (by omega)) hχ hu (by obtain ⟨a,ha⟩:=hk;omega)
    (by positivity) hc h₁ hj

theorem dyadic_line [NeZero N] (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (D:Fibre S.e o n) (I:(Ideal A)⁰) (u:Tate.U n) (hy:y∈D.orbit I.val u)
    (hk:Odd k) (w:cutGroup χ) (hg:AtInertia 2 w.val)
    (hj:w.val (coordJ ιc o (std (2^(n+2)) A))=coordJ ιc o (std (2^(n+2)) A))
    (M:Model) (m:ℚ) (d:ℤ) :
    let V := readAt M m d ιc π o (ladder (D.orbit I.val u) y k)
    move m w V=V := by
  have hF : Full (2^(n+2)) I.val (D.orbit I.val u) :=
    ⟨fun x hx=>((D.mem_left _ _).mp hx).1,fun _ hx=>D.conductor_mem hx u⟩
  exact (dyadic_all o S hm hχ ιc hd hu hk w hg hj).geometric (hF.extend_line hy k)
    (nonZeroDivisors.ne_zero I.property) π M m d

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
