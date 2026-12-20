import ReciprocalSums.CMForms.CMQuiet
import ReciprocalSums.CMForms.CMActualCube

/-! Off every auxiliary conductor, inertia on the genuine CM lattice pair
has odd exponent.  Removing the ideal representative by a homothety
prevents the spurious exclusion of the old primes dividing N or Norm(I). -/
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

theorem Full.to_level (h:Full k I H) (π:A→+*ZMod N) :
    Full k (I ⊓ RingHom.ker π) (level π H) := by
  refine ⟨fun x hx=>⟨h.1 hx.1,hx.2⟩,fun x hx=>⟨h.2 _ hx.1,?_⟩⟩
  exact (RingHom.ker π).mul_mem_left _ hx.2

theorem Full.extend_line (h:Full k I H) (hy:y∈H) (t:ℕ) :
    Full (t*k) I (ladder H y t) := by
  refine ⟨(ladder.le hy _).trans h.1,?_⟩
  intro x hx
  rw [Nat.cast_mul,mul_assoc]
  exact ladder.contains y t (h.2 _ hx)

variable [IsDedekindDomain A] [CharZero A] [Fact ℓ.Prime]

theorem Full.change_ideal (h:Full k I H) (hi:I≠0) :
    ∃ (J:(Ideal A)⁰) (U:AddSubgroup A), Clean J.val ℓ ∧ Full k J.val U ∧
      ∃u v:A,u≠0∧v≠0∧scale u H=scale v U := by
  let I₀ : (Ideal A)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  obtain ⟨R⟩ := reps_exist (A:=A) (show ℓ.Prime from Fact.out).pos (Nat.zero_lt_one)
  let J := R.rep (ClassGroup.mk0 I₀)
  have hc : ClassGroup.mk0 I₀=ClassGroup.mk0 J := (R.at_class _).symm
  obtain ⟨u,v,hu,hv,he⟩:=ClassGroup.mk0_eq_mk0_iff.mp hc
  change Ideal.span {u}*I=Ideal.span {v}*J.val at he
  let U := (scale u H).comap (AddMonoidHom.mulLeft v)
  have hU (x:A) : x∈U ↔ ∃z∈H,u*z=v*x := Iff.rfl
  refine ⟨J,U,R.hN _,⟨?_,?_⟩,u,v,hu,hv,?_⟩
  · intro x hx
    obtain ⟨z,hz,heq⟩ := (hU _).mp hx
    have hz' : v*x∈Ideal.span {v}*J.val := by
      rw [←he,←heq]
      exact Ideal.mem_span_singleton_mul.mpr ⟨z,h.1 hz,rfl⟩
    obtain ⟨w,hw,hw'⟩:=Ideal.mem_span_singleton_mul.mp hz'
    have hwe : w=x := mul_left_cancel₀ hv hw'
    exact hwe ▸ hw
  · intro x hx
    have hx' : v*x∈Ideal.span {u}*I := by
      rw [he]
      exact Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩
    obtain ⟨z,hz,heq⟩:=Ideal.mem_span_singleton_mul.mp hx'
    refine (hU _).mpr ⟨_,h.2 _ hz,?_⟩
    rw [mul_left_comm u,heq,mul_left_comm (k:A)]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' : u*z∈Ideal.span {v}*J.val := by
      rw [←he];exact Ideal.mem_span_singleton_mul.mpr ⟨z,h.1 hz,rfl⟩
    obtain ⟨w,hw,hw'⟩:=Ideal.mem_span_singleton_mul.mp hz'
    exact ⟨w,(hU _).mpr ⟨z,hz,hw'.symm⟩,hw'⟩
  rintro ⟨z,hz,rfl⟩
  exact (hU _).mp hz

variable [Ring.HasFiniteQuotients A] [Module.Finite ℤ A] [Module.Free ℤ A]

theorem clean_norm {J:Ideal A} (hj:Clean J ℓ) : ¬ℓ∣Ideal.absNorm J := by
  intro hd
  obtain ⟨P,hP,hu,hdv⟩:=Ideal.exists_isMaximal_dvd_of_dvd_absNorm'
    (show ℓ.Prime from Fact.out) J hd
  have hp : (ℓ:ℤ)∈P.under ℤ := by rw [hu];exact Ideal.subset_span (Set.mem_singleton _)
  change algebraMap ℤ A (ℓ:ℤ) ∈ P at hp
  have hb : (ℓ:A)∈P := by simpa using hp
  have ht : (⊤:Ideal A)≤P := by
    rw [←hj.sup_eq]
    exact sup_le (Ideal.dvd_iff_le.mp hdv) ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  exact hP.ne_top (top_unique ht)

variable [Fact p.Prime] [Algebra.IsQuadraticExtension ℤ A] [Fintype (ClassGroup A)]

theorem Full.stationary (h:Full k I H) (hi:I≠0) (hk:0<k) (hcop:¬ℓ∣k)
    (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val) :
    (w^Fintype.card (ClassGroup A)).val (coordJ ιc o H)=coordJ ιc o H := by
  obtain ⟨J,U,hj,hU,u,v,hu,hv,he⟩:=h.change_ideal (ℓ:=ℓ) hi
  have hE : coordJ ιc o H=coordJ ιc o U := congrArg (Function.invFun ιc) (invJ_eq o hu hv he)
  rw [hE]
  exact at_odd o S hm hχ ιc hd hℓ w hg _
    (Nat.mul_pos hk (Ideal.absNorm_pos_of_nonZeroDivisors J))
    (fun h=>((show ℓ.Prime from Fact.out).dvd_mul.mp h).elim hcop (clean_norm hj))
    U (full_wide (Ideal.absNorm_mem J.val) hU)

open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

theorem Full.odd_stationary [NeZero N] (h:Full k I H) (hi:I≠0) (hk:0<k) (hcop:¬ℓ∣k)
    (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val) (M:Model) (m:ℚ) (d:ℤ) :
    move m (w^Fintype.card (ClassGroup A)) (readAt M m d ιc π o H)=readAt M m d ιc π o H := by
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
  · exact h.stationary hi hk hcop o S hm hχ ιc hd hℓ w hg
  exact (h.to_level π).stationary hI hk hcop o S hm hχ ιc hd hℓ w hg

variable {n:ℕ}

theorem stationary_line [NeZero N] (o:Oriented A f) (S:DyadicAt p π) (hm:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (hd:2∣N)
    (D:Fibre S.e o n) (I:(Ideal A)⁰) (u:Tate.U n) (hy:y∈D.orbit I.val u)
    (hk:0<k) (hcop:¬ℓ∣k) (hℓ:2<ℓ) (w:cutGroup χ) (hg:AtInertia ℓ w.val)
    (M:Model) (m:ℚ) (d:ℤ) :
    let V := readAt M m d ιc π o (ladder (D.orbit I.val u) y k)
    move m (w^Fintype.card (ClassGroup A)) V=V := by
  have hF : Full (2^(n+2)) I.val (D.orbit I.val u) :=
    ⟨fun x hx=>((D.mem_left _ _).mp hx).1,fun _ hx=>D.conductor_mem hx u⟩
  have ht : ¬ℓ∣2^(n+2) := by
    intro he
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hℓ)
      ((show ℓ.Prime from Fact.out).dvd_of_dvd_pow he)
  exact (hF.extend_line hy k).odd_stationary (nonZeroDivisors.ne_zero I.property)
    (Nat.mul_pos hk (by positivity)) (fun h=>((show ℓ.Prime from Fact.out).dvd_mul.mp h).elim hcop ht)
    o S hm hχ ιc hd hℓ w hg M m d

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
