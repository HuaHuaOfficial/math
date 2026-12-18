import DotsCMValues
import ReceiverCMIntegral

/-! A single matched basis simultaneously reads all intermediate odd
divisors of N·rad(Nₒ), not just the squarefree deletion labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Return QSeries
open AstraQuadraticOrder
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] {p N n d q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {π : A →+* ZMod N} {I : Ideal A} {D : Fibre e o n} {u : U n}
    {y w : A} {z : ℍ} {s:List ℕ}

theorem From.factor (hs:From N s) (hn:s.Nodup) (hd:d∣s.prod*N) :
    ∃ (rs:List ℕ) (t:ℕ), From N rs ∧ rs.Nodup ∧ rs.Sublist s ∧
      t∣N ∧ d=t*rs.prod := by
  induction s generalizing d with
  | nil => exact ⟨[],d,hs,hn,.refl _,by simpa using hd,by simp⟩
  | cons r s ih =>
    have hr := (tame_prime (hs r List.mem_cons_self)).1
    obtain ⟨_,hn₂⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons,mul_assoc] at hd
    by_cases h:r∣d
    · obtain ⟨l,rfl⟩ := h
      obtain ⟨rs,t,h₁,h₂,h₃,h₄,rfl⟩ :=
        ih hs.tail hn₂ ((Nat.mul_dvd_mul_iff_left hr.pos).mp hd)
      have ht : (r::rs).Sublist (r::s) := h₃.cons_cons _
      exact ⟨r::rs,t,fun a ha => hs a (ht.subset ha), ht.nodup hn,ht,h₄,by rw [List.prod_cons];ring⟩
    · have hc := (hr.coprime_iff_not_dvd.mpr h).symm
      obtain ⟨rs,t,h₁,h₂,h₃,h₄,h₅⟩ := ih hs.tail hn₂ (hc.dvd_of_dvd_mul_left hd)
      exact ⟨rs,t,h₁,h₂,h₃.cons _,h₄,h₅⟩

variable [NeZero N]

theorem kernel_times (hd : d∣N) {r:ℕ} (he:N=d*r) {x:A}
    (hx:x∈I*RingHom.ker (Head.part π hd)) :
    (r:A)*x∈I*RingHom.ker π := by
  have h : Ideal.span {(r:A)} * RingHom.ker (Head.part π hd) ≤ RingHom.ker π := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp ha
    exact (Head.divide π he hd w).mpr hw
  have ht := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (r:A)) hx
  rw [mul_left_comm] at ht
  exact Ideal.mul_mono_right h ht

theorem Runs.middle (hd:d∣N) (hH:Runs (D.orbit I u) y w)
    (hL:Runs (D.orbit (I*RingHom.ker π) u) ((N:A)*y) w)
    (hp:0<det (o.i y) (o.i w)) :
    Runs (D.orbit (I*RingHom.ker (Head.part π hd)) u) ((d:A)*y) w := by
  have hi : RingHom.ker π ≤ RingHom.ker (Head.part π hd) := by
    intro a ha
    change ZMod.castHom hd (ZMod d) (π a)=0
    rw [RingHom.mem_ker] at ha
    rw [ha,map_zero]
  have hs : I*RingHom.ker π ≤ I*RingHom.ker (Head.part π hd) := Ideal.mul_mono_right hi
  have h₁ := (D.mem_left _ _).mp hH.first
  have h₂ := (D.mem_left _ _).mp hL.second
  refine Runs.mk ((D.mem_left _ _).mpr ⟨?_,?_⟩)
    ((D.mem_left _ _).mpr ⟨hs h₂.1,h₂.2⟩) ?_
  · rw [mul_comm (d:A) y]
    exact Ideal.mul_mem_mul h₁.1 (by rw [RingHom.mem_ker,map_natCast,ZMod.natCast_self])
  · rw [map_mul,map_mul,map_natCast,map_natCast,h₁.2,mul_left_comm]
  intro x hx
  obtain ⟨hₓ,hₓ'⟩ := (D.mem_left _ _).mp hx
  have h₀ : x∈D.orbit I u := (D.mem_left _ _).mpr ⟨Ideal.mul_le_left hₓ,hₓ'⟩
  obtain ⟨i,j,rfl⟩ := (hH _).mp h₀
  obtain ⟨r,hr⟩ := (show ∃ r:ℕ, N=d*r from hd)
  have hr₀ : (r:ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr fun hz => NeZero.ne N (by rw [hr,hz,mul_zero])
  have h₃ := kernel_times hd hr hₓ
  have h₄ : (r:A)*((i:A)*y+j*w)∈D.orbit (I*RingHom.ker π) u := by
    apply (D.mem_left _ _).mpr
    refine ⟨h₃,?_⟩
    rw [map_mul,map_mul,map_natCast,map_natCast,hₓ',mul_left_comm]
  obtain ⟨k,l,hk⟩ := (hL _).mp h₄
  have hi₀ : (r:ℤ)*i-k*N=0 := by
    apply (independent (j:=(r:ℤ)*j-l) hp ?_).1
    push_cast
    linear_combination hk
  have hi' : i = k*(d:ℤ) := by
    apply mul_left_cancel₀ hr₀
    rw [sub_eq_zero.mp hi₀,hr,Nat.cast_mul]
    ring
  exact ⟨k,j,by rw [hi',Int.cast_mul,Int.cast_natCast];ring⟩

variable [IsDedekindDomain A] [CharZero A] [Fintype (ClassGroup A)]
   [Fact p.Prime] [Ring.HasFiniteQuotients A]
   [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
   {S : DyadicAt p π} {σ : ℂ →+* ℂ_[2]}

theorem Shape.read_unit (D : Fibre S.e o n) (R : Reps A N q)
    (hσ : ∀ a, σ (o.i a) = incl (S.e a)) (hm:p%8=7) (hd:2∣N)
    (hi:Clean I 2) (hz:Shape o (D.orbit I u) z) :
    ‖σ (chartFn z)‖=1 := by
  let I₀ : (Ideal A)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero (by
    obtain ⟨x,hx,h₁⟩ := hi.residue (Head.part π hd)
    intro he
    rw [he] at hx
    have hx' : x=0 := hx
    rw [hx',map_zero] at h₁
    exact zero_ne_one h₁)⟩
  let c := ClassGroup.mk0 I₀
  obtain ⟨k,hk⟩ := normalize_all D π (I:=I₀) (J:=R.rep c) hi
    ((R.hN c).smaller hd) (R.at_class c).symm
  have hw := hk 1 u
  rw [one_mul,one_mul] at hw
  have he := (crossed o S hσ hm hd D R (c,k*u)).1
  change ‖σ (ji (point π o (D.orbit (R.rep c).val (k*u))))‖=1 at he
  rw [←D.clean_eq π (R.hN c),←hw] at he
  change ‖σ (cusp ((D.orbit I u).map o.i.toAddMonoidHom))‖=1 at he
  have hp : cusp ((D.orbit I u).map o.i.toAddMonoidHom)=chartFn z := by
    rw [←inv_inv (cusp _),hz.j]
    unfold Landing.jj chartFn
    rw [inv_div]
  rwa [hp] at he

/-- All prescribed divisor values are read in the same two-frame
basis used by the actual deletion formula, for the *same* z. -/
theorem divisor_unit (D : Fibre S.e o n) (R : Reps A N q)
    (hσ : ∀ a, σ (o.i a) = incl (S.e a)) (hm:p%8=7) (hd:2∣N)
    (hi:Clean I N) (hF:Flush π I w) (hH:Runs (D.orbit I u) y w)
    (hL:Runs (level π (D.orbit I u)) ((N:A)*y) w) (hu:IsUnit (π y))
    (hp:0<det (o.i y) (o.i w)) (hz:o.i y=o.i w*(z:ℂ)) (hfans:Fans π)
    (hdiv:d∣(tame N).toList.prod*N) (ho:Odd d) :
    ‖σ (chartFn (multiple z d ho))‖=1 := by
  have ht : From N (tame N).toList := by intro r hr;simpa using hr
  obtain ⟨s,t,hs,hs',_,htd,hdt⟩ := ht.factor (Finset.nodup_toList _) hdiv
  have htodd : Odd t := ho.of_dvd_nat ⟨_,hdt⟩
  have hw : Clean (branch π s * I * RingHom.ker (Head.part π htd)) 2 :=
    (hs.clean (hi.smaller hd) π).mul_left (clean_odd htodd (Head.part π htd))
  have hpos : 0<det (o.i ((s.prod:A)*y)) (o.i w) := by
    rw [map_mul,map_natCast,←Complex.ofReal_natCast]
    have hsp : (0:ℝ)<s.prod :=
      Nat.cast_pos.mpr (by obtain ⟨k,hk⟩ := hs.odd; omega)
    unfold det at *
    rw [Complex.im_ofReal_mul,Complex.re_ofReal_mul,mul_assoc,mul_assoc,←mul_sub]
    exact mul_pos hsp hp
  obtain ⟨h₁,h₂⟩ := translate_both hi hF hH hL hu hfans hs hs'
  apply Shape.read_unit D R hσ hm hd hw (u:=u)
  apply (Runs.middle htd h₁ h₂ hpos).shape (det_ne hp)
  change o.i ((t:A)*((s.prod:A)*y))=o.i w*((d:ℂ)*z)
  rw [map_mul,map_mul,map_natCast,map_natCast,hz,hdt,Nat.cast_mul]
  ring

theorem all_units {D : Fibre S.e o (n+1)} (R : Reps A N q)
    (hσ : ∀ a, σ (o.i a) = incl (S.e a)) (hm:p%8=7) (hd:2∣N)
    (hfans:Fans π) (j:Disk A (n+1)) {v:A} (hF:Fits D (R.rep j.1).val j.2 y v)
    (hz:o.i y=o.i (2*v)*(z:ℂ)) {M:ℕ} (ho:Odd M) (hw:M∣(tame N).toList.prod*N) :
    ∀d:ℕ, d∣M → ∀hd':d≠0, ‖σ (chartFn ⟨(d:ℂ)*z, by
      rw [←Complex.ofReal_natCast,Complex.im_ofReal_mul]
      exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd')) z.im_pos⟩)‖=1 := by
  intro d hd₁ hd₂
  exact divisor_unit D R hσ hm hd (R.hN _) hF.all hF.H hF.L hF.unit hF.pos hz hfans
    (hd₁.trans hw) (ho.of_dvd_nat hd₁)

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.From.factor
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Runs.middle
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Shape.read_unit
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.all_units
end