import ReciprocalSums.CMForms.CMPulseRatioAll
import ReciprocalSums.Descent.SplitPrimes.Limit
import ReciprocalSums.Descent.Fourier

/-! The same two signs occur in the full unit sum.
The auxiliary column may be an arbitrary fixed address. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {n:ℕ} {χ:Quad ℚ} {m:ℚ} {D B:Type} [Fintype D] {V:Type*} [AddCommMonoid V]

def changeRate (c:ℤ_[2]ˣ) (n:ℕ) : M n ≃ M n where
  toFun x:=red n c.val*x
  invFun x:=red n (c⁻¹).val*x
  left_inv x:=by dsimp only; rw [←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
  right_inv x:=by dsimp only; rw [←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]

theorem changeRate_digit (c:ℤ_[2]ˣ) (u:U n) :
    changeRate c n (Dyadic.digit n u)=red n (c.val*log4 (Tate.lift u)):=by
  change red n c.val * _=_
  rw [map_mul,←digit_red,Tate.lift_spec]

theorem aggregate (C:D→M n) (E:D→B) (Y:D→Geom m)
    (c:ℤ_[2]ˣ) (s:U n→cutGroup χ) (G:M n→B→Geom m→V)
    (ht:∀u:U n,∃τ:Equiv.Perm D,∀d,
      C (τ d)=C d+red n (c.val*log4 (Tate.lift u)) ∧
      E (τ d)=E d ∧ act m (s u).val (Y d)=Y (τ d)) :
    (∑u:U n,∑d:D,if C d=0 then G (Dyadic.digit n u) (E d) (act m (s u).val (Y d)) else 0)=
      (∑d:D,G ((changeRate c n).symm (C d)) (E d) (Y d))+
       ∑d:D,G ((changeRate c n).symm (C d)) (E d) (Y d):=by
  choose τ hτ using ht
  let W:=changeRate c n
  have hc:∀u d,C (τ u d)=C d+W (Dyadic.digit n u):=by
    intro u d
    dsimp [W]
    rw [changeRate_digit]
    exact (hτ u d).1
  have hw:=weighted C W (fun k d=>G (W.symm k) (E d) (Y d)) τ hc
  refine Eq.trans ?_ hw
  refine Finset.sum_congr rfl fun u _=>Finset.sum_congr rfl fun d _=>?_
  simp only [(hτ u d).2.1,(hτ u d).2.2,Equiv.symm_apply_apply]

theorem aggregate_old (C:D→M n) (Y:D→Geom m)
    (c:ℤ_[2]ˣ) (s:U n→cutGroup χ) (G:M n→Geom m→V)
    (ht:∀u:U n,Ray.Shift C Y (s u) (red n (c.val*log4 (Tate.lift u)))) :
    (∑u:U n,∑d:D,if C d=0 then G (Dyadic.digit n u) (act m (s u).val (Y d)) else 0)=
      (∑d:D,G ((changeRate c n).symm (C d)) (Y d))+
       ∑d:D,G ((changeRate c n).symm (C d)) (Y d):=by
  refine aggregate C (fun _=>()) Y c s (fun k _ P=>G k P) ?_
  intro u
  obtain ⟨τ,hτ⟩:=ht u
  exact ⟨τ,fun d=>⟨(hτ d).1,rfl,(hτ d).2⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Fixed old mark, and the full split vertical table, in
the same two-sign identity. The shift constants are supplied by the
calibration and the actual trivial tame action on two-inertia. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ} {V:Type*} [AddCommMonoid V]

theorem at_disk (hb:∀g,Ray.Law ιc o e π R z g (b g).toAdd)
    (D:Fibre e o n) (J:Model) (c:ℤ_[2]ˣ) (s:U n→cutGroup χ)
    (hs:∀u,(b (s u)).toAdd=c.val*log4 (Tate.lift u)) (G:M n→Geom m→V) :
    let Y:=read ιc J m ∘ D.genuine π R
    (∑u:U n,∑d:Disk A n,if coord z d=0 then G (Dyadic.digit n u)
        (act m (s u).val (Y d)) else 0)=
      (∑d:Disk A n,G ((changeRate c n).symm (coord z d)) (Y d))+
       ∑d:Disk A n,G ((changeRate c n).symm (coord z d)) (Y d):=by
  refine aggregate_old (coord (n:=n) z) (read ιc J m ∘ D.genuine π R) c s G ?_
  intro u
  rw [←hs]
  exact (hb (s u)).shift J m D

variable {r h:ℕ} [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
    {ψ:cutGroup χ→*Multiplicative (ZMod (2^h))} {π₀:A→+*ZMod N}
    {R':Reps A N r} {hm:m≠0} {hl:m≠1} {J:Model} {l:ℤ}

theorem at_split (T:Angle.Table o π π₀ ιc e R' P hm hl J l z b L a ψ)
    (D:Fibre e o n) (c:ℤ_[2]ˣ) (s:U n→cutGroup χ)
    (hs:∀u,(b (s u)).toAdd=c.val*log4 (Tate.lift u))
    (ht:∀u,ψ (s u)=1) (G:M n→M h→Geom m→V) :
    let Y:=Angle.raised ιc J m l o π R' P D
    let E:=fun d:Disk A n×(ZMod r)ˣ=>Angle.addr L a d.1.1 d.2
    (∑u:U n,∑d:Disk A n×(ZMod r)ˣ,if coord z d.1=0 then
          G (Dyadic.digit n u) (E d) (act m (s u).val (Y d)) else 0)=
      (∑d:Disk A n×(ZMod r)ˣ,G ((changeRate c n).symm (coord z d.1)) (E d) (Y d))+
       ∑d:Disk A n×(ZMod r)ˣ,G ((changeRate c n).symm (coord z d.1)) (E d) (Y d):=by
  let E:=fun d:Disk A n×(ZMod r)ˣ=>Angle.addr L a d.1.1 d.2
  refine aggregate (fun d=>coord z d.1) E (Angle.raised ιc J m l o π R' P D) c s G ?_
  intro u
  obtain ⟨τ,hτ⟩:=T.coord n D (s u)
  refine ⟨τ,fun d=>?_⟩
  have eq:= (hτ d).1
  rw [hs,ht] at eq
  refine ⟨congrArg Prod.fst eq,?_,?_⟩
  · have e₂:=congrArg Prod.snd eq
    change E (τ d)=E d+0 at e₂
    exact e₂.trans (add_zero _)
  · change actHom m (s u).val (l • read ιc J m (point π o (Angle.deep D R' P d))) =
      l • read ιc J m (point π o (Angle.deep D R' P (τ d)))
    rw [map_zsmul]
    exact congrArg (l • ·) (move_value J m (g:=(s u).val)
      (P:=point π o (Angle.deep D R' P d)) (Q:=point π o (Angle.deep D R' P (τ d))) (hτ d).2)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Match the sign of the genuine Gauss sum on the whole unit
group; the second coordinate is unchanged, including its actual weight. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Return ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {n:ℕ} {K:Type*} [Field K] {χ:Quad ℚ} {m:ℚ} {D B:Type} [Fintype D]

def coefficient (c:ℤ_[2]ˣ) (θ:AddChar (M n) K) : AddChar (M n) K :=
  θ.mulShift (-(red n c.val))

theorem coefficient_apply (c:ℤ_[2]ˣ) (θ:AddChar (M n) K) (x:M n) :
    coefficient c θ (-x)=θ (changeRate c n x):=by
  rw [coefficient,AddChar.mulShift_apply,neg_mul_neg]
  rfl

theorem coefficient_weight (c:ℤ_[2]ˣ) (θ:AddChar (M n) K) (u:U n) :
    Tate.char (coefficient c θ) u=θ (red n c.val*Dyadic.digit n u):=
  coefficient_apply c θ _

theorem coefficient_primitive (c:ℤ_[2]ˣ) {θ:AddChar (M n) K} (ht:θ.IsPrimitive) :
    (coefficient c θ).IsPrimitive:=by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro x hx
  have he:=coefficient_apply c θ (-x)
  rw [neg_neg,hx] at he
  have hz:changeRate c n (-x)=0:=
    (AddChar.IsPrimitive.zmod_char_eq_one_iff _ ht _).mp he.symm
  have hz₀:changeRate c n 0=0:=mul_zero _
  exact neg_eq_zero.mp ((changeRate c n).injective (hz.trans hz₀.symm))

theorem gauss_unit [CharZero K] (c:ℤ_[2]ˣ) {θ:AddChar (M n) K}
    {ψ:AddChar (Tate.R n) K} (hn:0<n) (ht:θ.IsPrimitive) (hψ:ψ.IsPrimitive) :
    Tate.kernel (coefficient c θ) ψ 1≠0:=
  Tate.gauss_ne _ _ hn (coefficient_primitive c ht) hψ

theorem gauss_sum (C:D→M n) (E:D→B) (Y:D→Geom m)
    (c:ℤ_[2]ˣ) (s:U n→cutGroup χ)
    (ht:∀u:U n,∃τ:Equiv.Perm D,∀d,
      C (τ d)=C d+red n (c.val*log4 (Tate.lift u)) ∧
      E (τ d)=E d ∧ act m (s u).val (Y d)=Y (τ d))
    (θ:AddChar (M n) K) (η:B→K) (G:Geom m→K) :
    (∑u:U n,Tate.char (coefficient c θ) u*
       ∑d:D,if C d=0 then η (E d)*G (act m (s u).val (Y d)) else 0)=
      2*∑d:D,θ (C d)*(η (E d)*G (Y d)):=by
  have h:=aggregate C E Y c s (fun x t P=>coefficient c θ (-x)*(η t*G P)) ht
  simp only [coefficient_apply,Equiv.apply_symm_apply] at h
  rw [two_mul]
  simp only [Finset.mul_sum,coefficient_weight,mul_ite,mul_zero]
  exact h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
