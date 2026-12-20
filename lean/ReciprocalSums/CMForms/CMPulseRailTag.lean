import ReciprocalSums.CMForms.CMPulseBase
import ReciprocalSums.LocalRamification.RamTracks
import ReciprocalSums.Descent.SplitPrimes.Limit
import ReciprocalSums.Descent.SplitPrimes.Roll
import ReciprocalSums.CMForms.CMPulseMaster

/-! The positive-depth and central points in the Amice
calculation are literally the same marked integral table. Both signs
use one fixed underlying odd-index lattice. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.DyadicMarker Return Return.Landing ReciprocalSums.Selmer QSeries.Quay
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
open ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π π':A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {x:ClassGroup A→ℤ_[2]ˣ} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {m:ℚ} {J:Model}
omit [Fintype (ClassGroup A)] in
theorem column_nice [Ring.HasFiniteQuotients A] (hd:2∣N) (R:Reps A N q) (i:ClassGroup A) :
    OddSpan (R.rep i).val.toAddSubgroup ∧ covered π (R.rep i).val.toAddSubgroup:=by
  obtain ⟨k,hk,hcop,hI⟩:=Hilbert.coprime_scalar (R.rep i) ((R.hN i).smaller hd)
  exact ⟨⟨k,Nat.coprime_two_left.mp hcop,fun x=>(R.rep i).val.mul_mem_right x hI⟩,
    cover_old π (R.hN i)⟩

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem split_nice {r:ℕ} [Fact r.Prime] (P:Split A r) (hr:Odd r)
    (hn:r.Coprime N) {L:AddSubgroup A} (h:OddSpan L) (hc:covered π L)
    (z:Option (ZMod r)) : OddSpan (Hilbert.slice P L z) ∧ covered π (Hilbert.slice P L z):=by
  refine ⟨h.ker hr (Hilbert.form P z),fun u=>?_⟩
  obtain ⟨x,hx,hx'⟩:=hc ((r:ZMod N)⁻¹*u)
  refine ⟨r • x,⟨L.nsmul_mem hx _,?_⟩,?_⟩
  · change Hilbert.form P z (r • x)=0
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [map_nsmul,nsmul_eq_mul,hx',←mul_assoc,ZMod.coe_mul_inv_eq_one _ hn,one_mul]

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem cut_zero (L:AddSubgroup A) (φ:A→+ℤ_[2]) : cut L φ 0=L:=by
  ext x
  rw [cut_iff]
  simp

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem cut_top (D:Fibre e o n) (I:Ideal A) (u:ℤ_[2]ˣ) :
    cut I.toAddSubgroup (Cross o e u) (n+2)=D.orbit I (redU (n+2) u):=by
  rw [←descendant_top o e I D, lift_sub o e I u le_rfl]
  ext y
  rw [cut_iff]
  rfl

theorem cut_slice {r:ℕ} [Fact r.Prime] (P:Split A r) (i:ClassGroup A) (t:(ZMod r)ˣ)
    (D:Fibre e o n) (R:Reps A N q) (x:ClassGroup A→ℤ_[2]ˣ) :
    cut (Angle.layer R P (i,t)) (Cross o e (x i)) (n+2)=
      Angle.deep D R P (sectionAt n x i,t):=by
  change cut (Hilbert.slice P (R.rep i).val.toAddSubgroup (some t.val))
    (Cross o e (x i)) (n+2)=
      Hilbert.slice P (D.orbit (R.rep i).val (redU (n+2) (x i))) (some t.val)
  rw [←cut_top D _ (x i)]
  unfold Hilbert.slice
  ext z
  simp only [cut,AddSubgroup.mem_inf]
  tauto

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] in
theorem marker_pos (π π':A→+*ZMod N) (n:ℕ) : marker π π' (n+2)=π:=by
  simp [marker]

theorem base_old (o:Oriented A f) (e:A→+*ℤ_[2]) (π π':A→+*ZMod N) (R:Reps A N q)
    (i:ClassGroup A) (u:ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (m:ℚ) :
    track o e π π' (R.rep i).val.toAddSubgroup ιc J m u 0=
      read ιc J m (point π' o (R.rep i).val.toAddSubgroup):=by
  simp [track,QSeries.Quay.layer,cut_zero,marker]

theorem high_old (π π':A→+*ZMod N) (D:Fibre e o n) (R:Reps A N q)
    (i:ClassGroup A) (x:ClassGroup A→ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (m:ℚ) :
    track o e π π' (R.rep i).val.toAddSubgroup ιc J m (x i) (n+2)=
      read ιc J m (D.genuine π R (sectionAt n x i)):=by
  unfold track QSeries.Quay.layer
  rw [marker_pos,cut_top D]
  rfl

theorem base_tame {r:ℕ} [Fact r.Prime] (o:Oriented A f) (e:A→+*ℤ_[2])
    (π π':A→+*ZMod N) (R:Reps A N q) (P:Split A r)
    (i:ClassGroup A) (t:(ZMod r)ˣ) (u:ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (m:ℚ) (l:ℤ) :
    l • track o e π π' (Angle.layer R P (i,t)) ιc J m u 0=
      Angle.pay ιc J m l o π' R P (i,t):=by
  simp only [track,QSeries.Quay.layer,cut_zero,marker,ite_true,Angle.pay]

theorem high_tame {r:ℕ} [Fact r.Prime] (π π':A→+*ZMod N)
    (D:Fibre e o n) (R:Reps A N q) (P:Split A r) (i:ClassGroup A)
    (t:(ZMod r)ˣ) (x:ClassGroup A→ℤ_[2]ˣ) (ιc:AA→+*ℂ) (J:Model) (m:ℚ) (l:ℤ) :
    l • track o e π π' (Angle.layer R P (i,t)) ιc J m (x i) (n+2)=
      Angle.raised ιc J m l o π R P D (sectionAt n x i,t):=by
  unfold track QSeries.Quay.layer
  rw [marker_pos,cut_slice P i t D R x]
  rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! The tag bound is evaluated at turn one on the
literal marked points. A lift of the residue class one need not be
the unit one, so it is not used here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n r h:ℕ} [Fact r.Prime] {π π':A→+*ZMod N} {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {J:Model} {ιc:AA→+*ℂ}
    {R:Reps A N r} {P:Split A r} {z:ClassGroup A→ℤ_[2]}
    {L:(ZMod r)ˣ→*Multiplicative (M h)} {a:ClassGroup A→M h}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {ψ:cutGroup χ→*Multiplicative (M h)}
    {m δ:ℚ} {hm:m≠0} {hl:m≠1} {G:Geom m→+K₂} {l:ℤ}
open Tate.DyadicMarker QSeries.Quay
open ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.EllipticCurves.Good
open PrincipalTest ReciprocalSums.QuadraticOrders Facing
open scoped nonZeroDivisors
variable {x:ClassGroup A→ℤ_[2]ˣ} {g:ℤ_[2]ˣ→cutGroup χ} {c:ℤ_[2]ˣ}
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {σ:ℂ→+*K₂}

theorem packet_at {Y:ℕ→Geom m} (ι:AA→+*K₂) (δ:ℚ)
    (h1:g 1=1) (hn:admissible N n)
    (hs:∀s:Grid Bool,GridFits N s →
      (fun v=>Tube.tag ι (δ:K₂) (act m (g (s.turn v)).val (Y (s.atLevel v))))∈s.row) :
    ‖Tube.tag ι (δ:K₂) (Y n)‖≤1:=by
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_isPrimitiveRoot K₂ (2^n)
  let s:Grid Bool:=⟨n,ζ,hζ,(fun t=>if t then n else 0),
    (fun t=>by split <;> omega),(fun _=>1),false⟩
  have hf:GridFits N s:=by
    refine ⟨rfl,rfl,?_⟩
    intro t
    cases t with
    | false => exact .inl rfl
    | true => exact hn
  have e':=packet_bound s.small (hs s hf) true
  change ‖Tube.tag ι (δ:K₂) (act m (g 1).val (Y n))‖≤1 at e'
  rw [h1] at e'
  change ‖Tube.tag ι (δ:K₂) (act m 1 (Y n))‖≤1 at e'
  rw [act_one] at e'
  exact e'

theorem admissible_mono {j:ℕ} (ha:admissible N (j+2)) (hn:j≤n) :
    admissible N (n+2):=by
  refine .inr (fun u hu=>?_ )
  exact lt_of_lt_of_le ((ha.resolve_left (by omega)) u hu) (Nat.add_le_add_right hn 2)

theorem layer_nice [Ring.HasFiniteQuotients A] (hd:2∣N) (R:Reps A N r)
    (P:Split A r) (hr:Odd r) (hn:r.Coprime N) (j:Angle.Pair A r) :
    OddSpan (Angle.layer R P j) ∧ covered π (Angle.layer R P j):=by
  obtain ⟨hw,hc⟩:=column_nice (π:=π) hd R j.1
  exact split_nice P hr hn hw hc (some j.2.val)

variable [Ring.HasFiniteQuotients A]

theorem actual_tags (hd:2∣N) (R:Reps A N r) (P:Split A r) (hr:Odd r)
    (hn:r.Coprime N) (ι:AA→+*K₂) (δ:ℚ)
    (h0:∀{B:AddSubgroup A},OddSpan B→covered π B→∀u:ℤ_[2]ˣ,∀j:ℕ,
      admissible N j → ‖Tube.tag ι (δ:K₂) (track o e π π' B ιc J m u j)‖≤1) :
    (∀d,‖Tube.tag ι (δ:K₂) (Angle.pay ιc J m 1 o π' R P d)‖≤1) ∧
    ∀{n:ℕ},admissible N (n+2)→∀D:Fibre e o n,∀d,
      ‖Tube.tag ι (δ:K₂) (Angle.raised ιc J m 1 o π R P D d)‖≤1:=by
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨hw,hc⟩:=layer_nice (π:=π) hd R P hr hn (i,t)
    have e0:=base_tame o e π π' R P i t 1 ιc J m 1
    rw [one_smul ℤ] at e0
    rw [←e0]
    exact h0 hw hc 1 0 (.inl rfl)
  intro n ha D
  rintro ⟨⟨i,u⟩,t⟩
  obtain ⟨hw,hc⟩:=layer_nice (π:=π) hd R P hr hn (i,t)
  have e0:=high_tame π π' D R P i t (fun _=>Tate.lift u) ιc J m 1
  rw [one_smul ℤ,sectionAt,Tate.lift_spec] at e0
  rw [←e0]
  exact h0 hw hc _ _ ha

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
