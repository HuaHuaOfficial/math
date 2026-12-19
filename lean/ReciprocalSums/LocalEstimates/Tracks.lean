import ReciprocalSums.LocalEstimates.Tables
import ReciprocalSums.Modularity.HingeB
import ReciprocalSums.Descent.SplitPrimes.Cycle
import ReciprocalSums.CMForms.CMPrimitive
import ReciprocalSums.CMForms.CMOrder
import ReciprocalSums.DescentCohomology.CTBridge
import ReciprocalSums.DescentCohomology.CTBoth
/-! # Evaluate a lower chart on a higher CM mark

All shifts use a *single* adapted basis, including terms whose tag is
already divisible by a translating prime.  No lower-level chart is
silently identified with the given high one. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
open Tate Velu UpperHalfPlane Filter Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open PrincipalTest Hilbert
open scoped Classical nonZeroDivisors MatrixGroups
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A]
    {p N n k q d r:ℕ} [NeZero N] {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} {e:A→+*ℤ_[2]} {I:Ideal A} {H:AddSubgroup A}
    {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ} {m:ℚ} {M:Model}
    {y w:A} {s:List ℕ} {z:ℍ} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}

theorem floor_eq (π:A→+*ZMod N) (hi:Clean I N) (hh:H≤I.toAddSubgroup)
    (hd:s.prod∣N) :
    reduce (AxisPair.branch π s) I H=level (Head.part π hd) H:=by
  unfold PrincipalTest.reduce level
  rw [branch_kernel π hd,mul_comm,(hi.smaller hd).ker_inf]
  ext x
  exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hh h.1,h.2⟩⟩

theorem floor_runs (hi:Clean I N) (hh:H≤I.toAddSubgroup)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hd:s.prod∣N) :
    Runs (reduce (AxisPair.branch π s) I H) ((s.prod:A)*y) w:=by
  rw [floor_eq π hi hh hd]
  apply h.at_level
  · exact hy.map (ZMod.castHom hd (ZMod s.prod))
  · change ZMod.castHom hd (ZMod s.prod) (π w)=0
    rw [hw,map_zero]

theorem floor_wide (π:A→+*ZMod N) (hi:Clean I N) (hh:H≤I.toAddSubgroup)
    (h:Wide H) (hd:s.prod∣N) :
    Wide (reduce (AxisPair.branch π s) I H):=by
  rw [floor_eq π hi hh hd]
  obtain ⟨k,hk,h⟩:=h
  refine ⟨k*s.prod, Nat.mul_pos hk (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)),fun x=>?_⟩
  rw [Nat.cast_mul,mul_assoc]
  refine ⟨h _,?_⟩
  change Head.part π hd ((k:A)*((s.prod:A)*x)) = 0
  rw [map_mul,map_mul,map_natCast _ s.prod,ZMod.natCast_self,zero_mul,mul_zero]

def stretchBy (z:ℍ) (d:ℕ) (hd:0<d) : ℍ :=
  ⟨(d:ℂ)*z,by simpa using mul_pos (show (0:ℝ)<d by positivity) z.im_pos⟩

theorem stretch_arg (z:ℍ) {d:ℕ} (hd:0<d) :
    qt (stretchBy z d hd)=qt z^d:=by
  unfold qt
  rw [← Complex.exp_nat_mul]
  change Complex.exp (_*((d:ℂ)*z))=_
  congr 1;ring

theorem shared (hi:Clean I N) (hh:H≤I.toAddSubgroup)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hd:1<d) (hs:d*s.prod∣N) (h₀:0<s.prod) :
    Shape o (reduce (AxisPair.branch π s) I H) (stretchBy z s.prod h₀) ∧
    dualJ (pressed o π I H d s)=bothJ hd (stretchBy z s.prod h₀):=by
  have hu:Shape o (reduce (AxisPair.branch π s) I H) (stretchBy z s.prod h₀):=by
    apply (floor_runs (s:=s) hi hh h hy hw (dvd_of_mul_left_dvd hs)).shape hw'
    change o.i _=o.i w*((s.prod:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  have hv:Shape o (reduce (AxisPair.branch π (d::s)) I H)
      (otherZ hd (stretchBy z s.prod h₀)):=by
    apply (floor_runs (s:=d::s) hi hh h hy hw (by rwa [List.prod_cons])).shape hw'
    change o.i _=o.i w*((d:ℂ)*((s.prod:ℂ)*z))
    rw [map_mul,map_natCast,hz,List.prod_cons,Nat.cast_mul];ring
  rw [branch_cons] at hv
  refine ⟨hu,?_⟩
  change ![(cusp ((reduce (AxisPair.branch π s) I H).map o.i.toAddMonoidHom))⁻¹,
    (cusp ((reduce (twig π d*AxisPair.branch π s) I H).map o.i.toAddMonoidHom))⁻¹]=_
  rw [hu.j,hv.j]
  rfl

variable [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem pressed_real (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (o:Oriented A f) (ιc:AA→+*ℂ)
    (hi:Clean I N) (hh:H≤I.toAddSubgroup) (hw:Wide H) (hs:d*s.prod∣N) :
    AlgebraicAt ιc (pressed o π I H d s):=by
  have hx (r:List ℕ) (hr:r.prod∣N) :
      ιc (coordJ ιc o (reduce (AxisPair.branch π r) I H))=
      invJ o (reduce (AxisPair.branch π r) I H):=by
    obtain ⟨k,hk,hk'⟩:=floor_wide (s:=r) π hi hh hw hr
    exact congrFun (Hilbert.algebraic o S ho hχ ιc hk hk') 0
  have h':=hx (d::s) (by rwa [List.prod_cons])
  rw [branch_cons] at h'
  funext j
  fin_cases j
  · exact hx s (dvd_of_mul_left_dvd hs)
  · exact h'

theorem plate (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) {hd:1<d} (hp:Param M m hd b V c)
    (hc:OpenAt M d p) (ιc:AA→+*ℂ)
    (hi:Clean I N) (hh:H≤I.toAddSubgroup) (hu:Wide H)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hs:d*s.prod∣N) :
    plain ιc m (read ιc M m (pressed o π I H d s))=
      V (c*eichlerDisk m d b (qt z^s.prod)):=by
  have he:=shared hi hh h hy hw hw' hz hd hs
    (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hs) (NeZero.pos N))
  have h₀:=read_at hm hl hp (pressed_real S ho hχ o ιc hi hh hu hs) he.2
    (hc (floor_wide π hi hh hu (dvd_of_mul_left_dvd hs)) he.1)
  rw [h₀.2]
  change V (c*eichlerDisk m d b (qt _))=_
  rw [stretch_arg]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
end

/-! # The actual odd-place deletion at the original primitive level

Only a kernel translated along the chosen prime ideals is used.
The upper chart scale is fixed by the integral denominator-clearing
factor; at the lower chart the 2-depletion is made before the odd moves.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
open Tate Velu UpperHalfPlane Filter Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open PrincipalTest Hilbert
open scoped Classical nonZeroDivisors MatrixGroups
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A]
    {p N n k q d r:ℕ} [NeZero N] {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} {e:A→+*ℤ_[2]} {I:Ideal A} {H:AddSubgroup A}
    {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ} {m:ℚ} {M:Model}
    {y w:A} {s:List ℕ} {z:ℍ} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}

open Pulse ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator

def straight (b:ℕ→ℤ) (q:ℕ) : Numerator := ⟨q,b q,0⟩

theorem straight_push {l:List ℕ} (σ:ℕ→cutGroup χ) (g:cutGroup χ) (q:ℕ) (Y:Geom m) :
    actHom m g.val (front m (q::l) (straight b) σ Y)=
      q • actHom m g.val (front m l (straight b) σ Y)-
      b q • actHom m (g*(σ q)).val (front m l (straight b) σ Y):=by
  change actHom m g.val (turnAt m (straight b q) (σ q) (front m l (straight b) σ Y))=_
  simp only [turnAt,straight,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,AddMonoidHom.id_apply,zero_smul,add_zero,
    map_sub,map_zsmul,map_nsmul,Nat.cast_smul_eq_nsmul]
  change _= _ - b q • act m (g.val*(σ q).val) _
  rw [act_mul];rfl

theorem sweep (σ:ℕ→cutGroup χ) (Y:Geom m) (t:ℂ) (ht:‖t‖<1)
    (hb:Allow d b) (h2:2∣d)
    (hY:∀ (s:List ℕ),d*s.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      plain ιc m (actHom m g.val Y)=V (c*eichlerDisk m d (trim b [2]) (t^s.prod)))
    (l:List ℕ) (hv:∀q∈l,Hits ιc o k (σ q) (twig π q)) :
    ∀(s:List ℕ),d*s.prod*l.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      plain ιc m (actHom m g.val (front m l (straight b) σ ((2:ℤ) • Y)))=
      pointChange (fun s=>V (c*eichlerDisk m d b s)) b l (t^s.prod):=by
  induction l with
  | nil=>
    intro s hs g hg
    rw [List.prod_nil,mul_one] at hs
    have hp:0<s.prod:=Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hs) (NeZero.pos N)
    have ht':‖t^s.prod‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) ht hp.ne'
    change plain ιc m (actHom m g.val ((2:ℤ) • Y))=_
    rw [map_zsmul,map_zsmul,hY s hs g hg,pointChange,←map_sub,←mul_sub,
      disk_twist m hb h2 ht',←map_zsmul,zsmul_eq_mul]
    congr 1;push_cast;ring
  | cons q l ih=>
    intro s hs g hg
    rw [List.prod_cons] at hs
    have h₁:d*s.prod*l.prod∣N:=dvd_trans
      (mul_dvd_mul_left _ (dvd_mul_left _ _)) hs
    have h₂:d*(q::s).prod*l.prod∣N:=by
      rw [List.prod_cons, show d*(q*s.prod)*l.prod=d*s.prod*(q*l.prod) by ring]
      exact hs
    have hq:Hits ιc o k (g*σ q) (AxisPair.branch π (q::s)):=by
      rw [branch_cons,mul_comm]
      exact hits_mul hg (hv q List.mem_cons_self) (twig_ne π q)
    have h:=ih (fun r hr=>hv r (List.mem_cons_of_mem _ hr))
    rw [straight_push,map_sub,map_nsmul,map_zsmul (plain ιc m),h s h₁ g hg,h (q::s) h₂ (g*σ q) hq,
      pointChange,List.prod_cons,mul_comm q s.prod,pow_mul]

theorem word_moved (hi:I≠0) (hh:Full k I H)
    (hg:Hits ιc o k g (AxisPair.branch π s)) (M:Model) (d:ℕ) :
    actHom m g.val (read ιc M m (pressed o π I H d []))=
      read ιc M m (pressed o π I H d s):=by
  have hid:reduce 1 I H=H:=by unfold PrincipalTest.reduce;rw [one_mul,inf_eq_left.mpr hh.1]
  have h₁:=hg I hi H hh
  have h₂:=hg (twig π d * I) (mul_ne_zero (twig_ne π d) hi)
    _ (reduce_full (twig π d) hh)
  rw [reduce_mul,mul_comm (AxisPair.branch π s)] at h₂
  apply move_value
  unfold pressed
  rw [show AxisPair.branch π []=1 by simp [AxisPair.branch],mul_one,hid]
  funext i
  fin_cases i
  · exact h₁
  · exact h₂

variable [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem translate_all (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) {hd:1<d} (hp:Param M m hd (trim b [2]) V c)
    (hc:OpenAt M d p) (ιc:AA→+*ℂ) (hb:Allow d b) (h2:2∣d)
    (hi:Clean I N) (hi':I≠0) (hh:Full k I H) (hu:Wide H)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hs:d*(tame d).toList.prod∣N) (σ:ℕ→cutGroup χ)
    (hv:∀q∈tame d,Hits ιc o k (σ q) (twig π q)) :
    plain ιc m (front m (tame d).toList (straight b) σ
      ((2:ℤ) • read ιc M m (pressed o π I H d [])))=
    V ((2*((tame d).toList.prod:ℂ)*c)*eichlerDisk m d 0 (qt z)):=by
  let Y:=read ιc M m (pressed o π I H d [])
  have hY:∀ (s:List ℕ),d*s.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      plain ιc m (actHom m g.val Y)=V (c*eichlerDisk m d (trim b [2]) (qt z^s.prod)):=by
    intro s hs g hg
    dsimp only [Y]
    rw [word_moved hi' hh hg]
    exact plate S ho hχ hm hl hp hc ιc hi hh.1 hu h hy hw hw' hz hs
  have h0:Hits ιc o k (1:cutGroup χ) (AxisPair.branch π []):=by
    rw [show AxisPair.branch π []=1 by simp [AxisPair.branch]]
    exact hits_one
  have ht:=qt_small z.im_pos
  have H₀:=sweep σ Y (qt z) ht hb h2 hY (tame d).toList
    (fun q hq=>hv q (Finset.mem_toList.mp hq)) [] (by simpa using hs) 1 h0
  rw [List.prod_nil,pow_one,point_depleted V c m hb (by omega) h2 ht] at H₀
  change plain ιc m (act m 1 _) = _ at H₀
  rwa [act_one] at H₀

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
end

/-! # A single lower chart and its inflation give the same point table

The high chart of the not-yet-odd-depleted reading provides simultaneous
equivariance at the original two coordinates.  The lower chart, evaluated
on the very same lattice, is used for the actual horizontal shifts. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
open Tate Velu UpperHalfPlane Filter Return Return.Landing QSeries
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open PrincipalTest Hilbert
open scoped Classical nonZeroDivisors MatrixGroups
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A]
    {p N n k q d r:ℕ} [NeZero N] {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} {e:A→+*ℤ_[2]} {I:Ideal A} {H:AddSubgroup A}
    {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ} {m:ℚ} {M:Model}
    {y w:A} {s:List ℕ} {z:ℍ} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}

open Pulse ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
variable {J M':Model}

theorem tame_width (d:ℕ) : d*(tame d).toList.prod∣d^2:=by
  have h:From d (tame d).toList:=fun r hr=>Finset.mem_toList.mp hr
  rw [sq]
  exact mul_dvd_mul_left _ (h.dvd (Finset.nodup_toList _))

variable [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {hN:1<N} {hd:1<d}

theorem tracks (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hNd:N=d^2) (hb:Allow d b) (h2:2∣d)
    (hp:Param M m hd (trim b [2]) V c) (hc:OpenAt M d p)
    (hm':Param M' m hN (trim b [2]) V c) (hc':ClearAt M' N p)
    (hu':Param J m hN 0 V (scaledOdd d c)) (hu'':ClearAt J N p) (ιc:AA→+*ℂ)
    (hi:Clean I N) (hi':I≠0) (hh:Full k I H) (hu:Wide H) (hcov:covered π H)
    (σ:ℕ→cutGroup χ) (hv:∀q∈tame d,Hits ιc o k (σ q) (twig π q)) :
    read ιc J m (point π o H)=front m (tame d).toList (straight b) σ
      ((2:ℤ) • read ιc M' m (point π o H)):=by
  have hinj:Function.Injective (plain ιc m):=
    onPoints_injective ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m)
  obtain ⟨y,w,z,hy,hw,h,hwo,hz⟩:=hu.basis o hN hcov
  have hshape:=shaped_pair hN h hy hw hwo hz
  have hs:d*(tame d).toList.prod∣N:=by rw [hNd];exact tame_width d
  have hL:read ιc M' m (point π o H)=read ιc M m (pressed o π I H d []):=by
    apply hinj
    have hd₀:d*([]:List ℕ).prod∣N:=by
      rw [List.prod_nil,mul_one,hNd]
      exact dvd_pow_self _ (by decide : 2≠0)
    rw [read_shape S ho hχ hm hl hm' hc' ιc hu hshape,
      plate S ho hχ hm hl hp hc ιc hi hh.1 hu h hy hw hwo hz hd₀,List.prod_nil,pow_one]
    unfold eichler
    rw [hNd,square_disk]
    rfl
  rw [hL]
  apply hinj
  rw [read_shape S ho hχ hm hl hu' hu'' ιc hu hshape,
    translate_all S ho hχ hm hl hp hc ιc hb h2 hi hi' hh hu h hy hw hwo hz hs σ hv]
  unfold eichler
  rw [hNd,square_disk]
  rfl

variable [Fact r.Prime]

theorem covered_slice (π:A→+*ZMod N) (P:Split A r) (hr:r.Coprime N)
    (hc:covered π H) (v:Option (ZMod r)) : covered π (Hilbert.slice P H v):=by
  intro u
  obtain ⟨x,hx,hx'⟩:=hc ((r:ZMod N)⁻¹*u)
  refine ⟨r • x,⟨H.nsmul_mem hx _,?_⟩,?_⟩
  · change Hilbert.form P v (r • x)=0
    rw [map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  rw [map_nsmul,nsmul_eq_mul,hx',←mul_assoc,ZMod.coe_mul_inv_eq_one _ hr,one_mul]

theorem deep_tracks (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hNd:N=d^2) (hb:Allow d b) (h2:2∣d)
    (hp:Param M m hd (trim b [2]) V c) (hc:OpenAt M d p)
    (hm':Param M' m hN (trim b [2]) V c) (hc':ClearAt M' N p)
    (hu':Param J m hN 0 V (scaledOdd d c)) (hu'':ClearAt J N p) (ιc:AA→+*ℂ)
    (D:Fibre e o n) (R:Reps A N r) (P:Split A r) (hr:r.Coprime N)
    (σ:ℕ→cutGroup χ) (hv:∀q∈tame d,Hits ιc o (2^(n+2)*r) (σ q) (twig π q))
    (j:Disk A n×(ZMod r)ˣ) :
    (1:ℤ) • Angle.raised ιc J m 1 o π R P D j=front m (tame d).toList (straight b) σ
      ((2:ℤ) • Angle.raised ιc M' m 1 o π R P D j):=by
  have hd':2∣N:=by rw [hNd];exact h2.trans (dvd_pow_self d (by decide : 2≠0))
  simp only [Angle.raised,one_smul]
  exact tracks S ho hχ hm hl hNd hb h2 hp hc hm' hc' hu' hu'' ιc (R.hN j.1.1)
    (nonZeroDivisors.ne_zero (R.rep j.1.1).property)
    (at_disk D _ P j.1.2 j.2) ((Wide.orbit (R.rep j.1.1) D j.1.2).slice P _)
    (covered_slice π P hr (D.cover π hd' (R.hN _) _) _) σ hv

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hinge
end
/-! # Pair both true arithmetic Frobenius elements before any limit

A change of sign in the clocks is realized by exterior conjugation.
No inverse Frobenius is used.  The same conjugation works for every
old prime, moving auxiliary prime and precision.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 260000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Tate Tate.Wire Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
local notation "K₂" => ℂ_[2]
open Velu UpperHalfPlane Filter QSeries ReciprocalSums.OnePlace
open ReciprocalSums.TateModule (J_matrix)
open QSeries.Quay QSeries.Jet ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.QuadraticOrders Facing NumberField

open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]


open ReciprocalSums.RayClassGroups PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open IsLocalRing Tate.Wire Angle
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2

variable {N K p q r h n d w:ℕ} [NeZero N] [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    {m δ ε:ℚ} {W:Type} [Field W] [NumberField W] [Algebra.IsQuadraticExtension ℤ (𝓞 W)]
    {X:WithEis W p N q} {J:Model} {π₀:(𝓞 W)→+*ZMod N}
    {χ:Quad ℚ} {ιc:AA→+*ℂ} {G:Geom m→+K₂}
    {z:ClassGroup (𝓞 W)→O} {b:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {P:Split (𝓞 W) r} {R':Reps (𝓞 W) N r}
    {L:(ZMod r)ˣ→*Digit h} {a:ClassGroup (𝓞 W)→I h}
    {ψ:cutGroup χ→*Digit h} {x:cutGroup χ}
    {u:Oˣ} {θ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
    {D:∀n,Fibre X.S.e X.o n} {s t:ℕ} {b₀:GI} {g₀:G₂}
    {v:ℕ→Unram.L} {Z:Points (m:K₂)→+K₂}
    {F:Sheet O} {c:I h→O} {hs:ReciprocalSums.DescentCohomology.LocalTwo.Splits χ}

variable {r₀:ℕ→ℕ} [∀i,Fact (r₀ i).Prime] {w₀:ℕ→ℕ} {U₀:Ultrafilter ℕ}
    {E₀:∀i,(((cutField χ).fixingSubgroup)→*Digit (height (r₀ i)))→Prop}
    {η:∀i,cutGroup χ→*Digit (height (r₀ i))} {c₀:∀i,I (height (r₀ i))→O}
    {Y₀:∀i,I (height (r₀ i))→Geom (m:k₂)} {W₀:ℕ→Sheet O}
open Solving
variable {J₀:Type} {sm:Sample K ε m} {c₀':Oˣ}

open ReciprocalSums.DescentCohomology.TameLift Hinge PrincipalTest
open scoped Pointwise
variable {S:Finset ℕ} {f g:cutGroup χ}
    {φ:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))}

theorem turn_clocks {k:ℕ} {c:GI} {v:(cutField χ).fixingSubgroup}
    {l:(cutField χ).fixingSubgroup→*Digit h}
    (hθ:Visible (cutGroup χ) S θ) (hl:ReciprocalSums.RayClassGroups.Signed k v l)
    (ha:∀(x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→l x=ψ y)
    (hc:c∉cutGroup χ) (hf:f.val=c*g.val*c⁻¹) (u:Oˣ) (n:ℕ) :
    trimAt u θ ψ n f= -trimAt u θ ψ n g:=by
  have h₁:=hθ.2.2.1 c hc g f hf
  let g':(cutField χ).fixingSubgroup:=⟨g.val,by rw [cut_fixing];exact g.property⟩
  let f':(cutField χ).fixingSubgroup:=⟨f.val,by rw [cut_fixing];exact f.property⟩
  have h₂:ψ f=(ψ g)⁻¹:=by
    rw [←ha f' f rfl,←ha g' g rfl]
    exact hl.2.2.2 c (by rwa [cut_fixing]) g' f' hf
  apply Prod.ext
  · change red (n+1) (u.val*(θ f).toAdd)= -red (n+1) (u.val*(θ g).toAdd)
    rw [h₁,←map_neg,←mul_neg] <;> rfl
  · change (ψ f).toAdd= -(ψ g).toAdd
    rw [h₂] <;> rfl

def AgainstAll (η:∀i,cutGroup χ→*Digit (height (r₀ i)))
    (φ:∀i,(cutField χ).fixingSubgroup→*Digit (height (r₀ i))) (U₀:Ultrafilter ℕ) : Prop :=
  ∀ᶠ i in U₀,(∃v,ReciprocalSums.RayClassGroups.Signed (r₀ i) v (φ i)) ∧
    ∀(x:(cutField χ).fixingSubgroup) (y:cutGroup χ),x.val=y.val→φ i x=η i y

theorem opposite_tooth
    (hh:Tendsto (fun i=>height (r₀ i)) U₀ atTop)
    (hk:∀ᶠ i in U₀,trimAt 1 θ (η i) n f= -trimAt 1 θ (η i) n g) :
    oldTooth θ η U₀ n f= -oldTooth θ η U₀ n g:=by
  apply Prod.ext
  · obtain ⟨i,hi⟩:=hk.exists
    have he:=congrArg Prod.fst hi
    change red (n+1) ((1:Oˣ).val*(θ f).toAdd)= -red (n+1) ((1:Oˣ).val*(θ g).toAdd) at he
    rw [Units.val_one,one_mul,one_mul] at he
    exact he
  · apply PadicInt.ext_of_toZModPow.mp
    intro k
    obtain ⟨i,⟨hi,hk'⟩,hf,hg⟩:=(((hk.and (hh.eventually (eventually_ge_atTop k))).and
      ((tameFigure_finite U₀ (fun i=>η i f) k).and
       (tameFigure_finite U₀ (fun i=>η i g) k)))).exists
    change red k (tameFigure U₀ (fun i=>η i f))=red k (-tameFigure U₀ (fun i=>η i g))
    have he:(η i f).toAdd= -(η i g).toAdd:=congrArg Prod.snd hi
    rw [map_neg,←hf hk',←hg hk',he,map_neg]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
