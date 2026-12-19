import ReciprocalSums.ModularForms.CrossHFront
import ReciprocalSums.ModularForms.CrossHCycle
import ReciprocalSums.LevelStructures.CrossKClear
import ReciprocalSums.PrimeSelection.CrossPHecke
import ReciprocalSums.LocalEstimates.Tracks

/-! Track the actual q-disk at d and d² on the very same period frame. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center (cutGroup cutField)
open ReciprocalSums.EllipticCurves.Center.Receiver
open CM CM.Tate CM.Tate.Wire CM.Return CM.Dyadic
open CM.Return.Landing (Model)
open CM.AxisPair (Fans)
open CM.AxisPair.Pulse (centralProduct mixedProduct FiniteSheet)
open CM.AxisPair.Facing
open ReciprocalSums.Selmer (Quad Γ Cuts)
open ReciprocalSums.Frobenius (AA AbsoluteFrob GI)
open ReciprocalSums.TateModule (Axes)
open ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct
open Filter CM.QSeries CM.QSeries.Quay CM.QSeries.Jet ReciprocalSums.OnePlace
open ReciprocalSums.QuadraticOrders NumberField
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Ink ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.RayClassGroups (Signed)
open CM.AxisPair.Angle (address)
open CM.AxisPair.Integral (pile pile_equivariant pile_sum)
open CM.AxisPair.Hilbert (ClearAt)
open CM.AxisPair.Pulse (Dialed)
open IsLocalRing PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology
open ReciprocalSums.Frobenius (ZI)
namespace Hinge
local notation "K₂" => ℂ_[2]
local notation "O" => ℤ_[2]
local notation "k₂" => ℚ_[2]
local notation "G₂" => Γ ℚ_[2]
local notation "A₂" => PadicAlgCl 2
open UpperHalfPlane
open CM.AxisPair (Runs twig branch_cons)
open CM.AxisPair.PrincipalTest
open CM.AxisPair.Hilbert (Wide shaped_pair)
open CM.AxisPair.Hinge (straight OpenAt shared pressed_real floor_wide stretch_arg pressed
  twig_ne tame_width covered_slice at_disk scaledOdd)
open ReciprocalSums.CrossPrime.Triad.Pulse (front turnAt)
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A]
    {p N n k q d r:ℕ} [NeZero N] {f:Form p N} {o:Oriented A f}
    {π:A→+*ZMod N} {e:A→+*ℤ_[2]} {I:Ideal A} {H:AddSubgroup A}
    {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ} {α β:ℚ} {M:Model}
    {y w:A} {s:List ℕ} {z:ℍ} {D₀:ComplexFrame α β} {c:ℂ} {b:ℕ→ℤ}

theorem plate [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ha:α≠0) (hb₀:β≠0) (hab:α≠β) {hd:1<d} (hp:D₀.Param M hd b c)
    (hc:OpenAt M d p) (ιc:AA→+*ℂ)
    (hi:Clean I N) (hh:H≤I.toAddSubgroup) (hu:Wide H)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hs:d*s.prod∣N) :
    Triad.plain ιc α β (Triad.read ιc M α β (pressed o π I H d s))=
      D₀.periodMap (c*Series.eichlerDisk (E α β) d b (qt z^s.prod)):=by
  have he:=shared hi hh h hy hw hw' hz hd hs
    (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hs) (NeZero.pos N))
  have h₀:=D₀.read_at ha hb₀ hab hp (pressed_real S ho hχ o ιc hi hh hu hs) he.2
    (hc (floor_wide π hi hh hu (dvd_of_mul_left_dvd hs)) he.1)
  rw [h₀.2]
  change D₀.periodMap (c*Series.eichlerDisk (E α β) d b (qt _))=_
  rw [stretch_arg]

theorem straight_push {l:List ℕ} (σ:ℕ→cutGroup χ) (g:cutGroup χ) (q:ℕ) (Y:Geom α β) :
    move α β g (front α β (q::l) (straight b) σ Y)=
      q • move α β g (front α β l (straight b) σ Y)-
      b q • move α β (g*(σ q)) (front α β l (straight b) σ Y):=by
  change move α β g (turnAt α β (straight b q) (σ q) (front α β l (straight b) σ Y))=_
  simp only [turnAt,straight,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply,AddMonoidHom.id_apply,zero_smul,add_zero,
    map_sub,map_zsmul,map_nsmul,Nat.cast_smul_eq_nsmul]
  rw [move_mul]
  change q • move α β g (front α β l (straight b) σ Y) -
    move α β g (b q • move α β (σ q) (front α β l (straight b) σ Y)) = _
  rw [map_zsmul]

theorem sweep (σ:ℕ→cutGroup χ) (Y:Geom α β) (t:ℂ) (ht:‖t‖<1)
    (hb:Allow d b) (h2:2∣d)
    (hY:∀ (s:List ℕ),d*s.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      Triad.plain ιc α β (move α β g Y)=D₀.periodMap (c*Series.eichlerDisk (E α β) d (trim b [2]) (t^s.prod)))
    (l:List ℕ) (hv:∀q∈l,Hits ιc o k (σ q) (twig π q)) :
    ∀(s:List ℕ),d*s.prod*l.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      Triad.plain ιc α β (move α β g (front α β l (straight b) σ ((2:ℤ) • Y)))=
      pointChange (fun s=>D₀.periodMap (c*Series.eichlerDisk (E α β) d b s)) b l (t^s.prod):=by
  induction l with
  | nil=>
    intro s hs g hg
    rw [List.prod_nil,mul_one] at hs
    have hp:0<s.prod:=Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hs) (NeZero.pos N)
    have ht':‖t^s.prod‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) ht hp.ne'
    change Triad.plain ιc α β (move α β g ((2:ℤ) • Y))=_
    rw [map_zsmul,map_zsmul,hY s hs g hg,pointChange,←map_sub,←mul_sub,
      Series.disk_twist (E α β) hb h2 ht',←map_zsmul,zsmul_eq_mul]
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
    rw [straight_push,map_sub,map_nsmul,map_zsmul (Triad.plain ιc α β),h s h₁ g hg,h (q::s) h₂ (g*σ q) hq,
      pointChange,List.prod_cons,mul_comm q s.prod,pow_mul]

theorem word_moved (hi:I≠0) (hh:Full k I H)
    (hg:Hits ιc o k g (AxisPair.branch π s)) (M:Model) (d:ℕ) :
    move α β g (Triad.read ιc M α β (pressed o π I H d []))=
      Triad.read ιc M α β (pressed o π I H d s):=by
  have hid:reduce 1 I H=H:=by unfold CM.AxisPair.PrincipalTest.reduce;rw [one_mul,inf_eq_left.mpr hh.1]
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
    (ha:α≠0) (hb₀:β≠0) (hab:α≠β) {hd:1<d} (hp:D₀.Param M hd (trim b [2]) c)
    (hc:OpenAt M d p) (ιc:AA→+*ℂ) (hb:Allow d b) (h2:2∣d)
    (hi:Clean I N) (hi':I≠0) (hh:Full k I H) (hu:Wide H)
    (h:Runs H y w) (hy:IsUnit (π y)) (hw:π w=0) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hs:d*(tame d).toList.prod∣N) (σ:ℕ→cutGroup χ)
    (hv:∀q∈tame d,Hits ιc o k (σ q) (twig π q)) :
    Triad.plain ιc α β (front α β (tame d).toList (straight b) σ
      ((2:ℤ) • Triad.read ιc M α β (pressed o π I H d [])))=
    D₀.periodMap ((2*((tame d).toList.prod:ℂ)*c)*Series.eichlerDisk (E α β) d 0 (qt z)):=by
  let Y:=Triad.read ιc M α β (pressed o π I H d [])
  have hY:∀ (s:List ℕ),d*s.prod∣N→∀g:cutGroup χ,
      Hits ιc o k g (AxisPair.branch π s)→
      Triad.plain ιc α β (move α β g Y)=D₀.periodMap (c*Series.eichlerDisk (E α β) d (trim b [2]) (qt z^s.prod)):=by
    intro s hs g hg
    dsimp only [Y]
    rw [word_moved hi' hh hg]
    exact plate S ho hχ ha hb₀ hab hp hc ιc hi hh.1 hu h hy hw hw' hz hs
  have h0:Hits ιc o k (1:cutGroup χ) (AxisPair.branch π []):=by
    rw [show AxisPair.branch π []=1 by simp [AxisPair.branch]]
    exact hits_one
  have ht:=qt_small z.im_pos
  have H₀:=sweep (D₀:=D₀) σ Y (qt z) ht hb h2 hY (tame d).toList
    (fun q hq=>hv q (Finset.mem_toList.mp hq)) [] (by simpa using hs) 1 h0
  rw [List.prod_nil,pow_one,Series.point_depleted D₀.periodMap c (E α β) hb (by omega) h2 ht] at H₀
  simpa only [move_one] using H₀

variable {J M':Model} {hN:1<N} {hd:1<d}

theorem tracks (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ha:α≠0) (hb₀:β≠0) (hab:α≠β) (hNd:N=d^2) (hb:Allow d b) (h2:2∣d)
    (hp:D₀.Param M hd (trim b [2]) c) (hc:OpenAt M d p)
    (hm':D₀.Param M' hN (trim b [2]) c) (hc':ClearAt M' N p)
    (hu':D₀.Param J hN 0 (scaledOdd d c)) (hu'':ClearAt J N p) (ιc:AA→+*ℂ)
    (hi:Clean I N) (hi':I≠0) (hh:Full k I H) (hu:Wide H) (hcov:covered π H)
    (σ:ℕ→cutGroup χ) (hv:∀q∈tame d,Hits ιc o k (σ q) (twig π q)) :
    Triad.read ιc J α β (point π o H)=front α β (tame d).toList (straight b) σ
      ((2:ℤ) • Triad.read ιc M' α β (point π o H)):=by
  have hinj:Function.Injective (Triad.plain ιc α β):=
    plain_injective ιc α β
  obtain ⟨y,w,z,hy,hw,h,hwo,hz⟩:=hu.basis o hN hcov
  have hshape:=shaped_pair hN h hy hw hwo hz
  have hs:d*(tame d).toList.prod∣N:=by rw [hNd];exact tame_width d
  have hL:Triad.read ιc M' α β (point π o H)=Triad.read ιc M α β (pressed o π I H d []):=by
    apply hinj
    have hd₀:d*([]:List ℕ).prod∣N:=by
      rw [List.prod_nil,mul_one,hNd]
      exact dvd_pow_self _ (by decide : 2≠0)
    rw [Hilbert.read_shape S ho hχ ha hb₀ hab hm' hc' ιc hu hshape,
      plate S ho hχ ha hb₀ hab hp hc ιc hi hh.1 hu h hy hw hwo hz hd₀,List.prod_nil,pow_one]
    unfold Series.eichler
    rw [hNd,Series.square_disk]
    rfl
  rw [hL]
  apply hinj
  rw [Hilbert.read_shape S ho hχ ha hb₀ hab hu' hu'' ιc hu hshape,
    translate_all S ho hχ ha hb₀ hab hp hc ιc hb h2 hi hi' hh hu h hy hw hwo hz hs σ hv]
  unfold Series.eichler
  rw [hNd,Series.square_disk]
  rfl

variable [Fact r.Prime]

theorem deep_tracks (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ha:α≠0) (hb₀:β≠0) (hab:α≠β) (hNd:N=d^2) (hb:Allow d b) (h2:2∣d)
    (hp:D₀.Param M hd (trim b [2]) c) (hc:OpenAt M d p)
    (hm':D₀.Param M' hN (trim b [2]) c) (hc':ClearAt M' N p)
    (hu':D₀.Param J hN 0 (scaledOdd d c)) (hu'':ClearAt J N p) (ιc:AA→+*ℂ)
    (D:Fibre e o n) (R:Reps A N r) (P:Split A r) (hr:r.Coprime N)
    (σ:ℕ→cutGroup χ) (hv:∀q∈tame d,Hits ιc o (2^(n+2)*r) (σ q) (twig π q))
    (j:CM.Disk A n×(ZMod r)ˣ) :
    (1:ℤ) • Angle.raised ιc J α β 1 o π R P D j=front α β (tame d).toList (straight b) σ
      ((2:ℤ) • Angle.raised ιc M' α β 1 o π R P D j):=by
  have hd':2∣N:=by rw [hNd];exact h2.trans (dvd_pow_self d (by decide : 2≠0))
  simp only [Angle.raised,one_smul]
  exact tracks S ho hχ ha hb₀ hab hNd hb h2 hp hc hm' hc' hu' hu'' ιc (R.hN j.1.1)
    (nonZeroDivisors.ne_zero (R.rep j.1.1).property)
    (at_disk D _ P j.1.2 j.2) ((Wide.orbit (R.rep j.1.1) D j.1.2).slice P _)
    (covered_slice π P hr (D.cover π hd' (R.hN _) _) _) σ hv

end Hinge
end ReciprocalSums.CrossPrime.Triad

end
