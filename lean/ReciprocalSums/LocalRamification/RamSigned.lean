import ReciprocalSums.LocalRamification.RamAmice
import ReciprocalSums.CMForms.CMValues
import ReciprocalSums.CMForms.CMRamified
import ReciprocalSums.CMForms.CMCuspDiff

/- RamHalfTurn -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
local notation "K₂" => ℂ_[2]
local notation "Δ" => ModularForm.discriminant
open PeriodPair

/-- Translate a marked characteristic-zero chart at a genuine half turn.
No choice of algebraic square root or sign of a period is involved. -/
private theorem disc_ratio {R M:PeriodPair} {a:ℂ} (h:WP.Cover R M 1 a)
    (hr:Delta R.lattice.toAddSubgroup≠0) (hm:Delta M.lattice.toAddSubgroup≠0) :
    let x:=Delta M.lattice.toAddSubgroup/Delta R.lattice.toAddSubgroup
    cusp R.lattice.toAddSubgroup=x/(x+16)^3 := by
  obtain ⟨b,m⟩ := WP.extend h.na h.ta
  have he := (WD.transfer h m hr hm).2
  have hz : WP.x R a b a=0 := by simp [WP.x]
  rw [hz] at he
  dsimp only
  rw [presented m hr,he]
  let y := WP.lam R a b
  have hy : y≠0 := m.nz
  change (16*y^2*(1-y)^2)/(16*(1-y+y^2))^3 =
    WD.kappa 0 y/(WD.kappa 0 y+16)^3
  have h1 : WD.kappa 0 y = 16*(1-y)^2/y := by
    simp only [WD.kappa,WD.A,WD.B,mul_zero,zero_pow (by decide : 2≠0),sub_zero,zero_add]
    ring
  have h2 : WD.kappa 0 y+16 = 16*(1-y+y^2)/y := by
    rw [h1];field_simp;ring
  rw [h2,h1]
  by_cases hd : 1-y+y^2=0
  · simp [hd]
  field_simp

private def scaledPair (w:ℂ) (z:ℍ) (hw:w≠0) : PeriodPair where
  ω₁:=w*z
  ω₂:=w
  indep:=by
    rw [linearIndependent_fin2]
    refine ⟨hw,fun r h=>?_⟩
    change r • w=w*(z:ℂ) at h
    rw [Complex.real_smul,mul_comm (r:ℂ)] at h
    exact z.im_pos.ne ((Complex.ofReal_im r).symm.trans
      (congrArg Complex.im (mul_left_cancel₀ hw h)))

private def scaledChart (w:ℂ) (z:ℍ) (hw:w≠0) :
    Chart (scaledPair w z hw).lattice.toAddSubgroup := by
  refine ⟨w,z,hw,fun t=>?_⟩
  change t∈(scaledPair w z hw).lattice ↔ _
  rw [PeriodPair.mem_lattice]
  apply exists_congr
  intro a
  apply exists_congr
  intro b
  rw [eq_comm]
  have h : (a:ℂ)*(scaledPair w z hw).ω₁+b*(scaledPair w z hw).ω₂=w*((a:ℂ)*z+b) := by
    change (a:ℂ)*(w*z)+b*w=_
    ring
  rw [h]

theorem analytic_screen {z v:ℍ} (hv:(v:ℂ)=2*z) :
    (jj z)⁻¹=screen (Δ v/Δ z) := by
  let L:=scaledPair 1 z one_ne_zero
  let M:=scaledPair (1/2) v (by norm_num)
  let c:=scaledChart 1 z one_ne_zero
  let d:=scaledChart (1/2) v (by norm_num)
  have hL : Delta L.lattice.toAddSubgroup=Δ z := by
    rw [Delta_chart c]
    change Δ z/(1:ℂ)^12=_
    simp
  have hM : Delta M.lattice.toAddSubgroup=4096*Δ v := by
    rw [Delta_chart d]
    change Δ v/(1/2:ℂ)^12=_
    ring
  have hh : WP.Cover L M 1 (L.ω₂/2) := by
    refine ⟨one_ne_zero,L.ω₂_div_two_notMem_lattice,?_,?_⟩
    · rw [add_halves];exact L.ω₂_mem_lattice
    intro t
    rw [one_mul]
    change t∈M.lattice.toAddSubgroup ↔
      t∈L.lattice.toAddSubgroup ∨ t-1/2∈L.lattice.toAddSubgroup
    rw [d.mem,c.mem,c.mem]
    change (∃a b:ℤ,t=1/2*(a*(v:ℂ)+b)) ↔
      (∃a b:ℤ,t=1*(a*(z:ℂ)+b)) ∨ (∃a b:ℤ,t-1/2=1*(a*(z:ℂ)+b))
    rw [hv]
    constructor
    · rintro ⟨a,b,rfl⟩
      rcases Int.even_or_odd b with ⟨t,rfl⟩|⟨t,rfl⟩
      · left; exact ⟨a,t,by push_cast;ring⟩
      right;exact ⟨a,t,by push_cast;ring⟩
    rintro (⟨a,b,rfl⟩|⟨a,b,he⟩)
    · exact ⟨a,2*b,by push_cast;ring⟩
    exact ⟨a,2*b+1,by rw [sub_eq_iff_eq_add.mp he];push_cast;ring⟩
  have h := disc_ratio hh (by rw [hL];exact ModularForm.discriminant_ne_zero _)
    (by rw [hM];exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero _))
  dsimp only at h
  rw [Return.chart c,hM,hL,mul_div_assoc] at h
  change Δ z/(ModularForm.E₄ z)^3=(4096*(Δ v/Δ z))/(4096*(Δ v/Δ z)+16)^3 at h
  rw [jj,inv_div,h]
  have he (s:ℂ) : 4096*s/(4096*s+16)^3=screen s := by
    rw [show 4096*s+16=16*(1+256*s) by ring,mul_pow,screen]
    rw [show (16:ℂ)^3=4096 by norm_num,mul_div_mul_left _ _ (by norm_num : (4096:ℂ)≠0)]
  exact he _

theorem half_screen {z u v:ℍ} (hu:(u:ℂ)=2*z) (hv:(v:ℂ)=2*u) :
    (jj (halfTurn z))⁻¹=screen (-(Δ v/Δ u)/(Δ u/Δ z)) := by
  have h : Δ (A₂ (halfTurn z))=Δ u := by
    have hm : (A₂ (halfTurn z):ℂ)=(u:ℂ)+1 := by
      change 2*((z:ℂ)+1/2)=(u:ℂ)+1
      rw [hu];ring
    exact plus_one hm
  rw [analytic_screen (show (A₂ (halfTurn z):ℂ)=2*(halfTurn z:ℂ) from rfl),h]
  apply congrArg screen
  have he:=Tate.disc (w:=halfTurn z) (z:=z) rfl hu hv
  have h₁:=ModularForm.discriminant_ne_zero z
  have h₂:=ModularForm.discriminant_ne_zero u
  have h₃:=ModularForm.discriminant_ne_zero (halfTurn z)
  field_simp
  linear_combination he


variable {A:Type} [CommRing A] {N p j n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A} {z:ℍ} {y w:A}

private theorem delta_runs (hr:Runs L y w) (hw:o.i w≠0)
    (hz:o.i y=o.i w*(z:ℂ)) :
    Delta (L.map o.i.toAddMonoidHom)=Δ z/(o.i w)^12 := by
  let c : Chart (L.map o.i.toAddMonoidHom) := by
    refine ⟨o.i w,z,hw,fun t=>⟨?_,?_⟩⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨i,j,rfl⟩:=(hr b).mp hb
      refine ⟨i,j,?_⟩
      change o.i _=_
      rw [map_add,map_mul,map_mul,map_intCast,map_intCast,hz];ring
    rintro ⟨i,j,rfl⟩
    refine ⟨(i:A)*y+(j:A)*w,(hr _).mpr ⟨i,j,rfl⟩,?_⟩
    change o.i _=_
    rw [map_add,map_mul,map_mul,map_intCast,map_intCast,hz];ring
  exact Delta_chart c

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]

private theorem delta_up (S:DyadicAt p π) (hd:2∣N) (h:OddSpan L) (u:ℤ_[2]ˣ)
    (hy:IsUnit (π y)) (hw:π w=0) (hr:Runs (layer o S.e L u n) y w)
    (hi:o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    {v:ℍ} (hv:(v:ℂ)=(2:ℂ)^j*z) (hD:2^j∣N) (hle:j≤n) :
    Dcut o L (Cross o S.e u) (n-j)=(Δ v/(o.i w)^12)*((2:ℂ)^j)^12 := by
  have hy' : IsUnit (Head.part π hD y) := hy.map (ZMod.castHom hD (ZMod (2^j)))
  have hw' : Head.part π hD w=0 := by rw [Head.part,RingHom.comp_apply,hw,map_zero]
  have hz' : o.i ((↑(2^j:ℕ):A)*y)=o.i w*(v:ℂ) := by
    rw [map_mul,map_natCast,Nat.cast_pow,Nat.cast_ofNat,hv,hz];ring
  have he := delta_runs (hr.at_level hy' hw') hi hz'
  have hs:=scaled_edge o S hd u h (show Odd 1 by decide)
    (show 2^j*1∣N by simpa using hD) (one_dvd N) hle
  have hl : _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π (one_dvd N)) L=L := by
    ext a
    change (a∈L ∧ Head.part π (one_dvd N) a=0) ↔ _
    exact and_iff_left (Subsingleton.elim _ _)
  have ht (d:ℕ) (hd':d∣N) (h':d=2^j) :
      _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') (cut L (Cross o S.e u) n) =
      _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hD) (cut L (Cross o S.e u) n) := by
    subst d
    rfl
  rw [ht _ _ (mul_one _),hl] at hs
  unfold layer at he
  rw [hs] at he
  unfold Dcut
  rw [←Delta_homogeneous ((2:ℂ)^j) (pow_ne_zero _ (by norm_num)) _,he]

theorem pair_seeds (S:DyadicAt p π) (h4:4∣N) (h:OddSpan L) (u:ℤ_[2]ˣ)
    (hy:IsUnit (π y)) (hw:π w=0) (hr:Runs (layer o S.e L u (n+2)) y w)
    (hi:o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) :
    (jj z)⁻¹=screen (Seed o L S.e u (n+2)) ∧
    (jj (halfTurn z))⁻¹=
       screen (-(Seed o L S.e u (n+1))/Seed o L S.e u (n+2)) := by
  have hd : 2∣N := dvd_trans (by decide : 2∣4) h4
  let z₂:=A₂ z
  let z₄:=A₂ z₂
  have hz₂ : (z₂:ℂ)=2*z:=rfl
  have hz₄ : (z₄:ℂ)=2*z₂:=rfl
  have a : Dcut o L (Cross o S.e u) (n+2)=Δ z/(o.i w)^12 := delta_runs hr hi hz
  have b : Dcut o L (Cross o S.e u) (n+1)=
      (Δ z₂/(o.i w)^12)*((2:ℂ)^1)^12 :=
    delta_up S hd h u hy hw hr hi hz (j:=1) (v:=z₂) (by rw [pow_one];exact hz₂)
      (by simpa using hd) (by omega)
  have c : Dcut o L (Cross o S.e u) n=
      (Δ z₄/(o.i w)^12)*((2:ℂ)^2)^12 :=
    delta_up S hd h u hy hw hr hi hz (j:=2) (v:=z₄) (by rw [hz₄,hz₂];ring) h4 (by omega)
  have h₁:=ModularForm.discriminant_ne_zero z
  have h₂:=ModularForm.discriminant_ne_zero z₂
  have p₁ : Seed o L S.e u (n+2)=Δ z₂/Δ z := by
    rw [Seed,Jcut,b,a]
    field_simp; ring
  have p₂ : Seed o L S.e u (n+1)=Δ z₄/Δ z₂ := by
    rw [Seed,Jcut,c,b]
    field_simp; ring
  rw [p₁,p₂]
  exact ⟨analytic_screen hz₂,half_screen hz₂ hz₄⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
end

/- RamReflected -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
local notation "K₂" => ℂ_[2]
local notation "Δ" => ModularForm.discriminant
open PeriodPair


open IsUltrametricDist
open scoped Pointwise
private theorem other_side {a b d:K₂}
    (ha:a^2=d*(1+(48+4096*d)*a)) (hb:b^2=d*(1+(48+4096*d)*b))
    (hn:a≠b) : b=(-d)/a := by
  have h : (a*b+d)*(a-b)=0 := by linear_combination b*ha - a*hb
  have ha₀ : a≠0 := by
    intro hf
    rw [hf,zero_pow (by decide : 2≠0),mul_zero,add_zero,mul_one] at ha
    rw [←ha,zero_mul] at hb
    exact hn (hf.trans (eq_zero_of_pow_eq_zero hb).symm)
  rw [eq_div_iff ha₀,mul_comm b]
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn))

private theorem conjugate_view {P:ℕ→Polynomial (ℤ→K₂)} {c t:ℤ→K₂} {x η:ℕ→K₂}
    (ht:Train c t P) (hu:∀i,‖t i‖=1) (h:Arc P x η) (n:ℕ) :
    view P (-(↑(n+1):ℤ)) (-η (n+1)-1)=(-x n)/x (n+1) := by
  let z:=η (n+1)
  let i:= -(↑(n+1):ℤ)
  have hz:z^2=η n:=h.up n
  have hv:‖z-1‖<1:=h.close _
  have hm:‖-z-1‖<1 := by
    apply close_root (n:=n+1)
    rw [pow_succ',pow_mul,neg_sq,hz,h.pow]
  have hi:i+1= -(n:ℤ):= by unfold i;push_cast;ring
  have he {y:K₂} (hy:‖y-1‖<1) (hs:y^2=η n) :
      view P i (y-1)^2=x n*(1+(48+4096*x n)*view P i (y-1)) := by
    have hr:=ht.equation i hy
    dsimp only at hr
    rw [show 2*(y-1)+(y-1)^2 =η n-1 by rw [←hs];ring,hi,←h.formula] at hr
    exact hr
  rw [h.formula (n+1)]
  apply other_side (he hv hz) (he hm (by rw [neg_sq,hz]))
  intro eq
  have hn:=ht.norm hu i hv hm
  rw [eq,sub_self,norm_zero,eq_comm,norm_eq_zero] at hn
  have hzero:z=0:=by linear_combination hn/2
  exact (h.primitive (n+1)).ne_zero (by positivity) hzero

variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {χ:Quad ℚ}
    {γ γ':cutGroup χ} {s s':ℤ_[2]ˣ} {n:ℕ}

theorem relative_rotor (hg:Rotor ρ s γ) (hg':Rotor ρ s' γ') :
    Rotor ρ (s⁻¹*s') (γ⁻¹*γ') := by
  have ha:Inertia ρ (γ⁻¹*γ').val := by
    intro b
    have hv:=hg.1 ((γ⁻¹*γ').val • b)
    rw [←mul_smul] at hv
    change ρ ((γ.val*(γ.val⁻¹*γ'.val)) • b)=_ at hv
    rw [mul_inv_cancel_left] at hv
    exact hv.symm.trans (hg'.1 b)
  let Q:=RingHom.ker ρ
  have hc:CharP (ZI ⧸ Q) 2:=by
    refine ⟨fun i=>?_⟩
    rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    change ρ (i:ZI)=0 ↔ _
    rw [map_natCast,CharP.cast_eq_zero_iff k 2]
  refine ⟨ha,⟨Q,RingHom.ker_isPrime ρ,hc,fun b=>Ideal.Quotient.eq.mpr ?_⟩,?_⟩
  · change ρ ((γ⁻¹*γ').val • b-b)=0
    rw [map_sub,ha b,sub_self]
  change cyc (γ.val⁻¹*γ'.val)=_
  rw [map_mul,map_inv,hg.2.2,hg'.2.2]

private theorem flip_val (hf:redU (n+2) s=flip n) :
    (red (n+2) s.val).val=1+2^(n+1) := by
  have h:red (n+2) s.val=((1+2^(n+1):ℕ):R n) := by
    change (↑(redU (n+2) s):R n)=_
    rw [hf]
    change red (n+2) (1+2^(n+1))=_
    rw [map_add,map_pow,map_one,map_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  rw [h,ZMod.val_natCast_of_lt]
  have he:1<(2:ℕ)^(n+1):=one_lt_pow₀ (by decide) (by omega)
  rw [pow_succ 2 (n+1)]
  omega

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {N p:ℕ} [Fact p.Prime] {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A} {z:ℍ} {y w:A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ}

theorem flip_first [NeZero N] (S:DyadicAt p π)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (h4:4∣N) (hm:p%8=7) (h:OddSpan L) (u:ℤ_[2]ˣ)
    (hy:IsUnit (π y)) (hw:π w=0) (hr:Runs (layer o S.e L u (n+2)) y w)
    (hi:o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (hg:Rotor ρ s γ) (hf:redU (n+2) s=flip n)
    {a:AA} (ha:ιc a=jj z) : ιc (γ.val a)=jj (halfTurn z) := by
  obtain ⟨h₁,h₂⟩:=pair_seeds S h4 h u hy hw hr hi hz
  have hd : 2∣N:=dvd_trans (by decide:2∣4) h4
  obtain ⟨P,c,t,_,_,ht,hP,hη⟩:=ordinary_arc S o hd hm h σ hσ
  obtain ⟨η,haη⟩:=hη u
  have hev : (σ.comp ιc) a⁻¹=screen (view P (-(↑(n+2):ℤ)) (η (n+2)-1)) := by
    rw [RingHom.comp_apply,map_inv₀,ha,h₁,screen_map,haη.formula]
  have hrot:=rotate_screen hg (e:=σ.comp ιc) he hP _ (haη.pow (n+2)) hev
  rw [flip_val hf,pow_add,pow_one,haη.minus,mul_neg_one,conjugate_view hP ht haη (n+1)] at hrot
  rw [←inv_inj,←map_inv₀,←map_inv₀,h₂,←σ.injective.eq_iff]
  rw [screen_map,map_div₀,map_neg]
  exact hrot

private theorem flip_reduces (hf:redU (n+2) s=flip n) {d:ℕ} (hd:d≤n+1) :
    red d s.val=red d (1:ℤ_[2]) := by
  rw [←red_compat (show d≤n+2 by omega) s.val]
  have he : red (n+2) s.val=1+2^(n+1) := by
    change (↑(redU (n+2) s):R n)=_
    rw [hf];change red (n+2) (1+2^(n+1))=_
    rw [map_add,map_pow,map_one,map_ofNat]
  have hv : (2:ZMod (2^d))^(n+1)=0 := by
    have h₀ : (↑((2:ℕ)^(n+1)):ZMod (2^d))=0 := (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ hd)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h₀
  rw [he,map_add,map_one,map_pow,map_ofNat,hv,add_zero,map_one]

theorem flip_second [NeZero N] (S:DyadicAt p π) (o:Oriented A f)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hd:2∣N) (hm:p%8=7) (h:OddSpan L) (u:ℤ_[2]ˣ) (hn:admissible N (n+2))
    (hg:Rotor ρ s γ) (hf:redU (n+2) s=flip n)
    {a:AA} (ha:ιc a=invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π (layer o S.e L u (n+2)))) : γ.val a=a := by
  obtain ⟨j,d,ho,hN⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hD:2^j*d∣N:=dvd_of_eq hN.symm
  have hj:j<n+2:=(hn.resolve_left (by omega)) j (dvd_trans (dvd_mul_right _ _) hD)
  have hj':0<j:= by
    by_contra! h'
    have ht:j=0:=by omega
    rw [ht,pow_zero,one_mul] at hN
    obtain ⟨b,hb⟩:=ho
    omega
  have hd':d∣N:=dvd_trans (dvd_mul_left _ _) hD
  let T:=cut (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') L) (Cross o S.e u) (n+2-j)
  have heq : _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π (layer o S.e L u (n+2))=_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hD) (layer o S.e L u (n+2)) := by
    subst N
    have hi:ZMod.castHom hD (ZMod (2^j*d))=RingHom.id _:=Subsingleton.elim _ _
    rw [Head.part,hi,RingHom.id_comp]
  have hi:ιc a=invJ o T := by
    rw [ha,heq,invJ,layer,scaled_edge o S hd u h ho hD hd' hj.le,
      cusp_scale _ (pow_ne_zero _ (by norm_num))]
    rfl
  have hr:coordJ ιc o T=a:=by
    rw [coordJ,←hi]
    exact Function.leftInverse_invFun ιc.injective _
  have hr₁:Rotor ρ 1 (1:cutGroup χ) := by
    have h₁:=relative_rotor hg hg
    simpa only [inv_mul_cancel] using h₁
  have hval := (Rotor.same_j_iff S o hσ he hd hm
    (odd_level (π:=Head.part π hd') h ho) u (show 0<n+2-j by omega)
    hg hr₁ (show ιc (coordJ ιc o T)=invJ o T by rw [hr,hi])).mpr
    (flip_reduces hf (by omega))
  change γ.val (coordJ ιc o T)=coordJ ιc o T at hval
  rwa [hr] at hval

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
end

/- ReciprocalSums.LocalRamification.RamSigned -/
set_option maxHeartbeats 1800000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders
open ReciprocalSums.Frobenius ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
open Tube Tube.WireLog WeierstrassCurve ReciprocalSums.EllipticCurves.TateImage
variable {A:Type} [CommRing A] {N p n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}
    {m δ:ℚ} {M:Model} {z:ℍ} {Ξ:ℂ→+Points (m:ℂ)} {c:ℂ}
    {g:ℤ_[2]ˣ→cutGroup χ} {τ:ℤ_[2]ˣ→(ℂ→+*K₂)}
variable {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k}
    {γ γ':cutGroup χ} {s s':ℤ_[2]ˣ} {y w:A}

private theorem flip_analytic {hN:1<N} {P:PairClass}
    (hm:m≠0) (hl:m≠1) (hd:2∣N) (h:Param M m hN 0 Ξ c)
    (ha:AlgebraicAt ιc P) (hj:dualJ P=bothJ hN z) (hs:Landing.chart M N z 2≠0)
    (hv:(ιc.comp γ.val.toRingHom) ∘ liftJ ιc P=bothJ hN (halfTurn z)) :
    act m γ.val (AxisPair.read ιc M m P) = -AxisPair.read ιc M m P := by
  obtain ⟨hgood,hr⟩:=read_at hm hl h ha hj hs
  let μ:=ιc.comp γ.val.toRingHom
  have he:μ ∘ coords M (liftJ ιc P) = coords M (bothJ hN (halfTurn z)):=by
    rw [coords_map];exact congrArg (coords M) hv
  have hμ : μ (ι ℚ m)=(m:ℂ):=map_ratCast μ m
  obtain ⟨ha₁,ha₂⟩:=project_map μ hμ hgood
  rw [he] at ha₁ ha₂
  have hmap (X:Geom m) : plain ιc m (act m γ.val X)=onPoints μ hμ X := by
    cases X <;> rfl
  apply (show Function.Injective (plain ιc m) from
    onPoints_injective ιc (show ιc (ι ℚ m)=(m:ℂ) from map_ratCast ιc m))
  rw [hmap,map_neg,hr,AxisPair.read,←ha₂,(h _).2 ha₁]
  change Ξ (c*eichlerDisk m N 0 (qt (halfTurn z)))= -Ξ (c*eichlerDisk m N 0 (qt z))
  rw [qt_halfTurn,odd_eichler m hd,mul_neg,map_neg]

private theorem second_period [NeZero N] (hN:1<N) (hd:2∣N)
    (hy:IsUnit (π y)) (hw:π w=0) (hr:Runs L y w)
    (hi:o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) :
    invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π L)=jj (otherZ hN (halfTurn z)) := by
  obtain ⟨a,ha⟩:=hd
  have hy' := ((hr.at_level hy hw).swap.shear (a:ℤ)).swap
  apply Shape.j
  apply hy'.shape hi
  change o.i ((N:A)*y+((a:ℤ):A)*w)=o.i w*((N:ℂ)*((z:ℂ)+1/2))
  rw [map_add,map_mul,map_natCast,map_mul,map_intCast,hz]
  rw [show (N:ℂ)=2*a by exact_mod_cast ha]
  push_cast;ring

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A]

/-- True signed action on the actual CM point, including arbitrary odd-index
auxiliary lattices. The base turn may be either representative of a sign pair. -/
theorem half_action (S:DyadicAt p π) (hr:Reverse o π π')
    (hN:1<N) (h4:4∣N) (hm:m≠0) (hl:m≠1) (h:Param M m hN 0 Ξ c)
    (hs:AwayXYZ M N p) (h7:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hL:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N (n+2))
    (hg:Rotor ρ s γ) (hf:redU (n+2) s=flip n) :
    act m γ.val (track o S.e π π' L ιc M m u (n+2))=
      -track o S.e π π' L ιc M m u (n+2) := by
  have hd:2∣N:=dvd_trans (by decide:2∣4) h4
  let B:=layer o S.e L u (n+2)
  have hb:Wide B:=wide_layer hL _ _
  have hc' : covered π B := by
    have hh:=pushed_cover S hr hd hL hc u hn
    rw [marker,ite_eq_right (by omega:n+2≠0)] at hh
    exact hh
  obtain ⟨y,w,z,hy,hw,hnw,hw',hz⟩:=hb.basis o hN hc'
  have h₀:Shape o B z:=hnw.shape hw' hz
  have h₁:Shape o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B) (otherZ hN z) := by
    apply (hnw.at_level hy hw).shape hw'
    change o.i ((N:A)*y)=o.i w*((N:ℂ)*z)
    rw [map_mul,map_natCast,hz];ring
  have hj : dualJ (point π o B)=bothJ hN z := by
    change ![invJ o B,invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B)]=_
    rw [show invJ o B=jj z from h₀.j,show invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B)=jj (otherZ hN z) from h₁.j]
    rfl
  have ha:ιc ∘ liftJ ιc (point π o B)=dualJ (point π o B) :=
    algebraic_track S o ιc h7 hχ hb π
  have hv₀:ιc (liftJ ιc (point π o B) 0)=jj z := congrFun (ha.trans hj) 0
  have hv₁:ιc (liftJ ιc (point π o B) 1)=invJ o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level π B) := congrFun ha 1
  rw [track,marker,ite_eq_right (by omega:n+2≠0)]
  apply flip_analytic hm hl hd h ha hj (hs hb h₀).2.2.1
  funext i
  fin_cases i
  · exact flip_first S hσ he h4 h7 hL u hy hw hnw hw' hz hg hf hv₀
  change ιc (γ.val (liftJ ιc (point π o B) 1))=jj (otherZ hN (halfTurn z))
  rw [flip_second S o hσ he hd h7 hL u hn hg hf hv₁,hv₁]
  exact second_period hN hd hy hw hnw hw' hz

theorem flip_track (S:DyadicAt p π) (hr:Reverse o π π')
    (hN:1<N) (h4:4∣N) (hm:m≠0) (hl:m≠1) (h:Param M m hN 0 Ξ c)
    (hs:AwayXYZ M N p) (h7:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    (hL:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N (n+2))
    (hg:Rotor ρ s γ) (hg':Rotor ρ s' γ')
    (hf:redU (n+2) s'=flip n*redU (n+2) s) :
    act m γ'.val (track o S.e π π' L ιc M m u (n+2))=
      -act m γ.val (track o S.e π π' L ιc M m u (n+2)) := by
  have hv:redU (n+2) (s⁻¹*s')=flip n := by
    rw [mul_comm,map_mul,map_inv,hf,mul_assoc,mul_inv_cancel,mul_one]
  have ht:=half_action S hr hN h4 hm hl h hs h7 hχ hσ he hL hc u hn (relative_rotor hg hg') hv
  have h' := congrArg (act m γ.val) ht
  rw [←act_mul,act_neg] at h'
  have heq:γ.val*(γ⁻¹*γ').val=γ'.val:=mul_inv_cancel_left _ _
  rwa [heq] at h'

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
end
