import ReciprocalSums.LocalRamification.RamAnchor
import ReciprocalSums.Descent.SplitPrimes.Shape
/-! Dividing the crossed lattice by the *same* 2^j in both coordinates.
The odd additive subgroup can contain arbitrary auxiliary prime conditions. -/
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders IsUltrametricDist
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
variable {A:Type} [CommRing A] {N p d j n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}


private theorem saturated (h:OddSpan L) (j:ℕ) (x:A) :
    ((2:A)^j*x∈L) ↔ x∈L := by
  obtain ⟨m,hm,hL⟩:=h
  have he:=Nat.gcd_eq_gcd_ab m (2^j)
  rw [((Nat.coprime_two_right.mpr hm).pow_right j).gcd_eq_one] at he
  have hi:=congrArg (fun z:ℤ=>(z:A)) he
  push_cast at hi
  constructor
  · intro hx
    have hv:=L.add_mem (L.zsmul_mem (hL x) (Nat.gcdA m (2^j)))
      (L.zsmul_mem hx (Nat.gcdB m (2^j)))
    rw [zsmul_eq_mul,zsmul_eq_mul] at hv
    convert hv using 1
    linear_combination x*hi
  intro hx
  simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using L.nsmul_mem hx (2^j)

private theorem out_two (hd:2∣N) (o:Oriented A f) (e:A→+*ℤ_[2])
    (u:ℤ_[2]ˣ) (x:A) (h:red j (e x)=0)
    (h':(2:ℤ_[2])^n ∣ Cross o e u x) (hle:j≤n) :
    (2:A)^j ∣ x := by
  obtain ⟨P,hl,hr⟩:=dyadic_pair o hd e j
  rw [←show ((2^j:ℕ):A)=(2:A)^j by rw [Nat.cast_pow,Nat.cast_ofNat]]
  apply P.ker
  · rw [hl];exact h
  rw [hr,RingHom.comp_apply,RingHom.comp_apply]
  have hc:= (red_zero j _).mpr ((pow_dvd_pow (2:ℤ_[2]) hle).trans h')
  change red j (e x - (u:ℤ_[2])*e (o.twin x))=0 at hc
  rw [map_sub,map_mul,h,zero_sub,neg_eq_zero] at hc
  exact (u.isUnit.map (red j)).mul_right_inj.mp (by rw [hc,mul_zero])

private theorem scaled_cross (o:Oriented A f) (e:A→+*ℤ_[2])
    (u:ℤ_[2]ˣ) (x:A) (hle:j≤n) :
    ((2:ℤ_[2])^n ∣ Cross o e u ((2:A)^j*x)) ↔
     (2:ℤ_[2])^(n-j) ∣ Cross o e u x := by
  have he:Cross o e u ((2:A)^j*x)=(2:ℤ_[2])^j*Cross o e u x := by
    change diff o e u _= _ * diff o e u x
    simp only [diff,map_mul,map_pow,map_ofNat]
    ring
  rw [he,show (2:ℤ_[2])^n=(2:ℤ_[2])^j*2^(n-j) by rw [←pow_add,Nat.add_sub_of_le hle]]
  exact mul_dvd_mul_iff_left (pow_ne_zero j (by norm_num))

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]

omit [CharZero A] in
theorem scaled_edge (o:Oriented A f) (S:DyadicAt p π) (hd:2∣N)
    (u:ℤ_[2]ˣ) (h:OddSpan L) (ho:Odd d) (hD:2^j*d∣N) (hd':d∣N) (hle:j≤n) :
    (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hD) (cut L (Cross o S.e u) n)).map o.i.toAddMonoidHom =
      scale ((2:ℂ)^j) ((cut (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') L) (Cross o S.e u) (n-j)).map
        o.i.toAddMonoidHom) := by
  have h2 : 2^j∣N := dvd_trans (dvd_mul_right _ _) hD
  have hker : RingHom.ker (Head.part π h2)=RingHom.ker ((red j).comp S.e) :=
    (S.level j h2).symm.trans (S.place j)
  have hif (x:A) :
      x∈_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hD) (cut L (Cross o S.e u) n) ↔
        x∈_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') L ∧ red j (S.e x)=0 ∧ (2:ℤ_[2])^n∣Cross o S.e u x := by
    change x∈cut L (Cross o S.e u) n ∧ Head.part π hD x=0 ↔
      (x∈L ∧ Head.part π hd' x=0) ∧ _ ∧ _
    rw [cut_iff,split_zero ho hD,show Head.part π h2 x=0 ↔
      red j (S.e x)=0 from SetLike.ext_iff.mp hker x]
    tauto
  have hs:=saturated (odd_level (π:=Head.part π hd') h ho) j
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨ha,hb,hc⟩:=(hif x).mp hx
    obtain ⟨y,rfl⟩:=out_two hd o S.e u x hb hc hle
    exact ⟨_,⟨y,(cut_iff _ _ _).mpr ⟨(hs y).mp ha,
      (scaled_cross o S.e u y hle).mp hc⟩,rfl⟩,
      show (2:ℂ)^j*o.i y=o.i ((2:A)^j*y) by rw [map_mul,map_pow,map_ofNat]⟩
  rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
  obtain ⟨ha,hb⟩:=(cut_iff (L:=_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') L) (Cross o S.e u) (n-j) y).mp hy
  refine ⟨(2:A)^j*y,(hif _).mpr ⟨(hs y).mpr ha,?_,(scaled_cross o S.e u y hle).mpr hb⟩,
    show o.i ((2:A)^j*y)=(2:ℂ)^j*o.i y by rw [map_mul,map_pow,map_ofNat]⟩
  rw [red_zero,map_mul,map_pow,map_ofNat]
  exact dvd_mul_right _ _

def layer (o:Oriented A f) (e:A→+*ℤ_[2]) (L:AddSubgroup A) (u:ℤ_[2]ˣ) (n:ℕ) :=
  cut L (Cross o e u) n

def marker (π π':A→+*ZMod N) (n:ℕ) := if n=0 then π' else π

theorem edge_read (S:DyadicAt p π) (hr:Reverse o π π') (hd:2∣N)
    (u:ℤ_[2]ˣ) (h:OddSpan L) (ho:Odd d) (hD:2^j*d∣N) (hd':d∣N) (hle:n=0 ∨ j<n) :
    cusp ((_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part (marker π π' n) hD) (layer o S.e L u n)).map o.i.toAddMonoidHom) =
      entry o S.e (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd') L) u j n := by
  unfold entry layer marker
  rcases hle with rfl|hlt
  · rw [ite_eq_left rfl,cut_zero,ite_eq_left rfl,hr.at_divisor S L ho hD hd']
  have hn:n≠0:=by omega
  simp only [ite_eq_right hn]
  rw [scaled_edge o S hd u h ho hD hd' hlt.le,
    cusp_scale _ (pow_ne_zero j (by norm_num))]


omit [NeZero N] [CharZero A] [Fintype (ClassGroup A)] [IsDedekindDomain A] in
theorem pair_surject (o:Oriented A f) (e:A→+*ℤ_[2]) (hd:2∣N) (h:OddSpan L)
    (n:ℕ) (a b:ZMod (2^n)) :
    ∃ y∈L, red n (e y)=a ∧ red n (e (o.twin y))=b := by
  obtain ⟨m,hm,hL⟩:=h
  obtain ⟨u,hu⟩:=((ZMod.isUnit_iff_coprime m (2^n)).mpr
    ((Nat.coprime_two_right.mpr hm).pow_right n)).exists_right_inv
  obtain ⟨P,h₁,h₂⟩:=dyadic_pair o hd e n
  obtain ⟨y,hy,hy'⟩:=P.onto (u*a) (u*b)
  rw [h₁,RingHom.comp_apply] at hy
  rw [h₂,RingHom.comp_apply,RingHom.comp_apply] at hy'
  refine ⟨m*y,hL y,?_,?_⟩
  · rw [map_mul,map_natCast,map_mul,map_natCast,hy,←mul_assoc,hu,one_mul]
  rw [map_mul,map_natCast,map_mul,map_natCast,map_mul,map_natCast,hy',←mul_assoc,hu,one_mul]

omit [CharZero A] in
theorem level_cover (o:Oriented A f) (S:DyadicAt p π) (hd:2∣N)
    (u:ℤ_[2]ˣ) (h:OddSpan L) (hc:covered π L) (ho:Odd d) (hn:2^j*d=N)
    (hle:j≤n) : covered π (layer o S.e L u n) := by
  subst N
  intro z
  obtain ⟨a,ha,hz⟩:=hc z
  have htwo : 2^j∣2^j*d :=dvd_mul_right _ _
  have hodd : d∣2^j*d :=dvd_mul_left _ _
  have he:=odd_level (π:=Head.part π hodd) h ho
  let b:ℤ_[2] := (↑(u⁻¹):ℤ_[2])*diff o S.e u a
  obtain ⟨y,hy,he₁,he₂⟩:=pair_surject o S.e hd he n 0 (red n b)
  have hleft:red j (S.e y)=0 := by
    rw [←red_compat hle,he₁,map_zero]
  have he' : Head.part π htwo y=0 :=
    (SetLike.ext_iff.mp ((S.level j htwo).symm.trans (S.place j)) y).mpr hleft
  have hsmall : Head.part π (dvd_refl (2^j*d)) y=0 :=
    (split_zero ho (dvd_refl _) y).mpr ⟨he',hy.2⟩
  have hi:ZMod.castHom (dvd_refl (2^j*d)) (ZMod (2^j*d))=RingHom.id _ := Subsingleton.elim _ _
  rw [Head.part,hi,RingHom.id_comp] at hsmall
  refine ⟨a+y,⟨L.add_mem ha hy.1,?_⟩,by rw [map_add,hz,hsmall,add_zero]⟩
  change red n (diff o S.e u (a+y))=0
  simp only [diff,map_add,map_sub,map_mul,he₁,he₂]
  rw [add_zero,←map_add,←map_mul,←map_sub]
  have ht:(u:ℤ_[2])*b=diff o S.e u a:=by
    unfold b
    rw [←mul_assoc,Units.mul_inv,one_mul]
  rw [mul_add,ht,←sub_sub,show S.e a-(u:ℤ_[2])*S.e (o.twin a)=diff o S.e u a from rfl,
    sub_self,map_zero]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay

end

/-! A single marked basis sees every divisor of the level. The reversed
mark at zero is derived from the same odd data as the positive heights. -/
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders IsUltrametricDist
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
variable {A:Type} [CommRing A] {N p d j n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]

omit [CharZero A] in
private theorem reversed_cover (S:DyadicAt p π) (hr:Reverse o π π')
    (hd:2∣N) (h:OddSpan L) (hc:covered π L) : covered π' L := by
  obtain ⟨j,d,ho,hn⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  subst N
  have htwo : 2^j∣2^j*d :=dvd_mul_right _ _
  have hodd : d∣2^j*d :=dvd_mul_left _ _
  have he:=odd_level (π:=Head.part π hodd) h ho
  intro z
  obtain ⟨t,rfl⟩:=ZMod.intCast_surjective z
  obtain ⟨a,ha,hz⟩:=hc t
  obtain ⟨y,hy,_,he₂⟩:=pair_surject o S.e hd he j 0 ((t:ZMod (2^j))-red j (S.e (o.twin a)))
  refine ⟨a+y,L.add_mem ha hy.1,?_⟩
  have h₂:Head.part π' htwo (a+y-t)=0 := by
    apply (SetLike.ext_iff.mp (hr.at_two S htwo) _).mpr
    change red j (S.e (o.twin (a+y-t)))=0
    simp only [map_sub,map_add,map_intCast,he₂]
    abel
  have hd':Head.part π' hodd (a+y-t)=0 := by
    rw [hr.odd d ho hodd,map_sub,map_add,show Head.part π hodd y=0 from hy.2,
      add_zero,map_intCast,Head.part,RingHom.comp_apply,hz,map_intCast,sub_self]
  have hsmall:Head.part π' (dvd_refl (2^j*d)) (a+y-t)=0 :=
    (split_zero ho (dvd_refl _) _).mpr ⟨h₂,hd'⟩
  have hi:ZMod.castHom (dvd_refl (2^j*d)) (ZMod (2^j*d))=RingHom.id _ := Subsingleton.elim _ _
  rw [Head.part,hi,RingHom.id_comp,map_sub,map_intCast,sub_eq_zero] at hsmall
  exact hsmall

def admissible (N n:ℕ) := n=0 ∨ ∀j:ℕ,2^j∣N→j<n

theorem pushed_cover (S:DyadicAt p π) (hr:Reverse o π π')
    (hd:2∣N) (h:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N n) :
    covered (marker π π' n) (layer o S.e L u n) := by
  rcases hn with rfl|hn
  · rw [marker,ite_eq_left rfl,layer,cut_zero]
    exact reversed_cover S hr hd h hc
  obtain ⟨j,d,ho,he⟩:=Nat.exists_eq_two_pow_mul_odd (NeZero.ne N)
  have hj:=hn j (by rw [he]; exact dvd_mul_right _ _)
  rw [marker,ite_eq_right (by omega : n≠0)]
  exact level_cover o S hd u h hc ho he.symm hj.le

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N] in
theorem wide_layer (h:OddSpan L) (φ:A→+ℤ_[2]) (n:ℕ) : Wide (cut L φ n) := by
  obtain ⟨m,hm,hL⟩:=h
  refine ⟨m*2^n,Nat.mul_pos hm.pos (by positivity),fun a=>?_⟩
  rw [cut_iff,Nat.cast_mul]
  refine ⟨by rw [mul_assoc];exact hL _,?_⟩
  rw [mul_comm (m:A),mul_assoc,←nsmul_eq_mul,map_nsmul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact dvd_mul_right _ _

structure Pad (o:Oriented A f) (π:A→+*ZMod N) (L:AddSubgroup A) (z:ℍ) : Prop where
  first : Shape o L z
  rows : ∀d:ℕ,∀hd:d∣N,∀hd':d≠0,
    Shape o (_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd) L) (scaleZ d hd' z)

variable [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

omit [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] in
theorem pad (S:DyadicAt p π) (hr:Reverse o π π') (hN:1<N) (hd:2∣N)
    (h:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) (hn:admissible N n) :
    ∃z:ℍ, Pad o (marker π π' n) (layer o S.e L u n) z := by
  obtain ⟨y,w,z,hy,hw,hrn,hw',hz⟩:=(wide_layer h (Cross o S.e u) n).basis o hN
    (pushed_cover S hr hd h hc u hn)
  refine ⟨z,hrn.shape hw' hz,fun d hd hd' => ?_⟩
  have hy' : IsUnit (Head.part (marker π π' n) hd y) :=
    hy.map (ZMod.castHom hd (ZMod d))
  have hw'' : Head.part (marker π π' n) hd w=0 := by
    rw [Head.part,RingHom.comp_apply,hw,map_zero]
  apply (hrn.at_level hy' hw'').shape hw'
  change o.i ((d:A)*y)=o.i w*((d:ℂ)*z)
  rw [map_mul,map_natCast,hz];ring

omit [NeZero N] in
private theorem entry_unit (S:DyadicAt p π) (o:Oriented A f)
    (hd:2∣N) (hm:p%8=7) (hσ:∀a,σ (o.i a)=incl (S.e a)) (h:OddSpan L)
    (u:ℤ_[2]ˣ) (hj:n=0 ∨ j<n) : ‖σ (entry o S.e L u j n)‖=1 := by
  obtain ⟨P,c,t,hc,he,ht,hP,hA⟩:=ordinary_arc S o hd hm h σ hσ
  have hs {x:K₂} (hx:‖x‖=1) : ‖screen x‖=1 := by
    rw [screen,norm_div,norm_pow,screen_den hx.le,hx,one_pow,div_one]
  rw [entry]
  rcases hj with hn|hj
  · rw [ite_eq_left hn,horizontal_chart S o hd hm h hc he]
    exact hs (hc.norm _)
  rw [ite_eq_right (by omega : n≠0),Tate.DyadicMarker.vertical S o hd h u (show 0<n-j by omega),screen_map]
  obtain ⟨η,hη⟩:=hA u
  apply hs
  rw [hη.formula]
  let i:= -((n-j:ℕ):ℤ)
  have hv:=hP.norm ht i (hη.close (n-j)) (by simp : ‖(0:K₂)‖<1)
  rw [hP.begins,sub_zero] at hv
  have ht':‖view P i (η (n-j)-1)-c i‖<‖c i‖ := by rw [hv,hc.norm]; exact hη.close _
  rw [←sub_add_cancel (view P i (η (n-j)-1)) (c i),
    norm_add_eq_max_of_norm_ne_norm ht'.ne,max_eq_right ht'.le,hc.norm]

private theorem split_divisor (h:d∣N) :
    ∃j q:ℕ,Odd q ∧ d=2^j*q :=
  Nat.exists_eq_two_pow_mul_odd (ne_zero_of_dvd_ne_zero (NeZero.ne N) h)

theorem pad_good (S:DyadicAt p π) (hr:Reverse o π π') (hd:2∣N) (hm:p%8=7)
    (hσ:∀a,σ (o.i a)=incl (S.e a)) (h:OddSpan L)
    (u:ℤ_[2]ˣ) (hn:admissible N n) {z:ℍ}
    (hz:Pad o (marker π π' n) (layer o S.e L u n) z) : regular N z := by
  intro D hD hne
  obtain ⟨j,d,ho,rfl⟩:=split_divisor hD
  have hd':d∣N:=dvd_trans (dvd_mul_left _ _) hD
  have hj:n=0 ∨ j<n:=hn.imp_right fun ht=>ht j (dvd_trans (dvd_mul_right _ _) hD)
  have hs:=(hz.rows _ hD hne).j
  rw [edge_read S hr hd u h ho hD hd' hj] at hs
  have hv:=entry_unit S o hd hm hσ (odd_level (π:=Head.part π hd') h ho) u hj
  intro hzero
  have he:jj (scaleZ _ hne z)=0:=by rw [jj,hzero];norm_num
  rw [he,inv_eq_zero] at hs
  rw [hs,map_zero,norm_zero] at hv
  exact zero_ne_one hv

omit [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [Fact p.Prime]
  [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] in
theorem Pad.values {z:ℍ} (hz:Pad o π L z) (hg:regular N z) (hd:d∣N) :
    atChart (NeZero.ne N) hg (live N d)=cusp ((_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part π hd) L).map
        o.i.toAddMonoidHom) := by
  rw [atChart_live _ _ hd]
  have hs:=(hz.rows d hd (ne_zero_of_dvd_ne_zero (NeZero.ne N) hd)).j
  rw [←inv_inj,hs]
  rw [chartFn,inv_div]
  rfl

omit [NeZero N] in
theorem algebraic_cusp (S:DyadicAt p π) (o:Oriented A f) (ιc:AA→+*ℂ)
    (hm:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (h:Wide L) :
    ∃a:AA,ιc a=cusp (L.map o.i.toAddMonoidHom) := by
  obtain ⟨M,a,b,hM,⟨B⟩⟩:=principal_frame o S hm ιc
  obtain ⟨r,hr,hR⟩:=h
  refine ⟨(coordJ ιc o L)⁻¹,?_⟩
  have hi:Full r (1:Ideal A) L:=⟨by simp,fun x _=>hR x⟩
  rw [map_inv₀,real_j hM B (Nat.odd_iff.mpr (by omega)) hχ hr one_ne_zero hi,invJ,inv_inv]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay

end

/-! The same dyadic inertia element acts before chart evaluation, at all
dyadic heights, for each possible odd conductor and each angular class.
There is no parameter asserting compatibility of analytic approximants. -/
set_option maxHeartbeats 900000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
open AxisPair Tate Tate.Wire Tate.DyadicMarker Velu UpperHalfPlane Filter Return Return.Landing Jet
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology nonZeroDivisors
local notation "K₂" => ℂ_[2]

open PrincipalTest Facing Hilbert ReciprocalSums.QuadraticOrders IsUltrametricDist
open ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.Derivative
variable {A:Type} [CommRing A] {N p d j n:ℕ} {f:Form p N}
    {π π':A→+*ZMod N} {o:Oriented A f} {L:AddSubgroup A}
    {σ:ℂ→+*K₂} {ιc:AA→+*ℂ} {V:Type} {χ:Quad ℚ}


def Action (σ:ℂ→+*K₂) (ιc:AA→+*ℂ) (g:ℤ_[2]ˣ→cutGroup χ) (τ:ℤ_[2]ˣ→(ℂ→+*K₂)) :=
  τ 1=σ ∧ ∀ n:ℤ_[2]ˣ, ∀x:AA, τ n (ιc x)=σ (ιc ((g n).val x))

open Cardinal in
theorem action (σ:ℂ→+*K₂) (ιc:AA→+*ℂ) (g:ℤ_[2]ˣ→cutGroup χ) (hg:g 1=1) :
    ∃τ:ℤ_[2]ˣ→(ℂ→+*K₂), Action σ ιc g τ := by
  let : Countable AA:=mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ AA).trans (max_le mk_le_aleph0 le_rfl))
  have h (n:ℤ_[2]ˣ) : ∃η:ℂ→+*K₂,∀x:AA,η (ιc x)=σ (ιc ((g n).val x)) := by
    let e:AA→+*K₂:=(σ.comp ιc).comp (g n).val.toRingHom
    exact extend_embedding ιc e ιc.injective e.injective
  choose η hη using h
  refine ⟨fun n=>if n=1 then σ else η n,ite_eq_left rfl,fun n x=>?_⟩
  change (if n=1 then σ else η n) (ιc x) = _
  split_ifs with hn
  · subst n;rw [hg];rfl
  exact hη n x

def GridFits (N:ℕ) (s:Grid V) : Prop :=
  s.atLevel s.base=0 ∧ s.turn s.base=1 ∧ ∀v, admissible N (s.atLevel v)

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [CharZero A] [NeZero N]
    [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {k:Type} [Field k] [CharP k 2] {ρ:ZI→+*k} {g:ℤ_[2]ˣ→cutGroup χ}

theorem plates (S:DyadicAt p π) (hr:Reverse o π π') (hN:1<N) (hd:2∣N)
    (h:OddSpan L) (hc:covered π L) (u:ℤ_[2]ˣ) :
    ∃z:ℕ→ℍ,∀n:ℕ,admissible N n → Pad o (marker π π' n) (layer o S.e L u n) (z n) := by
  have ht (n:ℕ) : ∃z:ℍ,admissible N n → Pad o (marker π π' n) (layer o S.e L u n) z := by
    by_cases hn:admissible N n
    · obtain ⟨z,hz⟩:=pad S hr hN hd h hc u hn
      exact ⟨z,fun _=>hz⟩
    exact ⟨default,fun hc=>(hn hc).elim⟩
  exact Classical.axiomOfChoice ht

private theorem real_entries (S:DyadicAt p π) (o:Oriented A f) (ιc:AA→+*ℂ)
    (hm:p%8=7) (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (h:OddSpan L) (u:ℤ_[2]ˣ) (j l:ℕ) :
    ∃a:AA,ιc a=entry o S.e L u j l := by
  unfold entry
  apply algebraic_cusp S o ιc hm hχ
  split_ifs <;> exact wide_layer h _ _

theorem actual_rows (S:DyadicAt p π) (hr:Reverse o π π') (hd:2∣N) (hm:p%8=7)
    (hχ:ReciprocalSums.Selmer.Cuts (-(p:ℚ)) χ) (hσ:∀a,σ (o.i a)=incl (S.e a)) (h:OddSpan L)
    (u:ℤ_[2]ˣ) (hg:∀w,Rotor ρ w (g w)) (he:∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1)
    {τ:ℤ_[2]ˣ→(ℂ→+*K₂)} (hτ:Action σ ιc g τ) {s:Grid V} (hs:GridFits N s)
    {z:ℕ→ℍ} (hz:∀n,admissible N n→Pad o (marker π π' n) (layer o S.e L u n) (z n)) :
    ∃H:V→(room N→+*K₂), OnPacket s H ∧ OnCentre o σ π' L (H s.base) ∧
      ∀v:V, ∃h:regular N (z (s.atLevel v)),
        H v=(τ (s.turn v)).comp (atChart (NeZero.ne N) h) := by
  have hv (v:V):=hz _ (hs.2.2 v)
  have hy (v:V):=pad_good S hr hd hm hσ h u (hs.2.2 v) (hv v)
  let H (v:V):=(τ (s.turn v)).comp (atChart (NeZero.ne N) (hy v))
  have eval (v:V) (D:ℕ) (hD:D∣N) :
      H v (live N D)=τ (s.turn v)
        (cusp ((_root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.level (Head.part (marker π π' (s.atLevel v)) hD)
          (layer o S.e L u (s.atLevel v))).map o.i.toAddMonoidHom)) := by
    unfold H
    rw [RingHom.comp_apply,(hv v).values (hy v) hD]
  refine ⟨H,?_,?_,fun v=>⟨hy v,rfl⟩⟩
  · intro D hD
    obtain ⟨j,d,ho,rfl⟩:=Nat.exists_eq_two_pow_mul_odd
      (ne_zero_of_dvd_ne_zero (NeZero.ne N) hD)
    have hd':d∣N:=dvd_trans (dvd_mul_left _ _) hD
    have hr' := odd_level (π:=Head.part π hd') h ho
    have hj (v:V) : s.atLevel v=0 ∨ j<s.atLevel v :=
      (hs.2.2 v).imp_right fun ht=>ht j (dvd_trans (dvd_mul_right _ _) hD)
    choose a ha using fun v:V=>real_entries S o ιc hm hχ hr' u j (s.atLevel v)
    convert DyadicMarker.simultaneous S o hd hm hr' hσ u j hg he s hj a ha using 1
    funext v
    rw [eval v _ hD,edge_read S hr hd u h ho hD hd' (hj v),←ha,hτ.2]
  intro d hD
  rw [eval s.base d hD,hs.1,hs.2.1,hτ.1,layer,cut_zero,marker,ite_eq_left rfl]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Quay
