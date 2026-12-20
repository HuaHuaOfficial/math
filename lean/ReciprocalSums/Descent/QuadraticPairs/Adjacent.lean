import ReciprocalSums.Descent.Norms.Tiles
import ReciprocalSums.LocalRamification.RamRigidity
import ReciprocalSums.CMForms.CMOneAction

/-! Elementary index-r sublattices in a fixed chart.  Covers both
cyclic lines and the two endpoint lattices; no old level is inverted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology
open UpperHalfPlane Filter Function Wheel Finset
variable {r:ℕ} [hr:Fact r.Prime] {B H:AddSubgroup ℂ}

private theorem zmul {v:ℂ} (h:v∈H) (a:ℤ) : (a:ℂ)*v∈H:=by
  rw [←zsmul_eq_mul];exact H.zsmul_mem h a

private theorem coefficient {a:ℤ} {v:ℂ} (hv:(r:ℂ)*v∈H) (ha:(a:ℂ)*v∈H)
    (hn:v∉H) : (r:ℤ)∣a:=by
  by_contra ht
  have he:(a:ZMod r)≠0:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mp ht
  obtain ⟨d,hd⟩:=ZMod.intCast_surjective (a:ZMod r)⁻¹
  have hh:(r:ℤ)∣d*a-1:=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,
      Int.cast_mul,hd,inv_mul_cancel₀ he,sub_self]
  obtain ⟨j,hj⟩:=hh
  have h':(d:ℂ)*a-1=r*(j:ℂ):=by exact_mod_cast hj
  apply hn
  convert H.sub_mem (zmul ha d) (zmul hv j) using 1
  linear_combination -v*h'

private theorem upstairs {a b:ℤ} {u v:ℂ} (hu:(r:ℂ)*u∈H) (hv:(r:ℂ)*v∈H)
    (hx:(a:ℂ)*u+(b:ℂ)*v∈H) (ha:¬(r:ℤ)∣a):
    ∃i:ZMod r,u+i.val*v∈H:=by
  have he:(a:ZMod r)≠0:=mt (ZMod.intCast_zmod_eq_zero_iff_dvd a r).mp ha
  obtain ⟨d,hd⟩:=ZMod.intCast_surjective (a:ZMod r)⁻¹
  let i:ZMod r:=(d:ZMod r)*b
  have hh:(r:ℤ)∣d*a-1:=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,
      Int.cast_mul,hd,inv_mul_cancel₀ he,sub_self]
  have hi:(r:ℤ)∣d*b-i.val:=by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
      ZMod.natCast_zmod_val,sub_self]
  obtain ⟨j,hj⟩:=hh
  obtain ⟨k,hk⟩:=hi
  have h':(d:ℂ)*a-1=r*(j:ℂ):=by exact_mod_cast hj
  have h'':(d:ℂ)*b-i.val=r*(k:ℂ):=by exact_mod_cast hk
  refine ⟨i,?_⟩
  convert H.sub_mem (zmul hx d) (H.add_mem (zmul hu j) (zmul hv k)) using 1
  linear_combination -u*h' - v*h''

def Linked (r:ℕ) [Fact r.Prime] (C:Chart B) (H:AddSubgroup ℂ) : Prop:=
  ∃i:Option (ZMod r),∃D:Chart H,D.z=tile r i C.z ∧
    D.w=(if i=none then 1 else (r:ℂ))*C.w

theorem ladder (C:Chart B) (hs:H≤B) (ht:scale (r:ℂ) B≤H):
    H=B ∨ H=scale (r:ℂ) B ∨ Linked r C H:=by
  let u:=C.w*(C.z:ℂ)
  let v:=C.w
  have hc(x:ℂ):x∈B ↔ ∃a b:ℤ,x=a*u+b*v:=by
    rw [C.mem];apply exists_congr;intro a;apply exists_congr;intro b
    rw [show C.w*(a*(C.z:ℂ)+b)=a*u+b*v by unfold u v;ring]
  have hu:(r:ℂ)*u∈H:=ht ⟨u,(hc _).mpr ⟨1,0,by simp⟩,rfl⟩
  have hv:(r:ℂ)*v∈H:=ht ⟨v,(hc _).mpr ⟨0,1,by simp⟩,rfl⟩
  by_cases h:v∈H
  · by_cases hj:u∈H
    · left
      refine le_antisymm hs (fun x hx=>?_)
      obtain ⟨a,b,rfl⟩:=(hc x).mp hx
      exact H.add_mem (zmul hj a) (zmul h b)
    right;right
    refine ⟨none,⟨C.w,tile r none C.z,C.nw,?_⟩,rfl,by simp⟩
    intro x
    rw [south]
    constructor
    · intro hx
      obtain ⟨a,b,rfl⟩:=(hc x).mp (hs hx)
      have ha:(a:ℂ)*u∈H:=by simpa using H.sub_mem hx (zmul h b)
      obtain ⟨j,rfl⟩:=coefficient hu ha hj
      exact ⟨j,b,by unfold u v;push_cast;ring⟩
    rintro ⟨a,b,rfl⟩
    convert H.add_mem (zmul hu a) (zmul h b) using 1
    unfold u v;ring
  by_cases hline:∃i:ZMod r,u+i.val*v∈H
  · obtain ⟨i,hi⟩:=hline
    have hn:(r:ℂ)≠0:=Nat.cast_ne_zero.mpr hr.out.ne_zero
    right;right
    refine ⟨some i,⟨r*C.w,tile r (some i) C.z,mul_ne_zero hn C.nw,?_⟩,rfl,by simp⟩
    intro x
    rw [north]
    constructor
    · intro hx
      obtain ⟨a,b,rfl⟩:=(hc x).mp (hs hx)
      have hm:((↑(b-a*i.val:ℤ)):ℂ)*v∈H:=by
        convert H.sub_mem hx (zmul hi a) using 1
        push_cast;ring
      obtain ⟨j,hj⟩:=coefficient hv hm h
      have hj':(b:ℂ)-a*i.val=r*(j:ℂ):=by exact_mod_cast hj
      refine ⟨a,j,?_⟩
      unfold u v
      field_simp
      linear_combination C.w*hj'
    rintro ⟨a,b,rfl⟩
    convert H.add_mem (zmul hi a) (zmul hv b) using 1
    unfold u v
    field_simp
  right;left
  refine le_antisymm (fun x hx=>?_) ht
  obtain ⟨a,b,rfl⟩:=(hc x).mp (hs hx)
  have ha:(r:ℤ)∣a:=Classical.byContradiction fun he=>hline (upstairs hu hv hx he)
  obtain ⟨j,rfl⟩:=ha
  have hm:(b:ℂ)*v∈H:=by
    convert H.sub_mem hx (zmul hu j) using 1
    push_cast;ring
  obtain ⟨l,rfl⟩:=coefficient hv hm h
  refine ⟨_,(hc _).mpr ⟨j,l,rfl⟩,?_⟩
  change (r:ℂ)*(j*u+l*v)=_
  push_cast;ring

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! At an odd residue place, even the horizontal dyadic discriminant
ratios are units.  The exact periodicity is on the actual odd additive
sublattice; it need not be an ideal of the maximal order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology nonZeroDivisors
open IsUltrametricDist ReciprocalSums.QuadraticOrders Return AxisPair.PrincipalTest Tate.DyadicMarker
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]

omit [CharZero F] in
private theorem ferry_max {x y:F} (h:‖x‖≠‖y‖) : ‖x+y‖=max ‖x‖ ‖y‖:=by
  refine le_antisymm (norm_add_le_max _ _) ?_
  rcases lt_or_gt_of_ne h with h|h
  · have hh:=norm_add_le_max (x+y) (-x)
    rw [add_comm x y,add_neg_cancel_right,add_comm y x,norm_neg,le_max_iff] at hh
    rw [max_eq_right h.le]
    exact hh.resolve_right (not_le.mpr h)
  have hh:=norm_add_le_max (x+y) (-y)
  rw [add_neg_cancel_right,norm_neg,le_max_iff] at hh
  rw [max_eq_left h.le]
  exact hh.resolve_right (not_le.mpr h)

private theorem jump_small {x y:F} (h2:‖(2:F)‖=1)
    (h:y^2=x*((x+48)*y+4096)) (hx:‖x‖<1) (hn:y≠0):
    ‖x‖<‖y‖ ∧ ‖y‖<1:=by
  have hu:‖(4096:F)‖=1:=by rw [show (4096:F)=2^12 by norm_num,norm_pow,h2,one_pow]
  have hb:‖x+48‖≤1:=(norm_add_le_max _ _).trans (max_le hx.le
    (by simpa using norm_natCast_le_one F 48))
  have he:‖y‖^2=‖x‖*‖(x+48)*y+4096‖:=by rw [←norm_pow,h,norm_mul]
  have ht:‖y‖<1:=by
    by_contra! hy
    have hle:‖(x+48)*y+4096‖≤‖y‖:=(norm_add_le_max _ _).trans (max_le (by
      rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) hb) (hu.trans_le hy))
    have hm:=he.trans_le (mul_le_mul_of_nonneg_left hle (norm_nonneg _))
    rw [sq] at hm
    exact (not_lt.mpr hm) (mul_lt_mul_of_pos_right (hx.trans_le hy) (norm_pos_iff.mpr hn))
  have hlt:‖(x+48)*y‖<‖(4096:F)‖:=by
    rw [hu,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans_lt ht
  rw [ferry_max hlt.ne,max_eq_right hlt.le,hu,mul_one] at he
  exact ⟨by rw [←he,sq];exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) ht,ht⟩

private theorem jump_grow {x y:F} (h:y^2=x*((x+48)*y+4096))
    (hx:1<‖x‖) (hy:1≤‖y‖) : ‖x‖<‖y‖:=by
  have hc:‖(48:F)‖<‖x‖:=(show ‖(48:F)‖≤1 by simpa using norm_natCast_le_one F 48).trans_lt hx
  have hu:‖x+48‖=‖x‖:=by
    rw [ferry_max hc.ne',max_eq_left hc.le]
  have hv:‖(4096:F)‖<‖(x+48)*y‖:=by
    rw [norm_mul,hu]
    exact ((show ‖(4096:F)‖≤1 by simpa using norm_natCast_le_one F 4096).trans_lt hx).trans_le
      (le_mul_of_one_le_right (norm_nonneg _) hy)
  have he:‖y‖=‖x‖*‖x‖:=by
    apply mul_right_cancel₀ (show ‖y‖≠0 from (zero_lt_one.trans_le hy).ne')
    rw [←sq,←norm_pow,h,norm_mul,ferry_max hv.ne',max_eq_left hv.le,
      norm_mul,hu,mul_assoc]
  exact (lt_mul_of_one_lt_right (zero_lt_one.trans hx) hx).trans_eq he.symm

theorem clock_unit (h2:‖(2:F)‖=1) (x:ℕ→F) (hn:∀i,x i≠0)
    (hx:∀i,x (i+1)^2=x i*((x i+48)*x (i+1)+4096))
    {d:ℕ} (hd:0<d) (he:∀r,x (d*r)=x 0):‖x 0‖=1:=by
  have lower(i:ℕ) : 1≤‖x i‖:=by
    by_contra! hl
    have down(j:ℕ)(hj:i≤j):‖x j‖<1:=by
      induction j,hj using Nat.le_induction with
      | base =>exact hl
      | succ j _ ih =>exact (jump_small h2 (hx j) ih (hn _)).2
    have hs:=down (d*i) (Nat.le_mul_of_pos_left i hd)
    rw [he] at hs
    have hi(j:ℕ):‖x 0‖<‖x (j+1)‖ ∧ ‖x (j+1)‖<1:=by
      induction j with
      | zero => exact jump_small h2 (hx 0) hs (hn _)
      | succ j ih =>
        have ht:=jump_small h2 (hx (j+1)) ih.2 (hn _)
        exact ⟨ih.1.trans ht.1,ht.2⟩
    have h1:=he 1
    rw [mul_one] at h1
    obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hj] at h1
    exact (hi j).1.ne (congrArg norm h1.symm)
  refine le_antisymm ?_ (lower 0)
  by_contra! ht
  have hi(j:ℕ):‖x 0‖<‖x (j+1)‖:=by
    induction j with
    | zero=>exact jump_grow (hx 0) ht (lower _)
    | succ j ih=>exact ih.trans (jump_grow (hx _) (ht.trans ih) (lower _))
  have h1:=he 1
  rw [mul_one] at h1
  obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [hj] at h1
  exact (hi j).ne (congrArg norm h1.symm)

variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N:ℕ} {π:A→+*ZMod N} {f:Form p N}
    (S:DyadicAt p π) (o:Oriented A f) [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L:AddSubgroup A}

include S in
theorem odd_integral (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    (σ:ℂ→+*F) (h2:‖(2:F)‖=1):
    ‖σ (invJ o L)‖≤1:=by
  obtain ⟨k,w,hw,ht⟩:=turn_eq S o hd hm h
  obtain ⟨a,Y,hY⟩:=OddSpan.frame o S.e h hd
  let D:=Dcut o L (Right o S.e)
  let J:=Jcut o L (Right o S.e)
  have hn(i:ℕ):D i≠0:=hY.forward.nonzero _
  have hn'(i:ℕ):σ (J i)≠0:=by
    exact (map_ne_zero σ).mpr (div_ne_zero (hn i) (hn (i+1)))
  have hh(t:ℕ):D (k+1+t)*w^12=D t:=by
    unfold D Dcut;rw [ht];exact Delta_homogeneous _ hw _
  have hj(t:ℕ):J (k+1+t)=J t:=by
    change D (k+1+t)/D (k+1+t+1)=D t/D (t+1)
    rw [←hh t,←hh (t+1),mul_div_mul_right _ _ (pow_ne_zero 12 hw),Nat.add_assoc (k+1) t 1]
  have ret(r:ℕ):σ (J ((k+1)*r))=σ (J 0):=by
    induction r with
    | zero=>simp
    | succ r ih=>rw [Nat.mul_succ,add_comm,hj,ih]
  have step (i:ℕ):σ (J (i+1))^2=σ (J i)*((σ (J i)+48)*σ (J (i+1))+4096):=by
    have he:J (i+1)^2=J i*((J i+48)*J (i+1)+4096):=hY.forward.next i
    simpa only [map_pow,map_mul,map_add,map_ofNat] using congrArg σ he
  have hu:‖σ (J 0)‖=1:=clock_unit h2 (fun i=>σ (J i)) hn' step (Nat.succ_pos k) ret
  have hs:invJ o L=(J 0+256)^3/J 0^2:=horizontal_j S o hd hm h
  rw [hs,map_div₀,map_pow,map_add,map_ofNat,map_pow,norm_div,norm_pow,norm_pow,hu,one_pow,div_one]
  exact pow_le_one₀ (norm_nonneg _) ((norm_add_le_max _ _).trans
    (max_le hu.le (by simpa using norm_natCast_le_one F 256)))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! The chosen horizontal neighbor is a true index-q neighbor even for
an arbitrary ideal I and arbitrary prime-to-q conductor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I J P:Ideal A} {H:AddSubgroup A}


omit [CharZero A] in
theorem cancel_le (hi:I≠0) (h:J*I≤P*I):J≤P:=by
  obtain ⟨Z,hZ⟩:=Ideal.dvd_iff_le.mpr h
  apply Ideal.dvd_iff_le.mp
  exact ⟨Z,mul_right_cancel₀ hi (by rw [hZ,mul_right_comm])⟩

omit [IsDedekindDomain A] in
theorem left_nonzero : RingHom.ker T.l ≠ 0:=by
  have hk:(q:A)∈RingHom.ker T.l:=by simp
  intro he
  rw [he] at hk
  exact (Nat.cast_ne_zero.mpr hq.out.ne_zero:(q:A)≠0) hk

omit [IsDedekindDomain A] [CharZero A] in
private theorem no_span (z:A→+*ZMod q) (hn:¬q∣k) :
    ¬Ideal.span {(k:A)}≤RingHom.ker z:=by
  intro hh
  have hz:z (k:A)=0:=hh (Ideal.subset_span (Set.mem_singleton (k:A)))
  rw [map_natCast] at hz
  exact hn ((ZMod.natCast_eq_zero_iff k q).mp hz)

theorem strict_above (hn:¬q∣k) (hi:I≠0) (hf:Full k I H):
    reduce (RingHom.ker T.l) I H ≠ H:=by
  intro he
  apply no_span T.l hn
  refine cancel_le hi ?_
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Ideal.mem_span_singleton_mul.mp hx
  have hv:=hf.2 y hy
  rw [←he] at hv
  exact hv.2

theorem strict_below (hn:¬q∣k) (hi:I≠0) (hf:Full k I H):
    reduce (RingHom.ker T.l) I H ≠ scale (q:A) H:=by
  intro he
  apply no_span T.r hn
  refine cancel_le (mul_ne_zero (left_nonzero T) hi) ?_
  rw [←mul_assoc (RingHom.ker T.r),mul_comm (RingHom.ker T.r),T.horizontal_mul]
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Ideal.mem_span_singleton_mul.mp hx
  have hv:=(reduce_full (RingHom.ker T.l) hf).2 y hy
  rw [he] at hv
  obtain ⟨w,hw,hw'⟩:=hv
  exact Ideal.mem_span_singleton_mul.mpr ⟨w,hf.1 hw,hw'⟩

theorem left_link (hn:¬q∣k) (hi:I≠0) (hf:Full k I H)
    (C:Chart (H.map o.i.toAddMonoidHom)):
    Linked q C ((reduce (RingHom.ker T.l) I H).map o.i.toAddMonoidHom):=by
  let D:=reduce (RingHom.ker T.l) I H
  have inj:Function.Injective (fun L:AddSubgroup A=>L.map o.i.toAddMonoidHom):=by
    intro L M e
    have sub (T U:AddSubgroup A) (h:T.map o.i.toAddMonoidHom=U.map o.i.toAddMonoidHom):
        T≤U:=by
      intro x hx
      have hu:o.i x∈U.map o.i.toAddMonoidHom:=h ▸ (show o.i x∈T.map o.i.toAddMonoidHom from
        ⟨x,hx,rfl⟩)
      obtain ⟨y,hy,hy'⟩:=hu
      exact o.inj hy' ▸ hy
    exact le_antisymm (sub L M e) (sub M L e.symm)
  have le:D.map o.i.toAddMonoidHom≤H.map o.i.toAddMonoidHom:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  have mul:scale (q:ℂ) (H.map o.i.toAddMonoidHom)=(scale (q:A) H).map o.i.toAddMonoidHom:=by
    simpa using scale_image o (q:A) H
  have lo:scale (q:ℂ) (H.map o.i.toAddMonoidHom)≤D.map o.i.toAddMonoidHom:=by
    rw [mul]
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨(q:A)*z,⟨?_,Ideal.mul_mem_mul (by simp) (hf.1 hz)⟩,rfl⟩
    rw [←nsmul_eq_mul]
    exact H.nsmul_mem hz q
  rcases ladder C le lo with h|h|h
  · exact False.elim (strict_above T hn hi hf (inj h))
  · exact False.elim (strict_below T hn hi hf (inj (h.trans mul)))
  exact h

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end

/-! Closing the horizontal q-cycle at an arbitrary conductor k coprime
to q. This uses the finite class group and a genuine congruence modulo
k; it does not require k odd or the ideal prime to k. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
open scoped Classical nonZeroDivisors Topology
open AxisPair.PrincipalTest ReciprocalSums.QuadraticOrders
variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    {p N k q:ℕ} [hq:Fact q.Prime] {f:Form p N} (o:Oriented A f) (T:Split A q)
    {I J P:Ideal A} {H:AddSubgroup A}


open Ideal
variable [Fintype (ClassGroup A)] [Ring.HasFiniteQuotients A]

omit [Ring.HasFiniteQuotients A] in
theorem left_span :
    ∃d:ℕ,0<d ∧ ∃x y:A, (RingHom.ker T.l)^d=span {x} ∧ x*y=(q:A)^d:=by
  let d:=Fintype.card (ClassGroup A)
  let J:=Split.ideal T.l
  have hm:ClassGroup.mk0 (J^d)=1:=by
    rw [map_pow]
    exact pow_card_eq_one
  obtain ⟨x,hx⟩:=(Submodule.isPrincipal_iff _).mp
    ((ClassGroup.mk0_eq_one_iff (J^d).property).mp hm)
  change (RingHom.ker T.l)^d=span {x} at hx
  have hu:(q:A)^d∈(RingHom.ker T.l)^d:=
    Ideal.pow_mem_pow (by simp) _
  rw [hx] at hu
  obtain ⟨y,hy⟩:=mem_span_singleton.mp hu
  exact ⟨d,Fintype.card_pos,x,y,hx,hy.symm⟩

theorem left_return (hk:0<k) (hn:¬q∣k):
    ∃d:ℕ,0<d ∧ ∃x:A, (RingHom.ker T.l)^d=span {x} ∧ (k:A)∣x-1:=by
  obtain ⟨d,hd,x,y,hx,hy⟩:=left_span T
  let L:=span {(k:A)}
  have hl:L≠⊥:=mt (Ideal.span_singleton_eq_bot.mp) (Nat.cast_ne_zero.mpr hk.ne')
  let : Finite (A ⧸ L):=Ring.HasFiniteQuotients.finiteQuotient hl
  let ρ:=Ideal.Quotient.mk L
  have hu:IsUnit (ρ (q:A)):=by
    have hv:=Nat.gcd_eq_gcd_ab q k
    rw [(hq.out.coprime_iff_not_dvd.mpr hn).gcd_eq_one,Nat.cast_one] at hv
    have he:(1:A)=q*(Nat.gcdA q k:A)+k*(Nat.gcdB q k:A):=by exact_mod_cast hv
    have hz:ρ (k:A)=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton.mpr (dvd_refl _))
    apply IsUnit.of_mul_eq_one (ρ (Nat.gcdA q k:A))
    simpa only [map_one,map_add,map_mul,hz,zero_mul,add_zero] using congrArg ρ he.symm
  have hi:IsUnit (ρ x):=by
    have him:IsUnit (ρ x*ρ y):=by rw [←map_mul,hy,map_pow];exact hu.pow _
    exact isUnit_of_mul_isUnit_left him
  obtain ⟨u,hu⟩:=hi
  let a:=Nat.card ((A ⧸ L)ˣ)
  refine ⟨d*a,Nat.mul_pos hd Nat.card_pos,x^a,?_,?_⟩
  · rw [pow_mul,hx,span_singleton_pow]
  apply mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change ρ (x^a-1)=0
  rw [map_sub,map_pow,map_one,←hu,←Units.val_pow_eq_pow_val,
    show u^a=1 from pow_card_eq_one',Units.val_one,sub_self]

theorem return_scale {x:A} (hx:(k:A)∣x-1) (hf:Full k I H):
    reduce (span {x}) I H=scale x H:=by
  obtain ⟨b,hb⟩:=hx
  have h(y:A)(hy:y∈I):x*y-y∈H:=by
    rw [←sub_one_mul,hb,mul_assoc]
    exact hf.2 _ (I.mul_mem_left _ hy)
  ext z
  constructor
  · rintro ⟨hz,hz'⟩
    obtain ⟨y,hy,rfl⟩:=Ideal.mem_span_singleton_mul.mp hz'
    exact ⟨y,by change y∈H;simpa only [sub_sub_cancel] using H.sub_mem hz (h y hy),rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨by change x*y∈H;simpa only [sub_add_cancel] using H.add_mem (h y (hf.1 hy)) hy,
    Ideal.mem_span_singleton_mul.mpr ⟨y,hf.1 hy,rfl⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Ferry
end
