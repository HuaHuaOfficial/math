import ReceiverDuoAdjacent
import ReceiverDuoPull
import ReceiverDuoSurvivor

/-! Integral neighbor polynomials in all characteristics.  The
characteristic-two step is used only as a bridge at a fixed odd place. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

open Polynomial

theorem near_values (a:ℕ) :
    Over (x^a*(∑i:ZMod r,column r 0 a (some i) ∘ tile r none))
      (cx (aliasZ r (recess r a) (jSeries^a))):=by
  have hh:Over ((x*J)^a) (cx (jSeries^a)):=by rw [map_pow];exact jOver.pow _
  have he:=translated (r:=r) hh (recess r a)
  rw [mul_sum]
  convert he using 1
  apply sum_congr rfl
  intro i _
  funext z
  simp only [Pi.mul_apply,Pi.pow_apply,column,pow_zero,one_mul,Function.comp_apply]
  change x z^a*J (shift i z)^a=(ξ r^i.val)^recess r a*(x (shift i z)*J (shift i z))^a
  rw [x_shift,mul_assoc _ (x z),mul_pow,←mul_assoc,close,one_mul,mul_pow]

theorem all_values (r:ℕ) [hr:Fact r.Prime] (a:ℕ):
    ∃p:ℤ[X],∀z:ℍ,(∑i:Option (ZMod r),J (tile r i z)^a)=p.eval₂ (algebraMap ℤ ℂ) (J z):=by
  have htr:trace r 0 a ∘ tile r none=(column r 0 a none ∘ tile r none)+
      ∑i:ZMod r,column r 0 a (some i) ∘ tile r none:=by
    funext z
    simp only [trace,Pi.add_apply,Function.comp_apply,Finset.sum_apply,Fintype.sum_option]
  let m:=r*pole r 0 a
  have hm:a ≤ m:=by
    simpa only [m,pole,mul_zero,zero_add] using (Nat.le_mul_of_pos_left a hr.out.pos).trans
      (Nat.le_mul_of_pos_left _ hr.out.pos)
  have hn:pole r 0 a≤weight r 0 a:=by simp [pole,weight]
  have h:=((south_series (r:=r) 0 a).add
    ((Over.power_x.pow (m-a)).mul (near_values (r:=r) a)))
  rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hm,←mul_add,←htr,
    ←show cx (PowerSeries.X^(m-a))=PowerSeries.X^(m-a) by
      rw [map_pow];exact congrArg (·^(m-a)) (PowerSeries.map_X _),
    ←map_mul,←map_add] at h
  let A:=stretch r (signal r 0 a)+PowerSeries.X^(m-a)*aliasZ r (recess r a) (jSeries^a)
  have hp:=padded (l:=1) (A:=A) (pure_trace r 0 a) hn
    (by simpa only [Nat.cast_one,one_mul] using h)
  simpa only [Nat.cast_one,one_mul,trace,Finset.sum_apply,column,pow_zero] using hp

variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
  (σ:ℂ→+*F) {z:ℍ}

omit [IsUltrametricDist F] [CharZero F] in
theorem map_Jread (P:ℤ[X]) (w:ℂ):
    σ (read P w)=read P (σ w):=by
  unfold read
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>rw [eval₂_add,map_add,hp,hq,eval₂_add]
  | monomial n a =>simp [eval₂_monomial]

theorem next_value (r:ℕ) [Fact r.Prime] (h:‖σ (J z)‖≤1) (i:Option (ZMod r)):
    ‖σ (J (tile r i z))‖≤1:=by
  refine bounded_terms (fun i:Option (ZMod r)=>σ (J (tile r i z))) (fun k hk=>?_) i
  obtain ⟨P,hP⟩:=all_values r k
  have hq:=congrArg σ (hP z)
  change σ _=σ (read P (J z)) at hq
  rw [map_sum,map_Jread] at hq
  simp only [map_pow] at hq
  rw [hq]
  exact read_bound P h

theorem next_ratio (h:‖σ (J z)‖≤1) (ho:2<r) (i:Option (ZMod r)):
    ‖σ (jump r i z)‖≤1:=by
  refine bounded_terms (fun i:Option (ZMod r)=>σ (jump r i z)) (fun k hk=>?_) i
  obtain ⟨P,hP⟩:=all_moments ho k hk
  have hq:=congrArg σ (hP z)
  change σ _=σ (read P (J z)) at hq
  rw [map_sum,map_Jread] at hq
  simp only [map_pow] at hq
  rw [hq]
  exact read_bound P h

theorem across (i:Option (ZMod r)) (z:ℍ):
    ∃j:Option (ZMod r),jump r i z*jump r j (tile r i z)=(r:ℂ)^12:=by
  cases i with
  | none =>
    have he:tile r (some 0) (tile r none z)=z:=by
      apply UpperHalfPlane.ext;rw [north,south,ZMod.val_zero,Nat.cast_zero,add_zero]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr.out.ne_zero)
    refine ⟨some 0,?_⟩
    rw [jump_south,jump_north,he]
    field_simp [discriminant_ne_zero]
  | some i =>
    have he:Δ (tile r none (tile r (some i) z))=Δ z:=by
      apply moved (CuspForm.discriminant:ModularForm 𝒮ℒ 12) _ _ (i.val:ℤ)
      rw [south,north,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.out.ne_zero),Int.cast_natCast]
    refine ⟨none,?_⟩
    rw [jump_north,jump_south,he]
    field_simp [discriminant_ne_zero]

theorem minimum_ratio (h:‖σ (J z)‖≤1) (ho:2<r) (i:Option (ZMod r)):
    ‖(r:F)‖^12≤‖σ (jump r i z)‖:=by
  obtain ⟨j,hj⟩:=across i z
  have hq:=congrArg σ hj
  rw [map_mul,map_pow,map_natCast] at hq
  rw [←norm_pow,←hq,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (next_ratio σ (next_value σ r h i) ho j)

#print axioms all_values
#print axioms next_value
#print axioms next_ratio
#print axioms minimum_ratio
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! Every index-r step on which the discriminant ratio is a unit
follows the very same contracting family of rational functions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped MatrixGroups Topology Classical
open UpperHalfPlane Filter Function ModularForm EisensteinSeries Wheel Finset
local notation "Δ" => ModularForm.discriminant
local notation "CP" => PowerSeries ℂ
local notation "IP" => PowerSeries ℤ
local notation "𝕢" => Periodic.qParam
variable {r:ℕ} [hr:Fact r.Prime]

open Polynomial
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
  (σ:ℂ→+*F) {z:ℍ}

theorem lonely (h:‖σ (J z)‖≤1) (ho:2<r) (hq:‖(r:F)‖<1)
    (t:Option (ZMod r)) (ht:‖σ (jump r t z)‖=1) (i:Option (ZMod r)) (hi:i≠t):
    ‖σ (jump r i z)‖<1:=by
  let δ:=‖(r:F)‖^12
  have hp:0<δ:=pow_pos (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hr.out.ne_zero)) _
  have hl:δ<1:=pow_lt_one₀ (norm_nonneg _) hq (by decide:12≠0)
  have he:(∏j∈univ.erase t,‖σ (jump r j z)‖)=(∏_j∈univ.erase t,δ):=by
    rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,ZMod.card,
      Nat.add_sub_cancel]
    have hv:(∏j:Option (ZMod r),‖σ (jump r j z)‖)=δ^r:=by
      rw [←norm_prod,←map_prod,jumps ho,map_pow,map_pow,map_natCast,norm_pow,norm_pow]
    rw [←mul_prod_erase _ _ (mem_univ t),ht,one_mul] at hv
    exact hv
  by_contra! hs
  exact (Finset.prod_lt_prod₀ (fun _ _=>hp) (fun j _=>minimum_ratio σ h ho j)
    ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hl.trans_le hs⟩).ne he.symm

def code (r:ℕ) [Fact r.Prime] (p q:ℕ→ℤ[X]):Prop:=
  ∀k:ℕ,0<k→∀z:ℍ,
    (∑i:Option (ZMod r),jump r i z^k*J (tile r i z))-J z^r*(∑i:Option (ZMod r),jump r i z^k)=
      (r:ℂ)*read (p k) (J z) ∧
    (∑i:Option (ZMod r),jump r i z^k)=read (q k) (J z)

theorem coding (ho:2<r) : ∃p q:ℕ→ℤ[X],code r p q:=by
  have h (k:ℕ):∃p q:ℤ[X],∀hk:0<k,∀z:ℍ,
      (∑i:Option (ZMod r),jump r i z^k*J (tile r i z))-J z^r*(∑i:Option (ZMod r),jump r i z^k)=
        (r:ℂ)*read p (J z) ∧
      (∑i:Option (ZMod r),jump r i z^k)=read q (J z):=by
    by_cases hk:0<k
    · obtain ⟨p,hp⟩:=corrected ho k hk
      obtain ⟨q,hq⟩:=all_moments ho k hk
      exact ⟨p,q,fun _ z=>⟨hp z,hq z⟩⟩
    exact ⟨0,0,fun h'=>False.elim (hk h')⟩
  choose p q hp using h
  exact ⟨p,q,hp⟩

theorem fountain {p q:ℕ→ℤ[X]} (hc:code r p q) (h:‖σ (J z)‖≤1)
    (ho:2<r) (hq:‖(r:F)‖<1) (t:Option (ZMod r)) (ht:‖σ (jump r t z)‖=1):
    Spring r p q (σ (J z)) (σ (J (tile r t z))):=by
  refine sole h (fun i=>σ (jump r i z)) (fun i=>σ (J (tile r i z))) t ht
    (lonely σ h ho hq t ht) ?_ ?_
  · intro k hk
    have he:=congrArg σ (hc k hk z).1.symm
    simp only [map_sub,map_mul,map_sum,map_pow,map_natCast,map_Jread] at he
    exact he
  intro k hk
  have he:=congrArg σ (hc k hk z).2.symm
  simp only [map_sum,map_pow,map_Jread] at he
  exact he

#print axioms lonely
#print axioms coding
#print axioms fountain
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end

/-! Integrality at every odd prime, starting with the genuine dyadic
cycle of odd-index lattices and descending the two-part of the index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace DotsCurve.Center.Receiver.CM.QSeries.Ferry
open scoped Classical Topology nonZeroDivisors
open IsUltrametricDist AstraQuadraticOrder Return AxisPair.PrincipalTest Tate.DyadicMarker
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
variable {F:Type} [NormedField F] [IsUltrametricDist F] [CharZero F]
open UpperHalfPlane Wheel
variable {B H:AddSubgroup ℂ}

theorem chart_read (C:Chart B) : (cusp B)⁻¹=J C.z:=by
  have he:C.pair.lattice.toAddSubgroup=B:=AddSubgroup.ext C.pair_mem
  suffices ∀(B':AddSubgroup ℂ),B'=B→
      ∀D:Chart B', (cusp B')⁻¹=J D.z by exact this B rfl C
  intro B' e D
  have h:B'=C.pair.lattice.toAddSubgroup:=e.trans he.symm
  clear e
  subst B'
  rw [Return.chart (L:=C.pair) D,inv_div];rfl

theorem dyadic_descent (σ:ℂ→+*F) (C:Chart B)
    (h:‖σ ((cusp B)⁻¹)‖≤1) (hs:H≤B) (ht:scale 2 B≤H):
    Nonempty (Chart H) ∧ ‖σ ((cusp H)⁻¹)‖≤1:=by
  have he:scale ((2:ℕ):ℂ) B≤H:=by simpa using ht
  rcases ladder C hs he with rfl|rfl|⟨i,D,hD,_⟩
  · exact ⟨⟨C⟩,h⟩
  · have hn:((2:ℕ):ℂ)≠0:=by norm_num
    exact ⟨⟨C.scaled hn⟩,by rw [cusp_scale _ hn];exact h⟩
  rw [chart_read C] at h
  exact ⟨⟨D⟩,by rw [chart_read D,hD];exact next_value σ 2 h i⟩

variable {A:Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N:ℕ} {π:A→+*ZMod N} {f:Form p N}
    (S:DyadicAt p π) (o:Oriented A f) [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L:AddSubgroup A}

include S in
theorem present (hd:2∣N) (hm:p%8=7) (σ:ℂ→+*F) (h2:‖(2:F)‖=1)
    {k:ℕ} (hk:0<k) (hL:∀x:A,(k:A)*x∈L):
    Nonempty (Chart (L.map o.i.toAddMonoidHom)) ∧ ‖σ (invJ o L)‖≤1:=by
  induction k using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    rcases Nat.even_or_odd k with ⟨b,hb⟩|ho
    · have hp:0<b:=by omega
      let M:=L.comap (AddMonoidHom.mulLeft (2:A))
      have hm'(x:A):(b:A)*x∈M:=by
        change 2*(b*x)∈L
        simpa only [hb,Nat.cast_add,add_mul,two_mul] using hL x
      obtain ⟨⟨C⟩,hC⟩:= ih b (by omega) hp hm'
      refine dyadic_descent σ C hC ?_ ?_
      · rintro y ⟨x,hx,rfl⟩
        refine ⟨x,?_,rfl⟩
        change 2*x∈L
        rw [two_mul]
        exact L.add_mem hx hx
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨2*x,hx,?_⟩
      change o.i (2*x)=2*o.i x
      rw [map_mul,map_ofNat]
    have hz:OddSpan L:=⟨k,ho,hL⟩
    obtain ⟨c,Y,hY⟩:=OddSpan.frame o S.e hz hd
    obtain ⟨i,hi⟩:=hY.forward.lift 0
    have hC:=hY.forward.chart hi
    rw [cut_zero] at hC
    exact ⟨⟨hC⟩,odd_integral S o hd hm hz σ h2⟩

#print axioms chart_read
#print axioms dyadic_descent
#print axioms present
end DotsCurve.Center.Receiver.CM.QSeries.Ferry
end
