import DotsRamShadow

/-! A single unramified polynomial at multiple shifted arguments. Neither
its coefficients nor the degree allowances are chosen one height at a
time. Inversion is forced by just one unit test, including at the centre. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

variable {V:Type} {t:V→ℤ} {x:V→K₂}

def draw (t:V→ℤ) (x:V→K₂) : Poly →+* (V→K₂) where
  toFun P v := ev (t v) (x v) P
  map_zero' := funext (fun _=>map_zero _)
  map_one' := funext (fun _=>map_one _)
  map_add' P Q := funext (fun _=>map_add _ P Q)
  map_mul' P Q := funext (fun _=>map_mul _ P Q)

def packet (t:V→ℤ) (x:V→K₂) := (intPoly.map (draw t x)).topologicalClosure

theorem at_poly (t:V→ℤ) (x:V→K₂) {P:Poly} (hp:P∈intPoly) :
    (fun v=>ev (t v) (x v) P)∈packet t x :=
  (intPoly.map (draw t x)).le_topologicalClosure ⟨P,hp,rfl⟩

theorem constant_wire (t:V→ℤ) (x:V→K₂) {a:D} (h:a∈coeffs) :
    (fun v=>a (t v))∈packet t x := by
  simpa only [ev_C] using at_poly t x (C_int h)

theorem at_X (t:V→ℤ) (x:V→K₂) : x∈packet t x := by
  simpa only [ev_X] using at_poly t x X_int

theorem limit_packet {F:ℕ→V→K₂} {f:V→K₂} (h:∀n,F n∈packet t x)
    (hf:∀v,Tendsto (fun n=>F n v) atTop (𝓝 (f v))) : f∈packet t x :=
  (intPoly.map (draw t x)).isClosed_topologicalClosure.mem_of_tendsto
    (tendsto_pi_nhds.mpr hf) (Eventually.of_forall h)

variable {f:V→K₂}

theorem packet_bound (hx:∀v,‖x v‖<1) (h:f∈packet t x) (v:V) : ‖f v‖≤1 := by
  have hs : (intPoly.map (draw t x):Set (V→K₂)) ⊆ {g| ‖g v‖≤1} := by
    rintro _ ⟨P,hp,rfl⟩
    exact eval_bound hp _ (hx v).le
  exact closure_minimal hs (isClosed_le (continuous_apply v).norm continuous_const) h

private theorem origin_le {P:Poly} (hp:P∈intPoly) (i:ℤ) {y:K₂} (hy:‖y‖<1) :
    ‖ev i y P-P.coeff 0 i‖≤‖y‖ := by
  have hd : X^1 ∣ P-C (P.coeff 0) := by rw [pow_one,X_dvd_iff];simp
  simpa only [map_sub,ev_C,pow_one] using
    eval_tail (intPoly.sub_mem hp (C_int (mem_poly.mp hp _))) hd i hy.le

theorem packet_change (hx:∀v,‖x v‖<1) (h:f∈packet t x) (v w:V) :
    ‖f v‖ ≤ max ‖x v‖ (max ‖x w‖ ‖f w‖) := by
  let S := {g:V→K₂| ‖g v‖ ≤ max ‖x v‖ (max ‖x w‖ ‖g w‖)}
  have hc : IsClosed S := isClosed_le (continuous_apply v).norm
    (continuous_const.max (continuous_const.max (continuous_apply w).norm))
  have hs : (intPoly.map (draw t x):Set (V→K₂)) ⊆ S := by
    rintro _ ⟨P,hp,rfl⟩
    change ‖ev (t v) (x v) P‖ ≤ max ‖x v‖ (max ‖x w‖ ‖ev (t w) (x w) P‖)
    rw [←sub_add_cancel (ev (t v) (x v) P) (P.coeff 0 (t v))]
    apply add_norm_le ((origin_le hp _ (hx v)).trans (le_max_left _ _))
    rw [all_norm (mem_poly.mp hp _) (t v) (t w)]
    refine le_trans ?_ (le_max_right _ _)
    conv_lhs => rw [←sub_add_cancel (P.coeff 0 (t w)) (ev (t w) (x w) P)]
    apply add_norm_le _ (le_max_right _ _)
    rw [norm_sub_rev]
    exact (origin_le hp _ (hx w)).trans (le_max_left _ _)
  exact closure_minimal hs hc h

theorem packet_unit (hx:∀v,‖x v‖<1) (h:f∈packet t x) (w:V) (hu:‖f w‖=1)
    (v:V) : ‖f v‖=1 := by
  by_contra hn
  exact (packet_change hx h w v).not_gt
    ((max_lt (hx w) (max_lt (hx v) ((packet_bound hx h v).lt_of_ne hn))).trans_eq hu.symm)

private theorem near_origin (hx:∀v,‖x v‖<1) (h:f∈packet t x) (w:V) :
    ∃ a:D,a∈coeffs ∧ ∀v, ‖f v-a (t v)‖<1 := by
  have hp : ∃ P:Poly, P∈intPoly ∧ ‖f w-ev (t w) (x w) P‖<1 := by
    by_contra! hb
    let S := {g:V→K₂| 1≤‖f w - g w‖}
    have hs : (intPoly.map (draw t x):Set (V→K₂)) ⊆ S := by
      rintro _ ⟨P,hP,rfl⟩
      exact hb P hP
    have hu : 1≤‖f w-f w‖ := closure_minimal hs
      (isClosed_le continuous_const (continuous_const.sub (continuous_apply w)).norm) h
    norm_num at hu
  obtain ⟨P,hP,hpw⟩ := hp
  have hc := mem_poly.mp hP 0
  have hw : ‖f w-P.coeff 0 (t w)‖<1 := by
    rw [←sub_add_sub_cancel (f w) (ev (t w) (x w) P) (P.coeff 0 (t w))]
    exact (norm_add_le_max _ _).trans_lt (max_lt hpw ((origin_le hP _ (hx w)).trans_lt (hx w)))
  refine ⟨_,hc,fun v=>?_⟩
  exact (packet_change hx ((packet t x).sub_mem h (constant_wire t x hc)) v w).trans_lt
    (max_lt (hx v) (max_lt (hx w) hw))

theorem packet_inv (hx:∀v,‖x v‖<1) (h:f∈packet t x) (w:V)
    (hu:‖f w‖=1) : f⁻¹∈packet t x := by
  obtain ⟨a,ha,hc⟩ := near_origin hx h w
  have he : ∀i,‖a i‖=1 := by
    intro i
    rw [all_norm ha i (t w)]
    by_contra hn
    have ht := (bound ha (t w)).lt_of_ne hn
    have hh := (norm_add_le_max _ _).trans_lt (max_lt (hc w) ht)
    rw [sub_add_cancel,hu] at hh
    exact lt_irrefl _ hh
  let b (v:V) := (a (t v))⁻¹
  have hb : b∈packet t x := constant_wire t x (inverse ha he)
  let u : V→K₂ := 1 - f*b
  have hl : u∈packet t x := (packet t x).sub_mem (packet t x).one_mem
    ((packet t x).mul_mem h hb)
  let F (n:ℕ) := b * ∑ i∈Finset.range n,u^i
  apply limit_packet (F:=F) (fun n=>(packet t x).mul_mem hb
    ((packet t x).sum_mem (fun i _=>(packet t x).pow_mem hl i)))
  intro v
  have hn : a (t v)≠0 := norm_pos_iff.mp (by rw [he];exact one_pos)
  have hd : ‖u v‖<1 := by
    change ‖1-f v*(a (t v))⁻¹‖<1
    rw [show 1-f v*(a (t v))⁻¹=(a (t v)-f v)*(a (t v))⁻¹ by rw [sub_mul,mul_inv_cancel₀ hn],
      norm_mul,norm_inv,he,inv_one,mul_one,norm_sub_rev]
    exact hc v
  have hn' : f v≠0 := norm_pos_iff.mp (by rw [packet_unit hx h w hu v];exact one_pos)
  have hh (n:ℕ) : F n v=(f v)⁻¹*(1-u v^n) := by
    simp only [F,Pi.mul_apply,Finset.sum_apply,Pi.pow_apply]
    rw [←mul_right_inj' hn',mul_inv_cancel_left₀ hn',←mul_assoc,
      show f v*b v= -(u v-1) by change _= -(1-f v*b v-1);ring]
    rw [neg_mul,mul_comm (u v-1),geom_sum_mul,neg_sub]
  simp only [hh,Pi.inv_apply]
  have hlim := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hd)
  simpa only [sub_zero,mul_one] using
    (tendsto_const_nhds (x:=(f v)⁻¹)).mul ((tendsto_const_nhds (x:=(1:K₂))).sub hlim)

theorem packet_poly {p:Poly} (hp:p∈intPoly) (h:f∈packet t x) (j:ℤ) :
    (fun v=>ev (t v+j) (f v) p)∈packet t x := by
  change draw (fun v=>t v+j) f p∈packet t x
  rw [p.as_sum_range_C_mul_X_pow,map_sum]
  refine (packet t x).sum_mem (fun l _=>?_)
  rw [map_mul,map_pow]
  apply (packet t x).mul_mem
  · change (fun v=>ev (t v+j) (f v) (C (p.coeff l)))∈packet t x
    simp only [ev_C]
    exact constant_wire t x (shift j (mem_poly.mp hp l))
  apply (packet t x).pow_mem
  change (fun v=>ev (t v+j) (f v) X)∈packet t x
  simp only [ev_X]
  exact h

theorem packet_view {c u:D} {P:ℕ→Poly} (hp:Train c u P) (h:f∈packet t x)
    (j:ℤ) (hf:∀v,‖f v‖<1) : (fun v=>view P (t v+j) (f v))∈packet t x :=
  limit_packet (fun n=>packet_poly (hp.jet n).good h j)
    (fun v=>hp.tends (t v+j) (hf v))

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.packet_inv
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.packet_view

end


/-! Common normalisation at the ordinary centre and along the vertical
children. The dyadic direction at the centre is explicitly Right. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open AstraQuadraticOrder Ideal IsUltrametricDist
local notation "K₂" => ℂ_[2]
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    [Ring.HasFiniteQuotients A] [Fact p.Prime]
    {L : AddSubgroup A}


open Return AxisPair.PrincipalTest Wire

def screen {K:Type} [Field K] (x:K) := x/(1+256*x)^3

theorem screen_map {K F:Type} [Field K] [Field F] (e:K→+*F) (x:K) :
    e (screen x)=screen (e x) := by
  simp only [screen,map_div₀,map_pow,map_add,map_one,map_mul,map_ofNat]

private theorem back_screen {x:ℂ} (h:x≠0) : screen (x⁻¹)=((x+256)^3/x^2)⁻¹ := by
  rw [screen,show 1+256*x⁻¹=(x+256)/x by field_simp,div_pow,div_div_eq_mul_div,
    inv_div,show x⁻¹*x^3=x^2 by field_simp]

private theorem child_screen (x:ℂ) : screen (x/4096)=x/(x+16)^3 := by
  rw [screen,show 1+256*(x/4096)=(x+16)/16 by ring,div_pow,div_div_eq_mul_div,
    show x/4096*16^3=x by ring]

theorem vertical (hd:2∣N) (h:OddSpan L) (u:ℤ_[2]ˣ) {k:ℕ} (hk:0<k) :
    cusp ((cut L (Cross o S.e u) k).map o.i.toAddMonoidHom)=screen (Seed o L S.e u k) := by
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  cases k with
  | zero => omega
  | succ k => rw [Seed,child_screen]; exact (hY.up u.isUnit).detect k

theorem horizontal (hd:2∣N) (hm:p%8=7) (h:OddSpan L) (j:ℕ) :
    cusp ((cut L (Right o S.e) j).map o.i.toAddMonoidHom)=
      screen ((Jcut o L (Right o S.e) j)⁻¹) := by
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  let J := Jcut o L (Right o S.e)
  have hn (i:ℕ) : J i≠0 := div_ne_zero (hY.forward.nonzero _) (hY.forward.nonzero _)
  rw [back_screen (hn _)]
  cases j with
  | zero =>
    rw [cut_zero,←horizontal_j S o hd hm h]
    simp only [invJ,inv_inv]
  | succ j =>
    rw [hY.forward.detect j]
    have he : J (j+1)^2=J j*((J j+48)*J (j+1)+4096) := hY.forward.next j
    have h' : (J j+16)^3/J j = (J (j+1)+256)^3/J (j+1)^2 := by
      rw [div_eq_div_iff (hn _) (pow_ne_zero _ (hn _))]
      linear_combination (4096-J j*J (j+1))*he
    change J j/(J j+16)^3=((J (j+1)+256)^3/J (j+1)^2)⁻¹
    rw [←h',inv_div]

theorem horizontal_chart (hd:2∣N) (hm:p%8=7) (h:OddSpan L)
    {σ:ℂ→+*K₂} {c:ℤ→K₂} (hc:Wire.Centre c)
    (hz:c 0=(σ (Jcut o L (Right o S.e) 0))⁻¹) (j:ℕ) :
    σ (cusp ((cut L (Right o S.e) j).map o.i.toAddMonoidHom))=screen (c j) := by
  obtain ⟨m,hp,hp'⟩ := period S o hd hm h
  obtain ⟨a,Y,hY⟩ := OddSpan.frame o S.e h hd
  let d := Fintype.card (ClassGroup A)*m
  let r := j+1
  let D := Dcut o L (Right o S.e)
  let x := fun i:ℕ=>σ (Jcut o L (Right o S.e) i)
  have hl : j<d*r := lt_of_lt_of_le (Nat.lt_succ_self j)
    (Nat.le_mul_of_pos_left r (Nat.mul_pos Fintype.card_pos hp))
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show d*r≠0 by omega)
  change d*r=k+1 at hk
  let y := S.y^(m*r)
  have hy : S.y ≠ 0 := right_ne_zero_of_mul
    (show S.α*S.y≠0 from by rw [S.norm];exact pow_ne_zero _ (by norm_num))
  have fy : o.i y ≠ 0 :=
    fun e => pow_ne_zero _ hy (o.inj (e.trans (map_zero _).symm))
  have hs (i:ℕ) : D (k+1+i)*(o.i y)^12=D i := by
    rw [←hk];exact hp' r i
  have hs0 : D (k+1)*(o.i y)^12=D 0 := hs 0
  have he : x (k+1)=x 0 := by
    apply congrArg σ
    change D (k+1)/D (k+1+1)=D 0/D 1
    rw [←hs0,←hs 1,mul_div_mul_right _ _ (pow_ne_zero 12 fy)]
  have hub := follow (x:=x) hc hz (fun i=>(hY.forward.next i).map σ) he j (by omega)
  rw [horizontal S o hd hm h,screen_map,map_inv₀,
    show c (j:ℤ)=(σ (Jcut o L (Right o S.e) j))⁻¹ from eq_inv_of_mul_eq_one_right hub]

end DotsCurve.Center.Receiver.CM.Tate.DyadicMarker
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.vertical
#print axioms DotsCurve.Center.Receiver.CM.Tate.DyadicMarker.horizontal_chart
