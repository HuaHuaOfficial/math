import DotsRamJet
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

def readAt (i:ℤ) : D →+* K₂ where
  toFun x := x i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ev (i:ℤ) (x:K₂) : Poly →+* K₂ := eval₂RingHom (readAt i) x
@[simp] theorem ev_C (i:ℤ) (x:K₂) (a:D) : ev i x (C a)=a i := by
  change eval₂ (readAt i) x (C a)=_
  rw [eval₂_C];rfl
@[simp] theorem ev_X (i:ℤ) (x:K₂) : ev i x X=x := by
  change eval₂ (readAt i) x X=_
  rw [eval₂_X]

theorem ev_φ (i:ℤ) (x:K₂) (P:Poly) :
    ev i x (φ P)= ev (i+1) (2*x+x^2) P := by
  have he : (ev i x).comp φ=ev (i+1) (2*x+x^2) := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply,φ_C,ev_C,step_apply]
    simp only [RingHom.comp_apply,φ_X,map_add,map_mul,map_pow,map_ofNat,ev_X]
  exact DFunLike.congr_fun he P

variable {P:Poly} {x y:K₂}

private theorem weighted {J:Type} (s:Finset J) (f:J→K₂) {r:ℝ}
    (hr:0≤r) (h:∀j,‖f j‖≤r) : ‖∑ j∈s,f j‖≤r := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,norm_zero];exact hr
  | @insert j s hj ih => rw [Finset.sum_insert hj];exact add_norm_le (h j) ih

theorem eval_bound (hp:P∈intPoly) (i:ℤ) (hx:‖x‖≤1) : ‖ev i x P‖≤1 := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum]
  apply weighted _ _ zero_le_one
  intro j
  rw [map_mul,ev_C,map_pow,ev_X,norm_mul,norm_pow]
  exact mul_le_one₀ (bound (mem_poly.mp hp j) i) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem eval_tail (hp:P∈intPoly) {n:ℕ} (hv:X^n∣P) (i:ℤ) (hx:‖x‖≤1) :
    ‖ev i x P‖≤‖x‖^n := by
  obtain ⟨Q,rfl⟩ := hv
  have hq : Q∈intPoly := mem_poly.mpr (fun j=>by
    rw [←coeff_X_pow_mul Q n j];exact mem_poly.mp hp _)
  rw [map_mul,map_pow,ev_X,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (eval_bound hq i hx)

theorem eval_lip (hp:P∈intPoly) (i:ℤ) (hx:‖x‖≤1) (hy:‖y‖≤1) :
    ‖ev i x P-ev i y P‖ ≤ ‖x-y‖ := by
  rw [P.as_sum_range_C_mul_X_pow,map_sum,map_sum,← Finset.sum_sub_distrib]
  apply weighted _ _ (norm_nonneg _)
  intro j
  simp only [map_mul,ev_C,map_pow,ev_X,←mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (bound (mem_poly.mp hp j) i)).trans ?_
  induction j with
  | zero => rw [pow_zero,pow_zero,sub_self,norm_zero];exact norm_nonneg _
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact near_mul (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx) hy ih le_rfl

theorem strict (hp:P∈intPoly) (i:ℤ) (hx:‖x‖<1) (hy:‖y‖<1) (hn:x≠y) :
    ‖x^2*ev i x P-y^2*ev i y P‖ < ‖x-y‖ := by
  have hxy := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have ht : ‖x+y‖<1 := (norm_add_le_max _ _).trans_lt (max_lt hx hy)
  rw [show x^2*ev i x P-y^2*ev i y P=(x^2-y^2)*ev i x P+y^2*(ev i x P-ev i y P) by ring]
  refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul,sq_sub_sq,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (eval_bound hp i hx.le)).trans_lt
      (mul_lt_of_lt_one_left hxy ht)
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (eval_lip hp i hx.le hy.le) (by positivity)).trans_lt
    (mul_lt_of_lt_one_left hxy (by
      rw [sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hy))

theorem isometry (hp:P∈intPoly) (i:ℤ) (ht:‖P.coeff 1 i‖=1)
    (hx:‖x‖<1) (hy:‖y‖<1) : ‖ev i x P-ev i y P‖=‖x-y‖ := by
  by_cases hn : x=y
  · rw [hn,sub_self,sub_self]
  let R := P-(C (P.coeff 0)+C (P.coeff 1)*X)
  have hr : R∈intPoly := intPoly.sub_mem hp (intPoly.add_mem (C_int (mem_poly.mp hp _))
    (intPoly.mul_mem (C_int (mem_poly.mp hp _)) X_int))
  have hd : X^2∣R := by
    rw [X_pow_dvd_iff]
    intro j hj
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl <;> simp [R]
  obtain ⟨Q,hq⟩ := hd
  rw [hq] at hr
  have hint : Q∈intPoly := mem_poly.mpr (fun j=>by
    rw [←coeff_X_pow_mul Q 2 j];exact mem_poly.mp hr _)
  have ha (u:K₂) :
      ev i u P=P.coeff 0 i+P.coeff 1 i*u +u^2*ev i u Q := by
    have e := congrArg (ev i u) hq
    simp only [R,map_sub,map_add,map_mul,map_pow,ev_C,ev_X] at e
    linear_combination e
  rw [ha x,ha y,show P.coeff 0 i+P.coeff 1 i*x +x^2*ev i x Q -
    (P.coeff 0 i+P.coeff 1 i*y +y^2*ev i y Q) =
    P.coeff 1 i * (x-y) + (x^2*ev i x Q-y^2*ev i y Q) by ring]
  have hs := strict hint i hx hy hn
  have hu : ‖P.coeff 1 i * (x-y)‖ = ‖x-y‖ := by rw [norm_mul,ht,one_mul]
  have he := hs.trans_eq hu.symm
  rw [norm_add_eq_max_of_norm_ne_norm he.ne',max_eq_left he.le,hu]

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.ev_φ
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.isometry

end

set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

open Polynomial hiding coeffs
local notation "Poly" => Polynomial D

structure Train (c t:D) (P:ℕ→Poly) : Prop where
  jet : ∀ n,Jet c t (P n) (n+2)
  chain : ∀ n,X^(n+2)∣P (n+1)-P n

variable {c t:D} {P:ℕ→Poly}

theorem Centre.train (hc:Centre c) :
    ∃ (t:D) (p:ℕ→Poly), (∀i,‖t i‖=1) ∧ Train c t p := by
  obtain ⟨t,ht,hu,hs⟩ := hc.tangent
  have h (n:ℕ) (r:{p:Poly // Jet c t p (n+2)}) :
      ∃ q:{p:Poly // Jet c t p ((n+1)+2)}, X^(n+2)∣q.val-r.val := by
    obtain ⟨e,_,he⟩ := r.property.next hc (by omega)
    exact ⟨⟨_,he⟩,by dsimp only;rw [add_sub_cancel_left];exact dvd_mul_left _ _⟩
  choose nextP hdiv using h
  let p (n:ℕ) : {p:Poly // Jet c t p (n+2)} :=
    Nat.rec (motive:=fun j=>{p:Poly // Jet c t p (j+2)})
      ⟨_,hc.base ht hs⟩ nextP n
  exact ⟨t,fun n=>(p n).val,hu,fun n=>(p n).property,fun n=>hdiv n (p n)⟩

def view (P:ℕ→Poly) (i:ℤ) (x:K₂) : K₂ :=
  limUnder atTop (fun n=>ev i x (P n))

variable {x y:K₂}

theorem Train.tends (h:Train c t P) (i:ℤ) (hx:‖x‖<1) :
    Tendsto (fun n=>ev i x (P n)) atTop (𝓝 (view P i x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_dist_le_of_summable (fun n=>‖x‖^n) (fun n=>?_)
    (summable_geometric_of_lt_one (norm_nonneg _) hx)
  rw [dist_comm,dist_eq_norm,←map_sub]
  exact (eval_tail (intPoly.sub_mem (h.jet _).good (h.jet _).good)
    (h.chain n) i hx.le).trans (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))

theorem Train.begins (h:Train c t P) (i:ℤ) : view P i 0=c i := by
  apply tendsto_nhds_unique (h.tends i (by norm_num : ‖(0:K₂)‖<1))
  have he (n:ℕ) : ev i 0 (P n)=c i := by
    have hx : X∣P n-C c := X_dvd_iff.mpr (by rw [coeff_sub,(h.jet n).apex];simp)
    obtain ⟨Q,hq⟩ := hx
    have hs := congrArg (ev i 0) hq
    simpa only [map_sub,map_mul,ev_C,ev_X,zero_mul,sub_eq_zero] using hs
  simp only [he]
  exact tendsto_const_nhds

theorem Train.norm (h:Train c t P) (hu:∀i,‖t i‖=1)
    (i:ℤ) (hx:‖x‖<1) (hy:‖y‖<1) : ‖view P i x - view P i y‖=‖x-y‖ := by
  apply tendsto_nhds_unique (((h.tends i hx).sub (h.tends i hy)).norm)
  have he (n:ℕ) : ‖ev i x (P n)-ev i y (P n)‖=‖x-y‖ :=
    isometry (h.jet n).good i (by rw [(h.jet n).unit];exact hu i) hx hy
  simp only [he]
  exact tendsto_const_nhds

theorem forward_bound (hx:‖x‖<1) : ‖2*x+x^2‖<1 := by
  refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul,two_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans_lt hx
  rw [sq,norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx.le).trans_lt hx

theorem Train.equation (h:Train c t P) (i:ℤ) (hx:‖x‖<1) :
    let y := view P (i+1) (2*x+x^2)
    view P i x ^2=y*(1+(48+4096*y)*view P i x) := by
  let f := fun n=>ev i x (defect (P n))
  have ht : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _=>norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx)
    intro n
    obtain ⟨_,Q,hq,he⟩ := phi_integral (h.jet n).good
    have hg : defect (P n)∈intPoly := by
      rw [he];exact intPoly.mul_mem (ofNat_mem intPoly 2) hq
    exact (eval_tail hg (h.jet n).order i hx.le).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hx.le (by omega))
  have hs := h.tends i hx
  have hy := h.tends (i+1) (forward_bound hx)
  dsimp only
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique _ ht
  simp only [f,defect,map_sub,map_pow,map_mul,map_one,map_ofNat,map_add,ev_φ]
  exact (hs.pow 2).sub (hy.mul (tendsto_const_nhds.add
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hy)).mul hs)))

theorem conjugate {p:ℕ} {z:K₂} (hz:DyadicMarker.Fingerprint p z) :
    ∃ (P:ℕ→Poly) (c t:D), Centre c ∧ c 0=z⁻¹ ∧ (∀i,‖t i‖=1) ∧ Train c t P := by
  obtain ⟨c,hc,hz'⟩ := centre hz
  obtain ⟨t,P,ht,hp⟩ := hc.train
  exact ⟨P,c,t,hc,hz',ht,hp⟩

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.conjugate
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Train.equation
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.Train.norm
