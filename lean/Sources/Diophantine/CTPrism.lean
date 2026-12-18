import DotsCTMirror

/-!
# A one-place square divisor suffices

A bounded square divisor at the ramified characters and the actual
two-sign product determine the order at the ordinary center. There is
no hypothesis identifying the two signs and no assumption that either
central value is nonzero.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsCT.Ink
open DotsCurve.Horizontal DotsCT.LocalTwo.Unram.Generator PowerSeries IsLocalRing
open scoped Classical
local notation "O" => ℤ_[2]
local notation "R" => Sheet O

variable {L W:R} {d n:ℕ}

theorem skew_double (F:R) : skew (skew F)=F := by
  have ha:=congrArg skew skew_X
  rw [map_mul,map_one] at ha
  have hu:skew (skew (1+X))=1+X:=by
    calc
      _= (1+X)*(skew (1+X)*skew (skew (1+X))) := by rw [←mul_assoc,skew_X,one_mul]
      _= _ := by rw [ha,mul_one]
  have hx:skew (skew X)=X:=by
    rw [map_add,map_one,map_add,map_one] at hu
    exact add_left_cancel hu
  apply PowerSeries.ext
  intro i
  induction i generalizing F with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
                skew_head,skew_head,turn_turn]
  | succ i ih =>
    obtain ⟨a,ha⟩ : (X:R) ∣ F-C (constantCoeff F) :=
      X_dvd_iff.mpr (by rw [map_sub,constantCoeff_C,sub_self])
    have he:F=X*a+C (constantCoeff F):=sub_eq_iff_eq_add.mp ha
    rw [he,map_add,map_mul,skew_C,map_add,map_mul,skew_C,hx,turn_turn,
      map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,ih]

/-- `E` is a single orientation of the removed factors and `Z` is
an integral representative of the undepleted bounded class at this
one primitive character. Even if these vanish, we do not cancel them. -/
def Price (h₂:(2:O)∈maximalIdeal O) (n:ℕ) (L P:R) : Prop :=
  ∃E Z:R, sampleAt h₂ n L ∣ sampleAt h₂ n (E*skew E*Z^2) ∧
    sampleAt h₂ n (E*Z) ∣ sampleAt h₂ n P

theorem primitive_price (h₂:(2:O)∈maximalIdeal O) {P:R}
    (hp:sampleAt h₂ n L ∣ sampleAt h₂ n P ^2) : Price h₂ n L P := by
  refine ⟨1,P,?_,by simpa only [one_mul] using dvd_refl (sampleAt h₂ n P)⟩
  simpa only [sampleAt,map_one,one_mul,map_pow] using hp

def live (h₂:(2:O)∈maximalIdeal O) (n:ℕ) : R→+*Fiber O n :=
  (bounded _).comp (tame (specialize h₂ n))

theorem representative_up_to_unit (h₂:(2:O)∈maximalIdeal O) (z:Fiber O n) :
    ∃Z:R,Associated (live h₂ n Z) z := by
  obtain ⟨k,y,h⟩:=IsLocalization.Away.surj (2:PowerSeries (RootRing O n)) z
  obtain ⟨b,hb⟩:=(PowerSeries.map_surjective _ (specialize_surj h₂ n)) y
  let V:=(swapVars O).symm b
  have hy:tame (specialize h₂ n) V=y:=by
    change PowerSeries.map (specialize h₂ n) ((swapVars O) V)=y
    rw [RingEquiv.apply_symm_apply]
    exact hb
  have hu:IsUnit (bounded (PowerSeries (RootRing O n)) 2) :=
    IsLocalization.Away.algebraMap_isUnit _
  have he:z*(bounded (PowerSeries (RootRing O n)) 2)^k=live h₂ n V:=by
    change _=bounded _ (tame (specialize h₂ n) V)
    rw [hy]
    exact h
  exact ⟨V,Associated.symm ⟨(hu.pow k).unit,he⟩⟩

theorem d2_price (h₂:(2:O)∈maximalIdeal O) {P E:R} {z D:Fiber O n}
    (hL:live h₂ n L≠0)
    (he:D ∣ live h₂ n (E*skew E))
    (hd:D2 (live h₂ n L) D z)
    (hp:live h₂ n E * z ∣ live h₂ n P) :
    Price h₂ n L P := by
  obtain ⟨Z,hZ⟩:=representative_up_to_unit h₂ z
  refine ⟨E,Z,?_,?_⟩
  · change live h₂ n L ∣ live h₂ n (E*skew E*Z^2)
    rw [map_mul,map_pow]
    exact (arithmetic_dvd hd hL).trans (mul_dvd_mul he (pow_dvd_pow_of_dvd hZ.symm.dvd 2))
  · change live h₂ n (E*Z) ∣ live h₂ n P
    rw [map_mul]
    exact (mul_dvd_mul (dvd_refl _) hZ.dvd).trans hp

theorem reflect_product (h₂:(2:O)∈maximalIdeal O) {p:I (n+1)→Tape}
    (hp:Price h₂ n L (stamp p))
    (hw:Associated (sampleAt h₂ n W)
      (sampleAt h₂ n (stamp p)*sampleAt h₂ n (stamp (fun i=>turn (p (-i)))))) :
    testMap (test X n) (L*skew L) ∣ testMap (test X n) (W^2) := by
  let A:=testMap (test (X:R) n)
  have pass {a b:R} (h:sampleAt h₂ n a ∣ sampleAt h₂ n b) : A a ∣ A b :=
    test_of_tame _ (specialize_surj h₂ n) (specialize_kernel h₂ n) h
  obtain ⟨E,Z,hz,hp⟩:=hp
  have hp':=pass hp
  have hr:=skew_divides (n:=n) (A:=E*Z) (B:=stamp p) hp'
  rw [skew_stamp] at hr
  have hw':A (stamp p*stamp (fun i=>turn (p (-i)))) ∣ A W := by
    apply pass
    unfold sampleAt
    rw [map_mul,map_mul]
    exact hw.symm.dvd
  have hw'':A (E*Z*skew (E*Z)) ∣ A W := by
    rw [map_mul] at hw' ⊢
    exact (mul_dvd_mul hp' hr).trans hw'
  have hq:=skew_divides (n:=n) (A:=L) (B:=E*skew E*Z^2) (pass hz)
  have ht:(E*skew E*Z^2)*skew (E*skew E*Z^2)=(E*Z*skew (E*Z))^2 := by
    simp only [map_mul,map_pow,skew_double]
    ring
  change A (L*skew L) ∣ A (W^2)
  rw [map_mul,map_pow]
  apply dvd_trans _ (pow_dvd_pow_of_dvd hw'' 2)
  rw [←map_pow,←ht,map_mul]
  exact mul_dvd_mul (pass hz) hq

theorem reflected_center (h:PowerSeries.map (residue O) (constantCoeff L)≠0) :
    PowerSeries.map (residue O) (constantCoeff (L*skew L)) ≠0 := by
  rw [map_mul,map_mul,skew_head]
  refine mul_ne_zero h ?_
  intro he
  have hz:edgeOrder (turn (constantCoeff L))=⊤:=order_eq_top.mpr he
  rw [turn_order] at hz
  exact h (order_eq_top.mp hz)

theorem reflected_edge (hL:edgeOrder (edge L)=d) (hW:edgeOrder (edge W)≤d) :
    EdgeComparison (L*skew L) (W^2) := by
  refine ⟨1,edge (L*skew L),edge (W^2),one_ne_zero,(one_mul _).symm,(one_mul _).symm,?_ ,?_⟩
  · rw [map_mul,edge_order_mul,skew_edge,turn_order,hL,←Nat.cast_add]
    exact ENat.natCast_ne_top _
  rw [sq,map_mul,map_mul,edge_order_mul,edge_order_mul,skew_edge,turn_order,hL]
  exact add_le_add hW hW

def ReflectedTests (h₂:(2:O)∈maximalIdeal O) (L W:R) : Prop :=
  ∀ N:ℕ,∃ n≥N,∃ p:I (n+1)→Tape,
    Price h₂ n L (stamp p) ∧
    Associated (sampleAt h₂ n W)
      (sampleAt h₂ n (stamp p)*sampleAt h₂ n (stamp (fun i=>turn (p (-i)))))

theorem reflected_integral (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (constantCoeff L)≠0)
    (he:edgeOrder (edge L)=d) (hw:edgeOrder (edge W)≤d) (ht:ReflectedTests h₂ L W) :
    ∃ q:R,IsUnit q ∧ W^2=L*skew L*q := by
  refine integral_unit h₂ (reflected_center hl) ?_ (reflected_edge he hw)
  intro N
  obtain ⟨n,hn,p,hp,hq⟩:=ht N
  exact ⟨n,hn,reflect_product h₂ hp hq⟩

theorem duplicate_cancel {a b:ℕ∞} (h:a+a=b+b) : a=b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe <;>
    simp [←Nat.cast_add] at * <;> omega

theorem reflected_order (h₂:(2:O)∈maximalIdeal O)
    (hl:PowerSeries.map (residue O) (constantCoeff L)≠0)
    (he:edgeOrder (edge L)=d) (hw:edgeOrder (edge W)≤d) (ht:ReflectedTests h₂ L W) :
    order (up (constantCoeff L))=order (up (constantCoeff W)) := by
  obtain ⟨q,hq,hz⟩:=reflected_integral h₂ hl he hw ht
  obtain ⟨u,hu,hturn⟩:=turn_associated up unit_up (constantCoeff L)
  have h:=congrArg (fun F:R=>order (up (constantCoeff F))) hz
  simp only [sq,map_mul,skew_head,hturn,order_mul,order_zero_of_isUnit hu,
    order_zero_of_isUnit ((hq.map constantCoeff).map up),zero_add,add_zero] at h
  exact duplicate_cancel h.symm

#print axioms skew_double
#print axioms primitive_price
#print axioms representative_up_to_unit
#print axioms d2_price
#print axioms reflect_product
#print axioms reflected_center
#print axioms reflected_edge
#print axioms reflected_integral
#print axioms reflected_order
end DotsCT.Ink
end
