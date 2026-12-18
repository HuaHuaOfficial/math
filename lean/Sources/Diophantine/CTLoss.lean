import DotsCTRows

/-!
# Detecting a power-of-two denominator by simultaneous horizontal tests

The factors Q_n := (1+X)^(2^n)+1 have constant term 2.  Given m
distinct primitive heights and a denominator 2^e, it is enough to
control e+1 of the signed specializations to detect the center.
No coherence of the units across heights is used.  The sheet,
the denominator and the heights may all vary with the precision.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
namespace DotsCurve.Horizontal.Loss
open PowerSeries IsLocalRing
open scoped Classical

variable {O:Type} [CommRing O] [IsDomain O] [CharZero O]
    {e i j k n d:ℕ} {A F G U V:PowerSeries O} {f:ℕ→ℕ}

omit [IsDomain O] [CharZero O] in
theorem initial (n:ℕ) : constantCoeff (test X n : PowerSeries O)=2 := by
  rw [test,map_add,map_pow,map_add,map_one,constantCoeff_X,add_zero,one_pow,one_add_one_eq_two]

omit [IsDomain O] [CharZero O] in
private theorem coeff_double (n:ℕ) (A:PowerSeries O) : coeff n (2*A)=2*coeff n A := by
  have h := coeff_C_mul n A (2:O)
  rwa [map_ofNat] at h

theorem drop_two (h:test X n ∣ 2*A) : test X n ∣ A := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨c,hc⟩ := test_residue (dvd_refl (2:PowerSeries O)) X n
  have he : X^(2^n)*r = 2*(A-c*r) := by
    linear_combination -hr-r*hc
  have hu : (2:PowerSeries O)∣r := by
    refine ⟨PowerSeries.mk (fun j=>coeff (j+2^n) (A-c*r)),PowerSeries.ext fun j=>?_⟩
    have hy := congrArg (coeff (j+2^n)) he
    rw [coeff_X_pow_mul,coeff_double] at hy
    rw [coeff_double,coeff_mk,hy]
  obtain ⟨x,hx⟩ := hu
  refine ⟨x,mul_left_cancel₀ (show (2:PowerSeries O)≠0 by
    intro hz
    have hq := congrArg constantCoeff hz
    rw [map_ofNat,map_zero] at hq
    exact (by norm_num : (2:O)≠0) hq) ?_⟩
  rw [hr,hx]
  ring

theorem peel (hij:i<j) (hi:F-2^(e+1)*U=test X i*G)
    (hj:test X j∣F-2^(e+1)*V) :
    ∃ W:PowerSeries O,constantCoeff W=0 ∧ test X j∣G-2^e*W := by
  obtain ⟨s,hs⟩ := hj
  obtain ⟨c,hc⟩ := test_nested (X:PowerSeries O) hij
  have h₀ : constantCoeff c=0 := by
    have h := congrArg constantCoeff hc
    rw [map_add,map_mul,initial,initial,map_ofNat] at h
    exact (mul_eq_zero.mp (add_right_cancel (h.symm.trans (zero_add _).symm))).resolve_left
      (by norm_num : (2:O)≠0)
  refine ⟨c*(U-V),by rw [map_mul,h₀,zero_mul],drop_two ⟨G-c*s, ?_⟩⟩
  rw [pow_succ'] at hi hs
  linear_combination c*hi-c*hs-G*hc

theorem zero_center (hf:StrictMono f)
    (h:∀i<e+1,∃U:PowerSeries O,constantCoeff U=0 ∧ test X (f i)∣F-2^e*U) :
    (2:O)^(e+1)∣constantCoeff F := by
  induction e generalizing f F with
  | zero =>
    obtain ⟨U,hu,r,hr⟩ := h 0 (by omega)
    refine ⟨constantCoeff r,?_⟩
    have hx := congrArg constantCoeff hr
    norm_num [map_sub,map_mul,hu,initial] at hx ⊢
    exact hx
  | succ e ih =>
    obtain ⟨U,hu,r,hr⟩ := h 0 (by omega)
    have h₀ : ∀i<e+1,∃V:PowerSeries O,constantCoeff V=0 ∧ test X (f (i+1))∣r-2^e*V := by
      intro i hi
      obtain ⟨V,_,hv⟩ := h (i+1) (by omega)
      exact peel (hf (Nat.zero_lt_succ i)) hr hv
    obtain ⟨v,hv⟩ := ih (f:=fun i=>f (i+1)) (fun _ _ h=>hf (Nat.succ_lt_succ h)) h₀
    refine ⟨v,?_⟩
    have hx := congrArg constantCoeff hr
    rw [map_sub,map_mul,hu,mul_zero,sub_zero,map_mul,initial,hv] at hx
    rw [pow_succ' (2:O) (e+1),hx,mul_assoc]

variable [IsDiscreteValuationRing O]

theorem unit_center (h₂:(2:O)∈maximalIdeal O) (hf:StrictMono f)
    (h:∀i<e+1,∃U:PowerSeries O,IsUnit U ∧ test X (f i)∣F-2^e*U) :
    ∃ u:O,IsUnit u ∧ constantCoeff F=2^e*u := by
  obtain ⟨U,hu,r,hr⟩ := h 0 (by omega)
  have h₀ : (2:O)^e∣constantCoeff r := by
    cases e with
    | zero => simp
    | succ e =>
      apply zero_center (f:=fun i=>f (i+1)) (fun _ _ h=>hf (Nat.succ_lt_succ h))
      intro i hi
      obtain ⟨V,_,hv⟩ := h (i+1) (by omega)
      exact peel (hf (Nat.zero_lt_succ i)) hr hv
  obtain ⟨v,hv⟩ := h₀
  have hunit : IsUnit (constantCoeff U+2*v) := by
    by_contra hc
    have h' : residue O (constantCoeff U+2*v)=0 :=
      (residue_eq_zero_iff _).mpr hc
    rw [map_add,map_mul,(residue_eq_zero_iff _).mpr h₂,zero_mul,add_zero] at h'
    have hv : ¬IsUnit (constantCoeff U) := (residue_eq_zero_iff _).mp h'
    exact hv (isUnit_iff_constantCoeff.mp hu)
  refine ⟨_,hunit,?_⟩
  have hx := congrArg constantCoeff hr
  rw [map_sub,map_mul,map_pow,map_ofNat,map_mul,initial,hv] at hx
  linear_combination hx


private theorem strip (h:test X n∣X*A) : test X n∣A := by
  obtain ⟨v,hv⟩ := h
  have hc := congrArg constantCoeff hv
  rw [map_mul,map_mul,constantCoeff_X,initial,zero_mul] at hc
  obtain ⟨w,hw⟩ := X_dvd_iff.mpr ((mul_eq_zero.mp hc.symm).resolve_left (by norm_num : (2:O)≠0))
  refine ⟨w,mul_left_cancel₀ X_ne_zero ?_⟩
  rw [hv,hw,mul_left_comm]

theorem strip_power (h:test X n∣X^d*A) : test X n∣A := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (strip h)

theorem eigenunit (h₂:Irreducible (2:O)) (hd:d<2^n) (hF:edgeOrder F=d) :
    ∃ u:PowerSeries O, IsUnit u ∧ test X n∣F-X^d*u := by
  rw [edgeOrder,order_eq_nat] at hF
  let t : PowerSeries O := PowerSeries.mk (fun i=>coeff (i+d) F)
  have ht : IsUnit (constantCoeff t) := by
    have he : constantCoeff t=coeff d F := by
      simp only [←coeff_zero_eq_constantCoeff,t,coeff_mk,zero_add]
    rw [he]
    by_contra hh
    exact hF.1 (by rw [coeff_map]; exact (residue_eq_zero_iff _).mpr hh)
  have ha : PowerSeries.map (residue O) (F-X^d*t)=0 := by
    ext i
    rw [coeff_map,map_sub]
    by_cases hi:i<d
    · rw [map_zero,(X_pow_dvd_iff.mp (dvd_mul_right (X^d) t)) i hi,sub_zero,←coeff_map]
      exact hF.2 i hi
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
    rw [hj,add_comm d j,coeff_X_pow_mul]
    simp only [t,coeff_mk,sub_self,map_zero]
  obtain ⟨a,ha⟩ := (lift_kernel (residue O) (residue_kernel h₂) _).mp ha
  rw [map_ofNat] at ha
  obtain ⟨c,hc⟩ := test_residue (dvd_refl (2:PowerSeries O)) X n
  have hu : IsUnit c := by
    have h₀ := congrArg constantCoeff hc
    rw [initial,map_add,map_pow,constantCoeff_X,zero_pow (by positivity : (2:ℕ)^n≠0),
      zero_add,map_mul,map_ofNat] at h₀
    have hc' : constantCoeff c=1 := mul_left_cancel₀ (by norm_num : (2:O)≠0)
      (h₀.symm.trans (mul_one _).symm)
    rw [isUnit_iff_constantCoeff,hc']
    exact isUnit_one
  obtain ⟨b,hb⟩ := (show c ∣ a from hu.dvd)
  refine ⟨t-X^(2^n-d)*b,?_,b,?_⟩
  · rw [isUnit_iff_constantCoeff,map_sub,map_mul,map_pow,constantCoeff_X,
      zero_pow (by omega : 2^n-d≠0),zero_mul,sub_zero]
    exact ht
  rw [hb] at ha
  rw [mul_sub,←mul_assoc,←pow_add,Nat.add_sub_of_le hd.le]
  linear_combination ha-b*hc

theorem quotient (h₂:Irreducible (2:O)) (hd:d<2^n) (hL:edgeOrder U=d)
    (hF:edgeOrder F=d) (hu:test X n∣V-U*A) (hv:test X n∣V-2^e*F) :
    ∃ y:PowerSeries O, IsUnit y ∧ test X n∣A-2^e*y := by
  obtain ⟨u,⟨u₀,rfl⟩,s,hs⟩ := eigenunit h₂ hd hL
  obtain ⟨v,hv',t,ht⟩ := eigenunit h₂ hd hF
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,hc⟩ := hv
  have he : X^d*((u₀:PowerSeries O)*A-2^e*v)=
      test X n*(c-b-s*A+2^e*t) := by
    linear_combination hc-hb-A*hs+2^e*ht
  obtain ⟨w,hw⟩ := strip_power (A := (u₀:PowerSeries O)*A-2^e*v) (n:=n) (d:=d) ⟨_,he⟩
  refine ⟨↑u₀⁻¹*v,(u₀⁻¹).isUnit.mul hv',↑u₀⁻¹*w,?_⟩
  linear_combination (↑u₀⁻¹:PowerSeries O)*hw - A*(Units.inv_mul u₀)


variable {L W:Sheet O} {W₀:PowerSeries O}

private theorem factors {π:Sheet O}
    (h:Transverse π X L) (hf:StrictMono f)
    (hc:∀i<k,belongs (test X (f i)) L W) :
    ∃ Q:Sheet O,constantCoeff Q=2^k ∧
      (∀i<k,test X (f i)∣Q) ∧ belongs Q L W := by
  induction k generalizing f W with
  | zero => exact ⟨1,by simp,by simp,1*W,0,by ring⟩
  | succ k ih =>
    obtain ⟨a,b,he⟩ := hc 0 (by omega)
    have hs : StrictMono (fun i:ℕ=>f (i+1)) := fun _ _ hij=>hf (Nat.succ_lt_succ hij)
    have h' (i:ℕ) (hi:i<k) : belongs (test X (f (i+1))) L a := by
      obtain ⟨c,y,hg⟩ := hc (i+1) (by omega)
      exact h.cancel_test (hf (Nat.zero_lt_succ i)) ⟨c,y-b,by linear_combination hg-he⟩
    obtain ⟨Q,hQ,hx,u,v,ha⟩ := ih hs h'
    refine ⟨Q*test X (f 0),?_,?_,u,b+test X (f 0)*v,?_⟩
    · rw [map_mul,hQ,initial,pow_succ]
    · rintro (_|i) hi
      · exact dvd_mul_left _ _
      exact dvd_mul_of_dvd_left (hx i (by omega)) _
    linear_combination he + test X (f 0)*ha

/-- e need not be bounded independently of k. -/
def priced (L:Sheet O) (W₀:PowerSeries O) (d:ℕ) : Prop :=
  ∀ k:ℕ,d<k → ∃ (e:ℕ) (W:Sheet O) (f:ℕ→ℕ),StrictMono f ∧
    (∀i<k+e,testMap (test X (f i)) L∣testMap (test X (f i)) W) ∧
    (∀i<e+1,d<2^(f i) ∧ ∃ F:PowerSeries O,edgeOrder F=d ∧
      test X (f i)∣edge W-2^e*F) ∧
    ∃ u:PowerSeries O,IsUnit u ∧ (2:PowerSeries O)^(k+e)∣2^e*W₀*u-constantCoeff W

theorem clear_denominators (h₂:Irreducible (2:O))
    (hs:PowerSeries.map (residue O) (constantCoeff L)≠0)
    (hl:edgeOrder (edge L)=d) (h:priced L W₀ d) : blocks L W₀ d := by
  have ht : Prime (2:PowerSeries O) := by
    have h' := lift_prime (residue O) (residue_kernel h₂) h₂.ne_zero
    simpa only [map_ofNat] using h'
  have hh : ¬(2:PowerSeries O)∣constantCoeff L := by
    intro hd
    apply hs
    apply (lift_kernel _ (residue_kernel h₂) _).mpr
    rwa [map_ofNat]
  have htr := power_transverse (PowerSeries.map (residue O))
    (lift_kernel _ (residue_kernel h₂))
    (fun h => h₂.ne_zero (C_injective (h.trans (map_zero C).symm)))
    (by rw [map_ofNat])
    ⟨1,by rw [pow_one,map_ofNat]⟩ hs
  intro k hk
  obtain ⟨e,W,f,hf,hdiv,hvalue,u,hu,t,ha⟩ := h k hk
  have h₀ (i:ℕ) (hi:i<k+e) : belongs (test X (f i)) L W := by
    obtain ⟨z,hz⟩ := clear_test (hdiv i hi)
    exact htr.satTwoPow hz
  obtain ⟨Q,hQ,hx,r,b,hb⟩ := factors htr hf h₀
  have hread : ∀i<e+1,∃U:PowerSeries O,IsUnit U ∧ test X (f i)∣edge b-2^e*U := by
    intro i hi
    obtain ⟨h₁,F,hF,h₂'⟩ := hvalue i hi
    refine quotient h₂ h₁ hl hF ?_ h₂'
    have hp := map_dvd edge (hx i (by omega))
    have htest : edge (test X (f i):Sheet O)=test X (f i) := by
      simp only [test,edge,map_add,map_pow,map_one,map_X]
    rw [htest] at hp
    rw [hb,map_add,map_mul,map_mul,add_sub_cancel_right]
    exact dvd_mul_of_dvd_left hp _
  obtain ⟨c,hc,hv⟩ := unit_center h₂.not_isUnit hf hread
  rw [hb,map_add,map_mul,map_mul,hQ,pow_add] at ha
  have he : constantCoeff L*constantCoeff b=2^e*(W₀*u-2^k*(t+constantCoeff r)) := by
    linear_combination -ha
  obtain ⟨y,hy⟩ := ht.pow_dvd_of_dvd_mul_left e hh ⟨_,he⟩
  rw [edge,constant_map,hy,map_mul,map_pow,map_ofNat] at hv
  have hy' : IsUnit y := isUnit_iff_constantCoeff.mpr
    ((mul_left_cancel₀ (pow_ne_zero e (by norm_num : (2:O)≠0)) hv).symm ▸ hc)
  rw [hy,mul_left_comm (constantCoeff L)] at he
  have hp := mul_left_cancel₀ (pow_ne_zero e ht.ne_zero) he
  obtain ⟨v,hv⟩ := hy'
  rw [←hv] at hp
  refine ⟨L,id,strictMono_id,fun _ _=>dvd_refl _,hl.le,u*↑v⁻¹,hu.mul (v⁻¹).isUnit,
    (t+constantCoeff r)*↑v⁻¹,?_⟩
  linear_combination -(↑v⁻¹:PowerSeries O)*hp + constantCoeff L*(Units.mul_inv v)

end DotsCurve.Horizontal.Loss

#print axioms DotsCurve.Horizontal.Loss.drop_two
#print axioms DotsCurve.Horizontal.Loss.peel
#print axioms DotsCurve.Horizontal.Loss.zero_center
#print axioms DotsCurve.Horizontal.Loss.unit_center
#print axioms DotsCurve.Horizontal.Loss.eigenunit
#print axioms DotsCurve.Horizontal.Loss.quotient
#print axioms DotsCurve.Horizontal.Loss.clear_denominators
end