import ReciprocalSums.DescentCohomology.CTFrobField
import ReciprocalSums.DescentCohomology.CTRadius
/-!
The coefficients are in the actual fixed field of the kernel on all odd roots.
A primitive 2e-th root minus one has norm 2^(-1/e).  In degrees < e each
nonzero term therefore has a distinct norm, since the coefficient field
has no norm strictly between 1/2 and 1.  Translation by one loses nothing.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate (add_norm_le)
open IsUltrametricDist ReciprocalSums.Selmer Polynomial
open scoped Classical
local notation "K₂" => ℂ_[2]
local notation "A₂" => PadicAlgCl 2

private theorem radii_unique {e i j:ℕ} {t:K₂}
    (he:0<e) (ht:‖t‖^e=1/2) (hi:i<j) (hj:j<e)
    {a b:L} (h:‖toC a*t^i‖=‖toC b*t^j‖) (hb:0<‖toC b*t^j‖) : False := by
  have hp:0<‖t‖:=lt_of_le_of_ne (norm_nonneg _) (fun h₀=>by
    rw [←h₀,zero_pow he.ne'] at ht
    norm_num at ht)
  have hl:‖t‖<1:=by
    by_contra! h₀
    have h₁:=one_le_pow₀ (n:=e) h₀
    linarith
  rw [norm_mul,norm_pow,norm_mul,norm_pow] at h
  have hb':0<‖toC b‖:=norm_pos_iff.mpr (left_ne_zero_of_mul (norm_pos_iff.mp hb))
  have heq : ‖toC (a/b)‖=‖t‖^(j-i) := by
    rw [map_div₀,norm_div,div_eq_iff hb'.ne']
    apply mul_right_cancel₀ (pow_ne_zero i hp.ne')
    rw [h,mul_comm (_^_) ‖toC b‖,mul_assoc,←pow_add,Nat.sub_add_cancel hi.le]
  have hu:=pow_lt_one₀ hp.le hl (show j-i≠0 by omega)
  obtain ⟨g,hg⟩:=arithmetic_frob
  have ha:=(real_lift hg).small (a/b) (heq.trans_lt hu)
  rw [heq,←ht] at ha
  exact (pow_lt_pow_right_of_lt_one₀ hp hl (show j-i<e by omega)).not_ge ha

private theorem low_bound {e:ℕ} {t:K₂} (he:0<e) (ht:‖t‖^e=1/2)
    (P:L[X]) (hd:P.natDegree<e) (i:ℕ) :
    ‖toC (P.coeff i)‖ ≤ 2*‖P.eval₂ toC t‖ := by
  let s:=Finset.range (P.natDegree+1)
  let v:=fun j:ℕ=>toC (P.coeff j)*t^j
  have hsum : P.eval₂ toC t=∑j∈s,v j := by rw [eval₂_eq_sum_range]
  by_cases ha : P.coeff i=0
  · rw [ha,map_zero,norm_zero]; positivity
  have hi:i∈s:=Finset.mem_range.mpr (Nat.lt_succ_of_le
    (le_of_not_gt (fun h=>ha (coeff_eq_zero_of_natDegree_lt h))))
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image s (fun j=>‖v j‖) ⟨i,hi⟩
  have hp:0<‖t‖:=lt_of_le_of_ne (norm_nonneg _) (fun h₀=>by
    rw [←h₀,zero_pow he.ne'] at ht
    norm_num at ht)
  have hl:‖t‖<1:=by
    by_contra! h₀
    have h₁:=one_le_pow₀ (n:=e) h₀
    linarith
  have hk':0<‖v k‖:=(norm_pos_iff.mpr (show v i≠0 from
    mul_ne_zero ((map_ne_zero_iff toC toC.injective).mpr ha)
      (pow_ne_zero _ (norm_pos_iff.mp hp)))).trans_le (hmax i hi)
  have hgt (j:ℕ) (hj:j∈s) (hn:j≠k) : ‖v j‖<‖v k‖ := by
    apply lt_of_le_of_ne (hmax j hj)
    intro h
    have bound (a:ℕ) (ha:a∈s):a<e:=lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) hd
    rcases lt_or_gt_of_ne hn with hjk|hkj
    · exact radii_unique he ht hjk (bound _ hk) h hk'
    exact radii_unique he ht hkj (bound _ hj) h.symm (hk'.trans_eq h.symm)
  rw [hsum,IsNonarchimedean.apply_sum_eq_of_lt v isNonarchimedean_norm norm_neg hk hgt]
  have hv:=hmax i hi
  change ‖toC (P.coeff i)*t^i‖≤_ at hv
  rw [norm_mul,norm_pow] at hv
  have hx:1/2≤‖t‖^i:=by
    rw [←ht]
    exact pow_le_pow_of_le_one hp.le hl.le
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd.le)
  linarith [mul_le_mul_of_nonneg_left hx (norm_nonneg (toC (P.coeff i)))]

private theorem shift_bound (P:L[X]) (B:ℝ) (hB:0≤B)
    (h : ∀i, ‖toC (P.coeff i)‖≤B) (j:ℕ) :
    ‖toC ((taylor (-1) P).coeff j)‖≤B := by
  rw [taylor_coeff,eval_eq_sum_range,map_sum]
  suffices ∀s:Finset ℕ, ‖∑i∈s,toC ((hasseDeriv j P).coeff i * (-1)^i)‖≤B from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,norm_zero] using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply add_norm_le _ ih
    rw [hasseDeriv_coeff,map_mul,map_mul,map_natCast,map_pow,map_neg,map_one,
      norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K₂ _)).trans (h _)

theorem coeff_bound {e:ℕ} {ζ:K₂} (he:0<e) (hr:‖ζ-1‖^e=1/2)
    (P:L[X]) (h:P.natDegree<e) (i:ℕ) :
    ‖toC (P.coeff i)‖ ≤ 2*‖P.eval₂ toC ζ‖ := by
  have hv:=low_bound he hr (taylor 1 P) (by rwa [natDegree_taylor])
  have ht: (taylor 1 P).eval₂ toC (ζ-1) = P.eval₂ toC ζ := by
    rw [taylor_apply,eval₂_comp,eval₂_add,eval₂_X,eval₂_C,map_one,sub_add_cancel]
  rw [ht] at hv
  have hd:=shift_bound _ _ (by positivity) hv i
  rw [taylor_taylor,neg_add_cancel,taylor_zero] at hd
  exact hd

theorem inverse_bound {n:ℕ} {ζ:K₂} (hr : ‖ζ-1‖^(2^(n+1):ℕ) = 1/2)
    (a:Fin (2^(n+1))→L) (i:Fin (2^(n+1))) :
    ‖toC (a i)‖ ≤ 2*‖∑ j, toC (a j)*ζ^j.val‖ := by
  let P:L[X]:=∑ j,C (a j)*Polynomial.X^j.val
  have hd:P.natDegree<2^(n+1):=by
    have he : 0<(2:ℕ)^(n+1):=by positivity
    suffices P.natDegree≤2^(n+1)-1 by omega
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le (a j) (Polynomial.X^j.val)).trans (by rw [natDegree_X_pow];omega)
  have hc:P.coeff i.val=a i := by
    unfold P
    rw [finsetSum_coeff]
    simp [coeff_C_mul_X_pow,Fin.ext_iff.symm]
  have hl:=coeff_bound (by positivity) hr P hd i.val
  rw [hc] at hl
  simpa only [P,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X] using hl

private theorem half_power {n:ℕ} {ζ:A₂}
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) : ζ^(2^(n+1):ℕ)= -1 := by
  have h : (ζ^(2^(n+1):ℕ))^2=1:=by
    rw [←pow_mul,←pow_succ]
    exact hζ.pow_eq_one
  refine (sq_eq_one_iff.mp h).resolve_left ?_
  exact mt (hζ.pow_eq_one_iff_dvd _).mp (Nat.not_dvd_of_pos_of_lt
    (by positivity) (pow_lt_pow_right₀ (by decide : 1<(2:ℕ)) (by omega)))

theorem radius {n:ℕ} {ζ:A₂} (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    ‖evaluate2 ζ-1‖^(2^(n+1):ℕ)=1/2 := by
  have ht:=hζ.map_of_injective evaluate2.injective
  have hd:=ReciprocalSums.EllipticCurves.Horizontal.dyadic_radius (n:=n+1)
    (AddChar.zmodChar_primitive_of_primitive_root _ ht)
  have hh:=AddChar.zmodChar_apply' ht.pow_eq_one 1
  rw [Nat.cast_one,pow_one] at hh
  rw [hh] at hd
  exact hd

theorem cyclotomic_minpoly {n:ℕ} {ζ:A₂} (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) :
    minpoly L ζ=Polynomial.X^(2^(n+1):ℕ)+1 := by
  let P:L[X]:=minpoly L ζ
  have hi:IsIntegral L ζ:=Algebra.IsIntegral.isIntegral ζ
  have hp:P.Monic:=minpoly.monic hi
  have he : P.eval₂ toC (evaluate2 ζ)=0 := by
    have h:=congrArg evaluate2 (minpoly.aeval L ζ)
    rw [aeval_def,eval₂_eq_sum_range,map_sum,map_zero] at h
    simp only [map_mul,map_pow] at h
    rw [eval₂_eq_sum_range]
    exact h
  have hd:2^(n+1)≤P.natDegree := by
    by_contra! hh
    have hu:=coeff_bound (by positivity) (radius hζ) P hh P.natDegree
    rw [coeff_natDegree,hp.leadingCoeff,map_one,norm_one,he,norm_zero] at hu
    norm_num at hu
  rw [←C_1]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hp (monic_X_pow_add_C _ (by positivity))
  · apply minpoly.dvd
    rw [map_add,map_pow,aeval_X,aeval_C,map_one,half_power hζ,neg_add_cancel]
  rwa [natDegree_X_pow_add_C]

theorem spin {n:ℕ} {ζ:A₂}
    (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ)) (w:ℕ) (hw:Odd w) :
    ∃g:Γ ℚ_[2],g∈inertia ∧ g ζ=ζ^w := by
  let _ : IsAlgClosure L A₂:=⟨inferInstance,inferInstance⟩
  have ht:IsIntegral L ζ:=Algebra.IsIntegral.isIntegral ζ
  have hv : aeval (ζ^w) (minpoly L ζ)=0 := by
    rw [cyclotomic_minpoly hζ,map_add,map_pow,aeval_X,map_one,←pow_mul,
      mul_comm w,pow_mul,half_power hζ,hw.neg_pow,one_pow,neg_add_cancel]
  obtain ⟨g,hg⟩:=minpoly.exists_algEquiv_of_root' ht.isAlgebraic hv
  refine ⟨g.restrictScalars ℚ_[2],?_,hg⟩
  intro j hj z hz
  have h:z∈L:=in_L.mpr (fun σ hσ=>hσ j hj z hz)
  exact g.commutes (⟨z,h⟩:L)

end ReciprocalSums.DescentCohomology.LocalTwo.Unram
