import Conjectures.Erdos.ProgressionsPort.G0031
import Conjectures.Erdos.ProgressionsPort.G0032
import Conjectures.Erdos.ProgressionsPort.G0033

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Dynamics.JointPivotProfileBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem normalizedFiberErrorConstant_le_exp (j d : ℕ) {G U V R H b : ℝ} (K : ℝ≥0)
    (hb : 0 ≤ b) (_hG0 : 0 ≤ G) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hV : V ≤ Real.exp b)
    (hR : R ≤ Real.exp b) (hH : H ≤ Real.exp b) (hK : (K : ℝ) ≤ Real.exp b) :
    normalizedFiberErrorConstant j d G U V R H K ≤
      Real.exp ((j : ℝ)^2 + (j + 4) * b + (j + 2*d) * (b + 4) + 4) := by
  have hone : 1 ≤ Real.exp b := Real.one_le_exp_iff.mpr hb
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbox : 2 * R + 2 ≤ Real.exp (b + 4) := by
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left hfour (Real.exp_pos b).le]
  have htwor : 2 * R ≤ Real.exp (b + 4) := by linarith
  have hmax : max 1 (U * V) ≤ Real.exp (2*b) := by
    apply max_le
    · exact Real.one_le_exp_iff.mpr (by positivity)
    · calc
        _ ≤ Real.exp b * Real.exp b := mul_le_mul hU hV hV0 (Real.exp_pos b).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
  let F := (j : ℝ)^2 + (j + 4) * b + (j + 2*d) * (b + 4)
  have hfirst : integerFiberErrorConstant j d G U V R K ≤ Real.exp F := by
    unfold integerFiberErrorConstant
    calc
      _ ≤ Real.exp b * (Real.exp ((j : ℝ)^2) * (Real.exp b)^j) *
          (Real.exp (b + 4))^d * Real.exp b * Real.exp (2*b) := by
        gcongr
        exact factorial_le_exp_sq j
      _ = Real.exp ((j : ℝ)^2 + (j + 4)*b + d*(b+4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        simp only [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp F := Real.exp_le_exp.mpr (by dsimp [F]; nlinarith [Nat.cast_nonneg j (α := ℝ), Nat.cast_nonneg d (α := ℝ)])
  have hsecond : (G * (j.factorial * U ^ j) * H * (2*R)^d) *
      ((2*R+2)^(j+d) * K) ≤ Real.exp F := by
    calc
      _ ≤ (Real.exp b * (Real.exp ((j : ℝ)^2) * (Real.exp b)^j) * Real.exp b *
          (Real.exp (b+4))^d) * ((Real.exp (b+4))^(j+d) * Real.exp b) := by
        gcongr
        exact factorial_le_exp_sq j
      _ = Real.exp ((j : ℝ)^2 + (j+3)*b + (j+2*d)*(b+4)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        simp only [← Real.exp_add]
        push_cast
        congr 1
        ring
      _ ≤ Real.exp F := Real.exp_le_exp.mpr (by dsimp [F]; nlinarith)
  change 2 * integerFiberErrorConstant j d G U V R K +
    2 * (G * (j.factorial * U ^ j) * H * (2*R)^d) * ((2*R+2)^(j+d) * K) ≤ _
  calc
    _ ≤ 4 * Real.exp F := by linarith
    _ ≤ Real.exp F * Real.exp 4 := by nlinarith [Real.exp_pos F]
    _ = _ := by rw [← Real.exp_add]

theorem coefficientComparisonConstant_le_exp (j d : ℕ) {G U V R H C b : ℝ} (K : ℝ≥0)
    (hb : 0 ≤ b) (hG0 : 0 ≤ G) (hU0 : 0 ≤ U) (hV0 : 0 ≤ V) (hR0 : 0 ≤ R) (hH0 : 0 ≤ H)
    (hC0 : 0 ≤ C) (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hV : V ≤ Real.exp b)
    (hR : R ≤ Real.exp b) (hH : H ≤ Real.exp b) (hK : (K : ℝ) ≤ Real.exp b) (hC : C ≤ Real.exp b) :
    normalizedFiberErrorConstant j d G U V R H K * (j.factorial * C^j) ≤
      Real.exp (2*(j : ℝ)^2 + (2*j+4)*b + (j+2*d)*(b+4) + 4) := by
  have he := normalizedFiberErrorConstant_le_exp j d K hb hG0 hU0 hV0 hR0 hH0 hG hU hV hR hH hK
  have hd : (j.factorial : ℝ) * C^j ≤ Real.exp ((j : ℝ)^2 + j*b) := by
    calc
      _ ≤ Real.exp ((j : ℝ)^2) * (Real.exp b)^j := by gcongr; exact factorial_le_exp_sq j
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  calc
    _ ≤ Real.exp ((j : ℝ)^2 + (j+4)*b + (j+2*d)*(b+4) + 4) *
        Real.exp ((j : ℝ)^2 + j*b) := mul_le_mul he hd (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def affineProfileLogBound (n : ℕ) (t : ℝ) : ℝ :=
  n + (probabilityProfileLipschitz : ℝ) + (n + 1) * t

theorem affineProfileLogBound_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ affineProfileLogBound n t := by
  unfold affineProfileLogBound
  positivity

theorem profileWidthPower_le_exp (n : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (hi : δ⁻¹ ≤ Real.exp t) : δ⁻¹ ^ n ≤ Real.exp ((n : ℝ) * t) := by
  calc
    _ ≤ (Real.exp t)^n := by gcongr
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem affineProductProfileLip_le_exp (I : Type*) [Fintype I]
    {δ : ℝ≥0} {t : ℝ} (hi : (δ : ℝ)⁻¹ ≤ Real.exp t) :
    (affineProductProfileLip I δ : ℝ) ≤ Real.exp (affineProfileLogBound (Fintype.card I) t) := by
  have hn : (Fintype.card I : ℝ) ≤ Real.exp (Fintype.card I : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I : ℝ)]
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (probabilityProfileLipschitz : ℝ) := by
    linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
  simp only [affineProductProfileLip, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_inv]
  calc
    _ ≤ Real.exp (Fintype.card I : ℝ) * Real.exp (probabilityProfileLipschitz : ℝ) *
        (Real.exp t)^(Fintype.card I + 1) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [affineProfileLogBound, Nat.cast_add, Nat.cast_one]

theorem affineProductProfile_cap_le_exp (n : ℕ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 0 ≤ t) (hi : δ⁻¹ ≤ Real.exp t) :
    δ⁻¹ ^ n ≤ Real.exp (affineProfileLogBound n t) := by
  apply (profileWidthPower_le_exp n hδ hi).trans
  apply Real.exp_le_exp.mpr
  unfold affineProfileLogBound
  nlinarith [NNReal.coe_nonneg probabilityProfileLipschitz, Nat.cast_nonneg n (α := ℝ)]

noncomputable def affineCoefficientCommonBudget (n d : ℕ) (b t : ℝ) : ℝ :=
  b + d + affineProfileLogBound n t

theorem affineCoefficientCommonBudget_nonneg (n d : ℕ) {b t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ affineCoefficientCommonBudget n d b t := by
  unfold affineCoefficientCommonBudget
  positivity [affineProfileLogBound_nonneg n ht]

theorem affineCoefficientCommonBudget_bounds (n d : ℕ) {b t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    b ≤ affineCoefficientCommonBudget n d b t ∧
    affineProfileLogBound n t ≤ affineCoefficientCommonBudget n d b t ∧
    (d : ℝ) + b ≤ affineCoefficientCommonBudget n d b t := by
  have hf := affineProfileLogBound_nonneg n ht
  unfold affineCoefficientCommonBudget
  constructor
  · linarith [Nat.cast_nonneg d (α := ℝ)]
  constructor <;> linarith [Nat.cast_nonneg d (α := ℝ)]

theorem affineCoefficientConstants_le_exp (j d : ℕ) (J : Type*) [Fintype J]
    {δ : ℝ≥0} (hδ : 0 < δ) {G U C R b t : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hG0 : 0 ≤ G) (hU0 : 0 ≤ U) (hC0 : 0 ≤ C) (hR0 : 0 ≤ R)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b)
    (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b) :
    let B := affineCoefficientCommonBudget (Fintype.card J) d b t
    normalizedFiberErrorConstant j d G U ((d : ℝ) * C) R
        ((δ : ℝ)⁻¹ ^ Fintype.card J) (affineProductProfileLip J δ) *
        (j.factorial * C^j) ≤
      Real.exp (2*(j : ℝ)^2 + (2*j+4)*B + (j+2*d)*(B+4) + 4) := by
  dsimp only
  let B := affineCoefficientCommonBudget (Fintype.card J) d b t
  have hB : 0 ≤ B := affineCoefficientCommonBudget_nonneg _ _ hb ht
  have hbounds := affineCoefficientCommonBudget_bounds (Fintype.card J) d hb ht
  have hbB : Real.exp b ≤ Real.exp B := Real.exp_le_exp.mpr hbounds.1
  have hfB : Real.exp (affineProfileLogBound (Fintype.card J) t) ≤ Real.exp B :=
    Real.exp_le_exp.mpr hbounds.2.1
  have hd : (d : ℝ) * C ≤ Real.exp B := by
    calc
      _ ≤ Real.exp (d : ℝ) * Real.exp b := by
        gcongr
        linarith [Real.add_one_le_exp (d : ℝ)]
      _ = Real.exp ((d : ℝ) + b) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hbounds.2.2
  exact coefficientComparisonConstant_le_exp j d (affineProductProfileLip J δ)
    hB hG0 hU0 (by positivity) hR0 (by positivity) hC0
    (hG.trans hbB) (hU.trans hbB) hd (hR.trans hbB)
    ((affineProductProfile_cap_le_exp (Fintype.card J) (show (0 : ℝ) < δ from hδ) ht hi).trans hfB)
    ((affineProductProfileLip_le_exp J hi).trans hfB) (hC.trans hbB)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem inverseJacobian_le_exp {I : Type*} [Fintype I]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) {P : ℝ}
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ Real.exp P) :
    inverseJacobian A ≤ Real.exp ((Fintype.card I : ℝ)^2+Fintype.card I*P) := by
  classical
  apply (inverseJacobian_le_norm_bound A hA).trans
  calc
    _ ≤ Real.exp ((Fintype.card I : ℝ)^2)*(Real.exp P)^Fintype.card I := by
      gcongr
      exact factorial_le_exp_sq _
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

theorem pivotKernelCap_le_exp {I : Type*} [Fintype I] (J : Type*) [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (R H : ℝ≥0) {P Q : ℝ}
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ Real.exp P)
    (hR : (R : ℝ) ≤ Real.exp P) (hH : (H : ℝ) ≤ Real.exp Q) :
    (pivotKernelCap J A R H : ℝ) ≤
      Real.exp ((Fintype.card I : ℝ)^2+Fintype.card I*P+Q+Fintype.card J*(P+1)) := by
  have hJ := inverseJacobian_le_exp A hA
  have hJ0 := (inverseJacobian_pos A).le
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2R : 2*(R : ℝ) ≤ Real.exp (P+1) := by
    calc
      _ ≤ Real.exp 1*Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  change inverseJacobian A*(H : ℝ)*(2*(R : ℝ))^Fintype.card J ≤ _
  calc
    _ ≤ Real.exp ((Fintype.card I : ℝ)^2+Fintype.card I*P)*Real.exp Q*
        (Real.exp (P+1))^Fintype.card J := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]

theorem pivotKernelLip_le_exp {I : Type*} [Fintype I] (J : Type*) [Fintype J]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (R K : ℝ≥0) {P Q : ℝ}
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ Real.exp P)
    (hR : (R : ℝ) ≤ Real.exp P) (hK : (K : ℝ) ≤ Real.exp Q) :
    (pivotKernelLip J A R K : ℝ) ≤
      Real.exp ((Fintype.card I : ℝ)^2+(Fintype.card I+1)*P+Q+Fintype.card J*(P+1)) := by
  have hcap := pivotKernelCap_le_exp J A R K hA hR hK
  change (pivotKernelCap J A R K : ℝ)*‖A.symm.toContinuousLinearMap‖ ≤ _
  calc
    _ ≤ Real.exp ((Fintype.card I : ℝ)^2+Fintype.card I*P+Q+Fintype.card J*(P+1))*Real.exp P := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

noncomputable def pivotProfileLog (j n m : ℕ) (P T : ℝ) : ℝ :=
  (j : ℝ)^2+(j+1)*P+affineProfileLogBound m (T+P)+n*(P+1)

theorem pivotProfileLog_nonneg (j n m : ℕ) {P T : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T) :
    0 ≤ pivotProfileLog j n m P T := by
  have := affineProfileLogBound_nonneg m (add_nonneg hT hP)
  unfold pivotProfileLog
  positivity

theorem scaledWidth_inverse_le_exp (t δ : ℝ≥0) {T P : ℝ}
    (ht : (t : ℝ)⁻¹ ≤ Real.exp T) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp P) :
    ((t*δ : ℝ≥0) : ℝ)⁻¹ ≤ Real.exp (T+P) := by
  simp only [NNReal.coe_mul, mul_inv_rev]
  calc
    _ ≤ Real.exp P*Real.exp T := by gcongr
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem pivotProfile_regularity_le_exp {I : Type*} [Fintype I]
    (J U : Type*) [Fintype J] [Fintype U]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (R t δ : ℝ≥0) (ht : 0 < t) (hδ : 0 < δ)
    {P T : ℝ} (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hA : ‖A.symm.toContinuousLinearMap‖ ≤ Real.exp P) (hR : (R : ℝ) ≤ Real.exp P)
    (htT : (t : ℝ)⁻¹ ≤ Real.exp T) (hδP : (δ : ℝ)⁻¹ ≤ Real.exp P) :
    (pivotKernelCap J A R ((t*δ)⁻¹^Fintype.card U) : ℝ) ≤
      Real.exp (pivotProfileLog (Fintype.card I) (Fintype.card J) (Fintype.card U) P T) ∧
    (pivotKernelLip J A R (affineProductProfileLip U (t*δ)) : ℝ) ≤
      Real.exp (pivotProfileLog (Fintype.card I) (Fintype.card J) (Fintype.card U) P T) := by
  have hi := scaledWidth_inverse_le_exp t δ htT hδP
  have hwidth : 0 < ((t*δ : ℝ≥0) : ℝ) := by exact_mod_cast mul_pos ht hδ
  have hcap : (((t*δ)⁻¹^Fintype.card U : ℝ≥0) : ℝ) ≤
      Real.exp (affineProfileLogBound (Fintype.card U) (T+P)) := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv] using
      affineProductProfile_cap_le_exp (Fintype.card U) hwidth (add_nonneg hT hP) hi
  have hlip := affineProductProfileLip_le_exp U hi
  constructor
  · apply (pivotKernelCap_le_exp J A R _ hA hR hcap).trans
    apply Real.exp_le_exp.mpr
    unfold pivotProfileLog
    nlinarith
  · exact pivotKernelLip_le_exp J A R _ hA hR hlip

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {D : Type*} [Fintype D] {O J : D → Type*}
  [∀ d, Fintype (O d)] [∀ d, Fintype (J d)]

noncomputable def jointPivotProfileLog (s : ∀ d, O d ↪ J d) (P T : ℝ) : ℝ :=
  ∑ d, pivotProfileLog (Fintype.card (O d)) (Fintype.card (UnselectedColumn (s d)))
    (Fintype.card (J d)) P T

theorem jointPivotProfileLog_nonneg (s : ∀ d, O d ↪ J d) {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) : 0 ≤ jointPivotProfileLog s P T :=
  Finset.sum_nonneg (fun d _ => pivotProfileLog_nonneg (Fintype.card (O d))
    (Fintype.card (UnselectedColumn (s d))) (Fintype.card (J d)) hP hT)

theorem pivotProfileLog_le_joint (s : ∀ d, O d ↪ J d) {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T) (d : D) :
    pivotProfileLog (Fintype.card (O d)) (Fintype.card (UnselectedColumn (s d)))
      (Fintype.card (J d)) P T ≤ jointPivotProfileLog s P T := by
  unfold jointPivotProfileLog
  exact Finset.single_le_sum (fun e _ => pivotProfileLog_nonneg (Fintype.card (O e))
    (Fintype.card (UnselectedColumn (s e))) (Fintype.card (J e)) hP hT) (Finset.mem_univ d)

theorem jointPivotProfile_regularity (s : ∀ d, O d ↪ J d)
    (A : ∀ d, (O d → ℝ) ≃L[ℝ] (O d → ℝ)) (R δ : D → ℝ≥0)
    (t : ℝ≥0) (ht : 0 < t) (hδ : ∀ d, 0 < δ d) {P T : ℝ}
    (hP : 0 ≤ P) (hT : 0 ≤ T)
    (hA : ∀ d, ‖(A d).symm.toContinuousLinearMap‖ ≤ Real.exp P)
    (hR : ∀ d, (R d : ℝ) ≤ Real.exp P)
    (htT : (t : ℝ)⁻¹ ≤ Real.exp T) (hδP : ∀ d, (δ d : ℝ)⁻¹ ≤ Real.exp P) :
    let C : ℝ≥0 := ⟨Real.exp (jointPivotProfileLog s P T), Real.exp_nonneg _⟩
    1 ≤ C ∧ ∀ d,
      pivotKernelCap (UnselectedColumn (s d)) (A d) (R d) ((t*δ d)⁻¹^Fintype.card (J d)) ≤ C ∧
      pivotKernelLip (UnselectedColumn (s d)) (A d) (R d) (affineProductProfileLip (J d) (t*δ d)) ≤ C := by
  dsimp only
  constructor
  · exact_mod_cast Real.one_le_exp_iff.mpr (jointPivotProfileLog_nonneg s hP hT)
  · intro d
    have hs := pivotProfile_regularity_le_exp (UnselectedColumn (s d)) (J d)
      (A d) (R d) t (δ d) ht (hδ d) hP hT (hA d) (hR d) htT (hδP d)
    have he := Real.exp_le_exp.mpr (pivotProfileLog_le_joint s hP hT d)
    constructor
    · exact_mod_cast hs.1.trans he
    · exact_mod_cast hs.2.trans he

theorem jointDensityLip_le_exp (d : ℕ) (B : ℝ) :
    (d : ℝ)*Real.exp B*(Real.exp B)^d ≤ Real.exp (d+(d+1)*B) := by
  have hd : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  calc
    _ ≤ Real.exp d*Real.exp B*(Real.exp B)^d := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeParameterCoverBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def externalNetMesh (L : ℝ≥0) (ε : ℝ) : ℝ := ε / (3 * (L + 1))

theorem externalNetMesh_pos (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : 0 < externalNetMesh L ε := by
  unfold externalNetMesh
  positivity

theorem externalNetMesh_error (L M : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    ε / 3 + M * externalNetMesh M ε + L * externalNetMesh L ε ≤ ε := by
  have hterm (K : ℝ≥0) : K * externalNetMesh K ε ≤ ε / 3 := by
    unfold externalNetMesh
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (K + 1))]
    nlinarith [K.coe_nonneg]
  linarith [hterm M, hterm L]

theorem externalNetMesh_inverse_bound (L : ℝ≥0) {ε p : ℝ}
    (hε : 0 < ε) (hp : 0 ≤ p) (hL : (L : ℝ) ≤ Real.exp p) (hinv : 1 / ε ≤ Real.exp p) :
    1 / externalNetMesh L ε ≤ Real.exp (2 * p + 7) := by
  have hone : 1 ≤ Real.exp p := Real.one_le_exp hp
  have hseven : (6 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
  calc
    1 / externalNetMesh L ε = 3 * (L + 1) * (1 / ε) := by unfold externalNetMesh; field_simp
    _ ≤ 3 * (Real.exp p + Real.exp p) * Real.exp p := by gcongr
    _ = 6 * Real.exp (2 * p) := by rw [two_mul, Real.exp_add]; ring
    _ ≤ Real.exp 7 * Real.exp (2 * p) := mul_le_mul_of_nonneg_right hseven (Real.exp_nonneg _)
    _ = Real.exp (2 * p + 7) := by rw [← Real.exp_add, add_comm]

theorem boxCoverCount_dimension_bound (d : ℕ) (K : ℝ≥0) {B ε p : ℝ}
    (hB0 : 0 ≤ B) (hε : 0 < ε) (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p)
    (hB : B ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) (hinv : 1 / ε ≤ Real.exp p) :
    (((boxCoverMeshCount B K ε + 1) ^ d : ℕ) : ℝ) ≤ Real.exp (p * (3 * p + 4)) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (3 * p + 4)) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (boxCoverMeshCount_add_one_le_exp K hB0 hε hp hB hK hinv) d
    _ = Real.exp ((d : ℝ) * (3 * p + 4)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (by positivity))

theorem exists_externalTestNet_size_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (NO NR dA dZ : ℕ) (KA KZ : ℝ≥0) {BA BZ εA εZ p : ℝ},
      0 ≤ p → 0 ≤ BA → 0 ≤ BZ → 0 < εA → 0 < εZ →
      (NO : ℝ) ≤ Real.exp p → (NR : ℝ) ≤ Real.exp p → (dA : ℝ) ≤ p → (dZ : ℝ) ≤ p →
      BA ≤ Real.exp p → BZ ≤ Real.exp p → (KA : ℝ) ≤ Real.exp p → (KZ : ℝ) ≤ Real.exp p →
      1 / εA ≤ Real.exp p → 1 / εZ ≤ Real.exp p →
      ((NO * (boxCoverMeshCount BA KA εA + 1) ^ dA * NR *
        (boxCoverMeshCount BZ KZ εZ + 1) ^ dZ : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let P := 2 * X + 2 * X * (3 * X + 4)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro NO NR dA dZ KA KZ BA BZ εA εZ p hp hBA0 hBZ0 hεA hεZ hNO hNR hdA hdZ hBA hBZ hKA hKZ hinvA hinvZ
  have hA := boxCoverCount_dimension_bound dA KA hBA0 hεA hp hdA hBA hKA hinvA
  have hZ := boxCoverCount_dimension_bound dZ KZ hBZ0 hεZ hp hdZ hBZ hKZ hinvZ
  have hpoly : 2 * p + 2 * p * (3 * p + 4) ≤ (p + C) ^ C := by
    simpa [P, X] using hbudget p hp
  push_cast at hA hZ ⊢
  calc
    _ ≤ Real.exp p * Real.exp (p * (3 * p + 4)) * Real.exp p * Real.exp (p * (3 * p + 4)) := by
      gcongr
    _ = Real.exp (2 * p + 2 * p * (3 * p + 4)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hpoly

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_bchBoxCover_count_budget (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (d H : ℕ) (B : ℝ≥0) {p ε : ℝ},
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ r) → 0 < ε → 1 / ε ≤ Real.exp p →
      (((boxCoverMeshCount B (bchBoxMetricConstant s d H B) ε + 1) ^ d : ℕ) : ℝ) ≤
        Real.exp ((p + C) ^ C) := by
  obtain ⟨A, _, hmetric⟩ := exists_bchBoxMetricConstant_exp_bound s r
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ r + (X + Polynomial.C A) ^ A
  let P := R * (3 * R + 4)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro d H B p ε hp hd hH hB hε hεinv
  let q := p + (p + 2) ^ r + (p + A) ^ A
  have hr : 0 ≤ (p + 2) ^ r := pow_nonneg (by linarith) _
  have hA : 0 ≤ (p + A) ^ A := pow_nonneg (add_nonneg hp (Nat.cast_nonneg A)) _
  have hpq : p ≤ q := (le_add_of_nonneg_right hr).trans (le_add_of_nonneg_right hA)
  have hrq : (p + 2) ^ r ≤ q := (le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right hA)
  have hAq : (p + A) ^ A ≤ q := le_add_of_nonneg_left (add_nonneg hp hr)
  have hsize := boxCoverCount_dimension_bound d (bchBoxMetricConstant s d H B) B.coe_nonneg hε
    (hp.trans hpq) (hd.trans hpq) (hB.trans (Real.exp_le_exp.mpr hrq))
    ((hmetric d H B p hp hd hH hB).trans (Real.exp_le_exp.mpr hAq))
    (hεinv.trans (Real.exp_le_exp.mpr hpq))
  have hfinal : q * (3 * q + 4) ≤ (p + C) ^ C := by
    simpa [P, R, X, q, Polynomial.eval₂_pow] using hbudget p hp
  exact hsize.trans (Real.exp_le_exp.mpr hfinal)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SlowPolynomialSliceLogCost
noncomputable section
namespace OAI

section

namespace Erdos3

def slowPolynomialSliceSlope (d n : ℕ) (M : ℝ) : ℝ :=
  (d + 1 : ℝ) * (n + 1 : ℝ) ^ d * M * n * d

noncomputable def slowPolynomialSliceRadius (d n : ℕ) (M : ℝ) : ℝ :=
  min 1 ((1 / (20 * Real.pi)) / (slowPolynomialSliceSlope d n M + 1))

theorem slowPolynomialSliceSlope_nonneg (d n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ slowPolynomialSliceSlope d n M := by
  unfold slowPolynomialSliceSlope
  positivity

theorem slowPolynomialSliceRadius_eq (d n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    slowPolynomialSliceRadius d n M =
      (1 / (20 * Real.pi)) / (slowPolynomialSliceSlope d n M + 1) := by
  apply min_eq_right
  have hK := slowPolynomialSliceSlope_nonneg d n hM
  have hδ : 1 / (20 * Real.pi) ≤ (1 : ℝ) := by
    apply (div_le_one (by positivity)).mpr
    nlinarith [Real.pi_gt_three]
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem slowPolynomialSliceRadius_pos (d n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 < slowPolynomialSliceRadius d n M := by
  rw [slowPolynomialSliceRadius_eq d n hM]
  have := slowPolynomialSliceSlope_nonneg d n hM
  positivity

theorem slowPolynomialSliceSlope_le_exp (d n : ℕ) {M p : ℝ}
    (_hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hM : 0 ≤ M)
    (hMexp : M ≤ Real.exp p) :
    slowPolynomialSliceSlope d n M ≤
      Real.exp (((d : ℝ) + 2) * p + 3 * d + 1) := by
  have hd1 : (d : ℝ) + 1 ≤ Real.exp ((d : ℝ) + 1) := by
    linarith [Real.add_one_le_exp ((d : ℝ) + 1)]
  have hn1 : (n : ℝ) + 1 ≤ Real.exp (p + 1) := by
    linarith [Real.add_one_le_exp (p + 1)]
  have hnp : (n : ℝ) ≤ Real.exp p := by
    linarith [Real.add_one_le_exp p]
  have hd : (d : ℝ) ≤ Real.exp (d : ℝ) := by
    linarith [Real.add_one_le_exp (d : ℝ)]
  unfold slowPolynomialSliceSlope
  calc
    _ ≤ Real.exp ((d : ℝ) + 1) * (Real.exp (p + 1)) ^ d *
        Real.exp p * Real.exp p * Real.exp (d : ℝ) := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      ring

theorem slowPolynomialSlice_log_cost (d n : ℕ) {M p q : ℝ}
    (hp : 1 ≤ p) (hn : (n : ℝ) ≤ p) (hM : 0 ≤ M)
    (hMexp : M ≤ Real.exp p) (hq : 0 < q) (hqexp : q ≤ Real.exp p) :
    Real.log (4 * q / slowPolynomialSliceRadius d n M) ≤
      (p + (d + 400 : ℕ)) ^ (d + 400) := by
  let A : ℝ := ((d : ℝ) + 2) * p + 3 * d + 1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK := slowPolynomialSliceSlope_nonneg d n hM
  have hKexp := slowPolynomialSliceSlope_le_exp d n (by linarith : 0 ≤ p) hn hM hMexp
  have hK1 : slowPolynomialSliceSlope d n M + 1 ≤ Real.exp (A + 1) := by
    simpa only [add_zero] using add_le_exp_add_one hA (le_refl (0 : ℝ))
      hKexp (by simp : (1 : ℝ) ≤ Real.exp 0)
  have hπ : 80 * Real.pi ≤ Real.exp 320 := by
    linarith [Real.pi_lt_four, Real.add_one_le_exp (320 : ℝ)]
  have hradius := slowPolynomialSliceRadius_pos d n hM
  have hratio : 4 * q / slowPolynomialSliceRadius d n M =
      (80 * Real.pi) * q * (slowPolynomialSliceSlope d n M + 1) := by
    rw [slowPolynomialSliceRadius_eq d n hM]
    field_simp
    ring
  have hexp : 4 * q / slowPolynomialSliceRadius d n M ≤
      Real.exp (320 + p + (A + 1)) := by
    rw [hratio]
    calc
      _ ≤ Real.exp 320 * Real.exp p * Real.exp (A + 1) := by
        gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hcost : 320 + p + (A + 1) ≤ (p + (d + 400 : ℕ)) ^ (d + 400) := by
    let t : ℝ := p + (d + 400 : ℕ)
    have hdt : (d : ℝ) + 400 ≤ t := by dsimp [t]; push_cast; linarith
    have hpt : p + 3 ≤ t := by dsimp [t]; push_cast; linarith
    have ht : 1 ≤ t := by dsimp [t]; push_cast; linarith
    calc
      _ ≤ ((d : ℝ) + 400) * (p + 3) := by dsimp [A]; nlinarith
      _ ≤ t * t := mul_le_mul hdt hpt (by linarith) (by linarith)
      _ = t ^ 2 := by ring
      _ ≤ t ^ (d + 400) := pow_le_pow_right₀ ht (by omega)
      _ = _ := rfl
  apply (Real.log_le_iff_le_exp (by positivity)).mpr
  exact hexp.trans (Real.exp_le_exp.mpr hcost)

theorem exists_slowPolynomialSlice_log_cost (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (n : ℕ) (M p q : ℝ),
      1 ≤ p → (n : ℝ) ≤ p → 0 ≤ M → M ≤ Real.exp p →
      0 < q → q ≤ Real.exp p →
      Real.log (4 * q / slowPolynomialSliceRadius d n M) ≤ (p + C) ^ C := by
  exact ⟨d + 400, by omega, fun n M p q hp hn hM hMexp hq hqexp =>
    slowPolynomialSlice_log_cost d n hp hn hM hMexp hq hqexp⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ExternalNetMaskedScores
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem exists_partition_score_retention {Ω I : Type*} [Fintype Ω] [Fintype I]
    [Nonempty I] (outer : FiniteProbabilityWeights Ω) (H : Finset Ω)
    (hH : 0 < outer.mass H) (scores : Ω → I → ℝ) (t : ℝ) (_ht : 0 < t)
    (hscores : ∀ a ∈ H, t ≤ ∑ i, scores a i) :
    ∃ (i : I) (H' : Finset Ω), H' ⊆ H ∧ 0 < outer.mass H' ∧
      outer.mass H / Fintype.card I ≤ outer.mass H' ∧
      ∀ a ∈ H', t / Fintype.card I ≤ scores a i := by
  classical
  have hcard : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast Fintype.card_pos
  have hex : ∀ a, ∃ i, a ∈ H → t / Fintype.card I ≤ scores a i := by
    intro a
    by_cases ha : a ∈ H
    · have hmean : t / Fintype.card I ≤ 𝔼 i, scores a i := by
        rw [Fintype.expect_eq_sum_div_card]
        exact div_le_div_of_nonneg_right (hscores a ha) hcard.le
      obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
      exact ⟨i, fun _ => hi⟩
    · exact ⟨Classical.choice inferInstance, fun h => (ha h).elim⟩
  choose code hcode using hex
  obtain ⟨i, hi⟩ := outer.exists_code_fiber_mass H code
  refine ⟨i, H.filter (fun a => code a = i), Finset.filter_subset _ _,
    lt_of_lt_of_le (div_pos hH hcard) hi, hi, ?_⟩
  intro a ha
  obtain ⟨haH, hai⟩ := Finset.mem_filter.mp ha
  simpa only [hai] using hcode a haH

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def externalNetIndex {X Y I : Type*}
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε) : X → I :=
  fun x => Classical.choose (hnet x)

theorem externalNetIndex_approx {X Y I : Type*}
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε) (x : X) (y : Y) :
    ‖F x y - centers (externalNetIndex F centers hnet x) y‖ ≤ ε :=
  Classical.choose_spec (hnet x) y

theorem sum_externalNet_masked_scores {G X Y I : Type*} [Fintype G] [Fintype I]
    (p : FiniteProbabilityWeights G) (idx : X → I)
    (physical : G → X) (lowerPoint : G → Y) (w : G → ℝ)
    (centers : I → Y → ℂ) :
    (∑ i, p.mean (fun z =>
      (if idx (physical z) = i then w z else 0) * (centers i (lowerPoint z)).re)) =
    p.mean (fun z => w z * (centers (idx (physical z)) (lowerPoint z)).re) := by
  classical
  rw [← p.mean_sum]
  congr 1
  funext z
  simp only [ite_mul, zero_mul]
  simp

theorem externalNet_selected_score_lower {G X Y I : Type*} [Fintype G]
    (p : FiniteProbabilityWeights G) (F : X → Y → ℂ)
    (centers : I → Y → ℂ) (idx : X → I)
    (physical : G → X) (lowerPoint : G → Y) (w : G → ℝ)
    {B ε δ : ℝ} (hB : 0 ≤ B) (hw : ∀ z, |w z| ≤ B)
    (happrox : ∀ x y, ‖F x y - centers (idx x) y‖ ≤ ε)
    (hscore : δ ≤ p.mean (fun z => w z * (F (physical z) (lowerPoint z)).re)) :
    δ - B * ε ≤ p.mean
      (fun z => w z * (centers (idx (physical z)) (lowerPoint z)).re) := by
  have hpoint (z : G) :
      w z * (F (physical z) (lowerPoint z)).re -
        w z * (centers (idx (physical z)) (lowerPoint z)).re ≤ B * ε := by
    rw [← mul_sub]
    calc
      _ ≤ |w z * ((F (physical z) (lowerPoint z)).re -
          (centers (idx (physical z)) (lowerPoint z)).re)| := le_abs_self _
      _ = |w z| * |(F (physical z) (lowerPoint z) -
          centers (idx (physical z)) (lowerPoint z)).re| := by rw [abs_mul]; rfl
      _ ≤ B * ε := mul_le_mul (hw z)
        ((Complex.abs_re_le_norm _).trans (happrox _ _)) (abs_nonneg _) hB
  have hmean := p.mean_mono hpoint
  rw [p.mean_sub, p.mean_const] at hmean
  linarith

theorem externalNetIndex_retained_masked_scores
    {Ω G X Y I : Type*} [Fintype Ω] [Fintype G] [Fintype I] [Nonempty I]
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {B ε δ : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights G)
    (physical : Ω → G → X) (lowerPoint : Ω → G → Y) (w : Ω → G → ℝ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hw : ∀ a ∈ H, ∀ z, |w a z| ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ (localLaw a).mean
      (fun z => w a z * (F (physical a z) (lowerPoint a z)).re)) :
    ∃ (i : I) (H' : Finset Ω), H' ⊆ H ∧ 0 < outer.mass H' ∧
      outer.mass H / Fintype.card I ≤ outer.mass H' ∧
      ∀ a ∈ H', δ / (2 * Fintype.card I) ≤ (localLaw a).mean (fun z =>
        (if externalNetIndex F centers hnet (physical a z) = i then w a z else 0) *
          (centers i (lowerPoint a z)).re) := by
  let idx := externalNetIndex F centers hnet
  let scores := fun a i => (localLaw a).mean (fun z =>
    (if idx (physical a z) = i then w a z else 0) * (centers i (lowerPoint a z)).re)
  have htotal : ∀ a ∈ H, δ / 2 ≤ ∑ i, scores a i := by
    intro a ha
    dsimp only [scores]
    rw [sum_externalNet_masked_scores]
    have h := externalNet_selected_score_lower (localLaw a) F centers idx
      (physical a) (lowerPoint a) (w a) hB (hw a ha)
      (externalNetIndex_approx F centers hnet) (hscore a ha)
    linarith
  obtain ⟨i, H', hsub, hpos, hmass, hretained⟩ :=
    outer.exists_partition_score_retention H hH scores (δ / 2) (by positivity) htotal
  refine ⟨i, H', hsub, hpos, hmass, ?_⟩
  intro a ha
  simpa only [scores, idx, div_div] using hretained a ha

theorem exists_externalNet_common_mask
    {Ω G X Y I : Type*} [Fintype Ω] [Fintype G] [Fintype I] [Nonempty I]
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {B ε δ : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → FiniteProbabilityWeights G)
    (physical : Ω → G → X) (lowerPoint : Ω → G → Y) (w : X → ℝ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hw : ∀ x, |w x| ≤ B)
    (hscore : ∀ a ∈ H, δ ≤ (localLaw a).mean
      (fun z => w (physical a z) * (F (physical a z) (lowerPoint a z)).re)) :
    ∃ (i : I) (masked : X → ℝ) (H' : Finset Ω),
      (∀ x, masked x = if externalNetIndex F centers hnet x = i then w x else 0) ∧
      (∀ x, |masked x| ≤ B) ∧
      H' ⊆ H ∧ 0 < outer.mass H' ∧
      outer.mass H / Fintype.card I ≤ outer.mass H' ∧
      ∀ a ∈ H', δ / (2 * Fintype.card I) ≤ (localLaw a).mean
        (fun z => masked (physical a z) * (centers i (lowerPoint a z)).re) := by
  obtain ⟨i, H', hsub, hpos, hmass, hretained⟩ :=
    externalNetIndex_retained_masked_scores F centers hnet outer H hH localLaw
      physical lowerPoint (fun a z => w (physical a z)) hB hδ herror
      (fun _ _ z => hw _) hscore
  refine ⟨i, (fun x => if externalNetIndex F centers hnet x = i then w x else 0),
    H', (fun _ => rfl), ?_, hsub, hpos, hmass, hretained⟩
  intro x
  dsimp only
  split_ifs
  · exact hw x
  · simpa only [abs_zero] using hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PinnedSectionMeans
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}

theorem productCoordinateMix_section (T A B : Finset I) (hAT : A ⊆ T)
    (z x y v : ∀ i, X i) :
    productCoordinateMix T (productCoordinateMix A z v) (productCoordinateMix B x y) =
      productCoordinateMix (A ∪ (B \ T)) (productCoordinateMix T z x)
        (productCoordinateMix Tᶜ y v) := by
  funext i
  by_cases hiT : i ∈ T
  · by_cases hiA : i ∈ A <;> simp [productCoordinateMix, hiT, hiA]
  · have hiA : i ∉ A := fun h => hiT (hAT h)
    by_cases hiB : i ∈ B <;> simp [productCoordinateMix, hiT, hiA, hiB]

end Erdos3

end

section

namespace Erdos3

abbrev ProductCylinder {ι : Type*} (X : ι → Type*) := Σ S : Finset ι, ∀ i : S, X i.val

namespace ProductCylinder

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*}

def ofAssignment (S : Finset ι) (x : ∀ i, X i) : ProductCylinder X :=
  ⟨S, fun i => x i.val⟩

def assignment (c : ProductCylinder X) (base : ∀ i, X i) : ∀ i, X i :=
  fun i => if hi : i ∈ c.1 then c.2 ⟨i, hi⟩ else base i

def Contains (c : ProductCylinder X) (x : ∀ i, X i) : Prop :=
  ∀ i : c.1, x i.val = c.2 i

theorem assignment_mem (c : ProductCylinder X) (base : ∀ i, X i) (i : ι) (hi : i ∈ c.1) :
    c.assignment base i = c.2 ⟨i, hi⟩ := by
  simp only [assignment, hi, dite_true]

theorem contains_iff (c : ProductCylinder X) (base x : ∀ i, X i) :
    c.Contains x ↔ ∀ i ∈ c.1, x i = c.assignment base i := by
  constructor
  · intro h i hi
    rw [c.assignment_mem base i hi]
    exact h ⟨i, hi⟩
  · intro h i
    rw [h i.val i.property, c.assignment_mem base i.val i.property]

theorem contains_assignment (c : ProductCylinder X) (base : ∀ i, X i) :
    c.Contains (c.assignment base) := by
  intro i
  exact c.assignment_mem base i.val i.property

variable [Fintype ι] [∀ i, Fintype (X i)]

noncomputable def bounded (b : ℕ) : Finset (ProductCylinder X) := by
  classical
  exact Finset.univ.filter (fun c => c.1.card ≤ b)

theorem mem_bounded (b : ℕ) (c : ProductCylinder X) :
    c ∈ bounded (X := X) b ↔ c.1.card ≤ b := by
  classical
  simp only [bounded, Finset.mem_filter, Finset.mem_univ, true_and]

theorem bounded_nonempty (b : ℕ) (base : ∀ i, X i) :
    (bounded (X := X) b).Nonempty := by
  exact ⟨ofAssignment ∅ base, (mem_bounded b _).mpr (by simp [ofAssignment])⟩

noncomputable def mass (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (c : ProductCylinder X) : ℝ :=
  productConditionalMean μ c.1 f (c.assignment base)

theorem mass_ofAssignment (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (S : Finset ι) (x : ∀ i, X i) :
    (ofAssignment S x).mass μ base f = productConditionalMean μ S f x := by
  apply productConditionalMean_depends
  intro i hi
  change i ∈ S at hi
  change (if h : i ∈ S then x i else base i) = x i
  exact dite_eq_left hi

theorem mass_empty (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) :
    (ofAssignment ∅ base).mass μ base f = (FiniteProbabilityWeights.pi μ).mean f := by
  rw [mass_ofAssignment, productConditionalMean_empty]

theorem mass_mono (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    {f g : (∀ i, X i) → ℝ} (hfg : ∀ x, f x ≤ g x) (c : ProductCylinder X) :
    c.mass μ base f ≤ c.mass μ base g :=
  (FiniteProbabilityWeights.pi μ).mean_mono (fun _ => hfg _)

end ProductCylinder

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

noncomputable def productSectionAverage (T A : Finset I) (z : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (FiniteProbabilityWeights.pi μ).mean
    (fun y => f (productCoordinateMix T (productCoordinateMix A z y) x))

theorem productSectionAverage_depends (T A : Finset I) (z : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) : ProductDependsOn Tᶜ (productSectionAverage μ T A z f) := by
  intro x y hxy
  unfold productSectionAverage
  congr 1
  funext v
  congr 1
  funext i
  by_cases hi : i ∈ T
  · simp only [productCoordinateMix, hi, ite_true]
  · have he := hxy i (by simpa only [Finset.mem_compl] using hi)
    simp only [productCoordinateMix, hi, ite_false, he]

theorem productSectionAverage_nonneg (T A : Finset I) (z : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ∀ i, X i) :
    0 ≤ productSectionAverage μ T A z f x :=
  (FiniteProbabilityWeights.pi μ).mean_nonneg (fun _ => hf _)

theorem productSectionAverage_le (T A : Finset I) (z : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) {M : ℝ} (hf : ∀ x, f x ≤ M) (x : ∀ i, X i) :
    productSectionAverage μ T A z f x ≤ M :=
  ((FiniteProbabilityWeights.pi μ).mean_mono (fun _ => hf _)).trans_eq
    ((FiniteProbabilityWeights.pi μ).mean_const M)

theorem productConditionalMean_sectionAverage (T A B : Finset I) (hAT : A ⊆ T)
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ B (productSectionAverage μ T A z f) x =
      productConditionalMean μ (A ∪ (B \ T)) f (productCoordinateMix T z x) := by
  change (FiniteProbabilityWeights.pi μ).mean (fun y => (FiniteProbabilityWeights.pi μ).mean
    (fun v => f (productCoordinateMix T (productCoordinateMix A z v) (productCoordinateMix B x y)))) = _
  simp_rw [productCoordinateMix_section T A B hAT]
  exact productMean_coordinateMix μ Tᶜ
    (fun v => f (productCoordinateMix (A ∪ (B \ T)) (productCoordinateMix T z x) v))

theorem productSectionAverage_eq_conditionalMean (T A : Finset I) (hAT : A ⊆ T)
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productSectionAverage μ T A z f x =
      productConditionalMean μ (A ∪ Tᶜ) f (productCoordinateMix T z x) := by
  have h := productConditionalMean_sectionAverage μ T A Finset.univ hAT z f x
  have he : (Finset.univ \ T : Finset I) = Tᶜ := by ext i; simp
  simpa only [productConditionalMean_univ, he] using h

end Erdos3

end

section

namespace Erdos3.ProductCylinder

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]

theorem bounded_card (b : ℕ) :
    (bounded (X := X) b).card =
      ∑ S ∈ lowDegreeCoordinateSets ι b, ∏ i : S, Fintype.card (X i.val) := by
  classical
  have he : bounded (X := X) b =
      (lowDegreeCoordinateSets ι b).sigma (fun S => (Finset.univ : Finset (∀ i : S, X i.val))) := by
    ext c
    simp only [mem_bounded, Finset.mem_sigma, mem_lowDegreeCoordinateSets, Finset.mem_univ, and_true]
  rw [he, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_pi]

theorem bounded_card_le (b A : ℕ) (hA : 1 ≤ A) (hX : ∀ i, Fintype.card (X i) ≤ A) :
    (bounded (X := X) b).card ≤
      (∑ j ∈ Finset.range (b + 1), (Fintype.card ι).choose j) * A ^ b := by
  rw [bounded_card]
  calc
    _ ≤ ∑ _S ∈ lowDegreeCoordinateSets ι b, A ^ b := by
      apply Finset.sum_le_sum
      intro S hS
      have hp : (∏ i : S, Fintype.card (X i.val)) ≤ ∏ _i : S, A :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hX i.val)
      have hcard := (mem_lowDegreeCoordinateSets ι b S).mp hS
      calc
        _ ≤ A ^ S.card := by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using hp
        _ ≤ A ^ b := pow_le_pow_right₀ hA hcard
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, lowDegreeCoordinateSets_card, Nat.cast_id]

end Erdos3.ProductCylinder

end

section

namespace Erdos3.ProductCylinder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i) (f : (∀ i, X i) → ℝ)

noncomputable def score (K : ℝ) (c : ProductCylinder X) : ℝ := c.mass μ base f / K ^ c.1.card

def Maximizes (K : ℝ) (b : ℕ) (c : ProductCylinder X) : Prop :=
  c.1.card ≤ b ∧ ∀ d : ProductCylinder X, d.1.card ≤ b → score μ base f K d ≤ score μ base f K c

theorem exists_maximizer (K : ℝ) (b : ℕ) : ∃ c : ProductCylinder X, Maximizes μ base f K b c := by
  classical
  obtain ⟨c, hc, hm⟩ := Finset.exists_max_image (bounded (X := X) b) (score μ base f K)
    (bounded_nonempty b base)
  exact ⟨c, (mem_bounded b c).mp hc, fun d hd => hm d ((mem_bounded b d).mpr hd)⟩

variable {μ base f}

theorem Maximizes.empty_le {K : ℝ} {b : ℕ} {c : ProductCylinder X}
    (hmax : Maximizes μ base f K b c) :
    (FiniteProbabilityWeights.pi μ).mean f ≤ c.mass μ base f / K ^ c.1.card := by
  have h := hmax.2 (ofAssignment ∅ base) (by simp [ofAssignment])
  change (ofAssignment ∅ base).mass μ base f / K ^ 0 ≤ c.mass μ base f / K ^ c.1.card at h
  rw [mass_empty, pow_zero, div_one] at h
  exact h

theorem Maximizes.mass_gt {K τ : ℝ} {b : ℕ} {c : ProductCylinder X}
    (hmax : Maximizes μ base f K b c) (hK : 1 ≤ K) (hτ : 0 ≤ τ)
    (hm : τ < (FiniteProbabilityWeights.pi μ).mean f) : τ < c.mass μ base f := by
  have hpos : 0 < K ^ c.1.card := pow_pos (zero_lt_one.trans_le hK) _
  have h := (lt_div_iff₀ hpos).mp (hm.trans_le hmax.empty_le)
  exact (le_mul_of_one_le_right hτ (one_le_pow₀ hK)).trans_lt h

theorem Maximizes.card_le {K τ : ℝ} {j r : ℕ} {c : ProductCylinder X}
    (hmax : Maximizes μ base f K (j + r) c) (hK : 1 ≤ K) (hτ : 0 ≤ τ)
    (hm : τ < (FiniteProbabilityWeights.pi μ).mean f)
    (hcap : ∀ d : ProductCylinder X, d.1.card ≤ j + r → d.mass μ base f ≤ 2)
    (hcut : 2 ≤ τ * K ^ (j + 1)) : c.1.card ≤ j := by
  by_contra hn
  have hle : j + 1 ≤ c.1.card := by omega
  have hpos : 0 < K ^ c.1.card := pow_pos (zero_lt_one.trans_le hK) _
  have h := (lt_div_iff₀ hpos).mp (hm.trans_le hmax.empty_le)
  have hmono := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hle) hτ
  have hcap' := hcap c hmax.1
  linarith

theorem Maximizes.refinement_bound {K : ℝ} {j r : ℕ} {c : ProductCylinder X}
    (hmax : Maximizes μ base f K (j + r) c) (hK : 0 < K) (hc : c.1.card ≤ j)
    (J : Finset ι) (hdis : Disjoint c.1 J) (hJ : J.card ≤ r) (y : ∀ i, X i) :
    productConditionalMean μ (c.1 ∪ J) f y ≤ K ^ J.card * c.mass μ base f := by
  have hcard : (c.1 ∪ J).card ≤ j + r := by
    rw [Finset.card_union_of_disjoint hdis]
    omega
  have hs := hmax.2 (ofAssignment (c.1 ∪ J) y) hcard
  change (ofAssignment (c.1 ∪ J) y).mass μ base f / K ^ (c.1 ∪ J).card ≤
    c.mass μ base f / K ^ c.1.card at hs
  rw [mass_ofAssignment] at hs
  have hcross := (div_le_div_iff₀ (pow_pos hK (c.1 ∪ J).card) (pow_pos hK c.1.card)).mp hs
  apply (mul_le_mul_iff_left₀ (pow_pos hK c.1.card)).mp
  calc
    _ ≤ c.mass μ base f * K ^ (c.1 ∪ J).card := hcross
    _ = (K ^ J.card * c.mass μ base f) * K ^ c.1.card := by
      rw [Finset.card_union_of_disjoint hdis, pow_add]
      ring

end Erdos3.ProductCylinder

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productSectionAverage_self (I : Finset ι) (z : ∀ i, X i)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productSectionAverage μ I I z f x = f (productCoordinateMix I z x) := by
  simp only [productSectionAverage, productCoordinateMix_left, FiniteProbabilityWeights.mean_const]

theorem productFiberIndicator_mul_section (I : Finset ι) (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    (fun x => productFiberIndicator I z x * productSectionAverage μ I I z f x) =
      (fun x => productFiberIndicator I z x * f x) := by
  funext x
  rw [productSectionAverage_self]
  by_cases hx : ∀ i ∈ I, x i = z i
  · have he : productCoordinateMix I z x = x := by
      funext i
      by_cases hi : i ∈ I
      · simp only [productCoordinateMix, hi, ite_true, hx i hi]
      · simp only [productCoordinateMix, hi, ite_false]
    rw [he]
  · simp only [productFiberIndicator, hx, ite_false, zero_mul]

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productSectionAverage_mono (T A : Finset I) (z : ∀ i, X i)
    (f g : (∀ i, X i) → ℝ) (h : ∀ x, f x ≤ g x) (x : ∀ i, X i) :
    productSectionAverage μ T A z f x ≤ productSectionAverage μ T A z g x :=
  (FiniteProbabilityWeights.pi μ).mean_mono (fun _ => h _)

theorem productSectionAverage_smul (T A : Finset I) (z : ∀ i, X i) (c : ℝ)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productSectionAverage μ T A z (fun y => c * f y) x = c * productSectionAverage μ T A z f x :=
  (FiniteProbabilityWeights.pi μ).mean_const_mul c _

theorem productSectionAverage_weighted_cap (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) {M : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i) :
    0 ≤ productSectionAverage μ T A z (fun y => rho y * F y) x ∧
      productSectionAverage μ T A z (fun y => rho y * F y) x ≤
        M * productSectionAverage μ T A z rho x := by
  constructor
  · exact productSectionAverage_nonneg μ T A z _ (fun y => mul_nonneg (hrho y) (hF y).1) x
  · calc
      _ ≤ productSectionAverage μ T A z (fun y => M * rho y) x :=
        productSectionAverage_mono μ T A z _ _ (fun y => by
          simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (hF y).2 (hrho y)) x
      _ = _ := productSectionAverage_smul μ T A z M rho x

theorem productSectionAverage_weighted_zero (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) {M : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i)
    (hz : productSectionAverage μ T A z rho x = 0) :
    productSectionAverage μ T A z (fun y => rho y * F y) x = 0 := by
  have h := productSectionAverage_weighted_cap μ T A z rho F hrho hF x
  rw [hz, mul_zero] at h
  exact le_antisymm h.2 h.1

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

def ProductBoundedMarginals (f : (∀ i, X i) → ℝ) (K : ℝ) (r : ℕ) : Prop :=
  ∀ J : Finset I, J.card ≤ r → ∀ x : ∀ i, X i,
    (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      productConditionalMean μ J f x ≤ K ^ J.card

noncomputable def productNormalizedSection (T A : Finset I) (z : ∀ i, X i)
    (K : ℝ) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (K ^ A.card)⁻¹ * productSectionAverage μ T A z f x

theorem productNormalizedSection_nonneg (T A : Finset I) (z : ∀ i, X i)
    {K : ℝ} (hK : 0 ≤ K) (f : (∀ i, X i) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (x : ∀ i, X i) : 0 ≤ productNormalizedSection μ T A z K f x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hK _)) (productSectionAverage_nonneg μ T A z f hf x)

theorem productNormalizedSection_le (T A : Finset I) (z : ∀ i, X i)
    {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (f : (∀ i, X i) → ℝ)
    (hf : ∀ x, f x ≤ M) (x : ∀ i, X i) :
    productNormalizedSection μ T A z K f x ≤ M := by
  have hp : 1 ≤ K ^ A.card := one_le_pow₀ hK
  exact (mul_le_mul_of_nonneg_left (productSectionAverage_le μ T A z f hf x)
    (inv_nonneg.mpr (le_trans zero_le_one hp))).trans
      ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp) hM).trans_eq (one_mul M))

theorem productNormalizedSection_boundedMarginals (T A : Finset I) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {K : ℝ} (hK : 1 ≤ K) {r : ℕ} (hAr : A.card ≤ r)
    (f : (∀ i, X i) → ℝ) (hf : ProductBoundedMarginals μ f K r) :
    ProductBoundedMarginals μ (productNormalizedSection μ T A z K f) K (r - A.card) := by
  intro J hJ x hx
  change productConditionalMean μ J (fun y => (K ^ A.card)⁻¹ * productSectionAverage μ T A z f y) x ≤ _
  rw [productConditionalMean_smul, productConditionalMean_sectionAverage μ T A J hAT]
  have hdis : Disjoint A (J \ T) := by
    apply Finset.disjoint_left.mpr
    intro i hiA hiD
    exact (Finset.mem_sdiff.mp hiD).2 (hAT hiA)
  have hcard : (A ∪ (J \ T)).card ≤ r := by
    rw [Finset.card_union_of_disjoint hdis]
    have hj := Finset.card_le_card (Finset.sdiff_subset : J \ T ⊆ J)
    omega
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hp : K ^ A.card ≠ 0 := (pow_pos hKpos _).ne'
  have hbound := hf (A ∪ (J \ T)) hcard (productCoordinateMix T z x)
    (productCoordinateMix_weight_ne_zero μ T z x hz hx)
  calc
    (K ^ A.card)⁻¹ * productConditionalMean μ (A ∪ (J \ T)) f (productCoordinateMix T z x)
        ≤ (K ^ A.card)⁻¹ * K ^ (A ∪ (J \ T)).card :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (pow_nonneg hKpos.le _))
    _ = K ^ (J \ T).card := by
      rw [Finset.card_union_of_disjoint hdis, pow_add, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]
    _ ≤ K ^ J.card := pow_le_pow_right₀ hK (Finset.card_le_card Finset.sdiff_subset)

theorem productSectionAverage_eq_normalized (T A : Finset I) (z : ∀ i, X i)
    {K : ℝ} (hK : K ≠ 0) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productSectionAverage μ T A z f x = K ^ A.card * productNormalizedSection μ T A z K f x := by
  simp only [productNormalizedSection, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hK), one_mul]

end Erdos3

end

section

namespace Erdos3.ProductCylinder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i) (f : (∀ i, X i) → ℝ)

noncomputable def normalizedSection (c : ProductCylinder X) (x : ∀ i, X i) : ℝ :=
  (c.mass μ base f)⁻¹ * productSectionAverage μ c.1 c.1 (c.assignment base) f x

variable {μ base f}

theorem Maximizes.normalized_bounded {K : ℝ} {j r : ℕ} {c : ProductCylinder X}
    (hmax : Maximizes μ base f K (j + r) c) (hK : 1 ≤ K) (hc : c.1.card ≤ j)
    (hm : 0 < c.mass μ base f) :
    ProductBoundedMarginals μ (normalizedSection μ base f c) K r := by
  intro B hB x _
  change productConditionalMean μ B
    (fun y => (c.mass μ base f)⁻¹ * productSectionAverage μ c.1 c.1 (c.assignment base) f y) x ≤ _
  rw [productConditionalMean_smul, productConditionalMean_sectionAverage μ c.1 c.1 B (by rfl)]
  have hdis : Disjoint c.1 (B \ c.1) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have hcard : (B \ c.1).card ≤ r := (Finset.card_le_card Finset.sdiff_subset).trans hB
  have hb := hmax.refinement_bound (zero_lt_one.trans_le hK) hc (B \ c.1) hdis hcard
    (productCoordinateMix c.1 (c.assignment base) x)
  calc
    _ ≤ (c.mass μ base f)⁻¹ * (K ^ (B \ c.1).card * c.mass μ base f) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hm.le)
    _ = K ^ (B \ c.1).card := by field_simp
    _ ≤ K ^ B.card := pow_le_pow_right₀ hK (Finset.card_le_card Finset.sdiff_subset)

theorem exists_regular {K τ : ℝ} {j r : ℕ} (hK : 1 ≤ K) (hτ : 0 ≤ τ)
    (hm : τ < (FiniteProbabilityWeights.pi μ).mean f)
    (hcap : ∀ d : ProductCylinder X, d.1.card ≤ j + r → d.mass μ base f ≤ 2)
    (hcut : 2 ≤ τ * K ^ (j + 1)) :
    ∃ c : ProductCylinder X, c.1.card ≤ j ∧ τ < c.mass μ base f ∧
      ProductBoundedMarginals μ (normalizedSection μ base f c) K r := by
  obtain ⟨c, hc⟩ := exists_maximizer μ base f K (j + r)
  have hcard := hc.card_le hK hτ hm hcap hcut
  have hmass := hc.mass_gt hK hτ hm
  exact ⟨c, hcard, hmass, hc.normalized_bounded hK hcard (hτ.trans_lt hmass)⟩

end Erdos3.ProductCylinder

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

def ProductMarginalsClose (rho : (∀ i, X i) → ℝ) (eta : ℝ) (s : ℕ) : Prop :=
  ∀ B : Finset I, B.card ≤ s → ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
    |productConditionalMean μ B rho x - 1| ≤ eta

theorem ProductMarginalsClose.mono {rho : (∀ i, X i) → ℝ} {eta : ℝ} {s t : ℕ}
    (h : ProductMarginalsClose μ rho eta s) (ht : t ≤ s) : ProductMarginalsClose μ rho eta t :=
  fun B hB x hx => h B (hB.trans ht) x hx

theorem ProductMarginalsClose.section {rho : (∀ i, X i) → ℝ} {eta : ℝ} {s : ℕ}
    (h : ProductMarginalsClose μ rho eta s) (T A : Finset I) (hAT : A ⊆ T)
    (hAs : A.card ≤ s) (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0) :
    ProductMarginalsClose μ (productSectionAverage μ T A z rho) eta (s - A.card) := by
  intro B hB x hx
  rw [productConditionalMean_sectionAverage μ T A B hAT]
  apply h
  · have hcard := Finset.card_union_le A (B \ T)
    have hdiff := Finset.card_le_card (Finset.sdiff_subset : B \ T ⊆ B)
    omega
  · exact productCoordinateMix_weight_ne_zero μ T z x hz hx

theorem ProductBoundedMarginals.mono {f : (∀ i, X i) → ℝ} {K : ℝ} {r s : ℕ}
    (h : ProductBoundedMarginals μ f K r) (hs : s ≤ r) : ProductBoundedMarginals μ f K s :=
  fun B hB x hx => h B (hB.trans hs) x hx

end Erdos3

end

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem scaled_bounded_marginals (f : (∀ i, X i) → ℝ) {scale : ℝ} (hscale : 0 < scale)
    (r : ℕ) (hupper : ∀ S : Finset ι, S.card ≤ r → ∀ x,
      (FiniteProbabilityWeights.pi μ).weight x ≠ 0 → productConditionalMean μ S f x ≤ scale) :
    ProductBoundedMarginals μ (fun x => scale⁻¹ * f x) 1 r := by
  intro S hS x hx
  rw [productConditionalMean_smul, one_pow]
  exact (mul_le_mul_of_nonneg_left (hupper S hS x hx) (inv_nonneg.mpr hscale.le)).trans_eq
    (inv_mul_cancel₀ hscale.ne')

end Erdos3

end

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productSectionAverage_self_mean (I : Finset ι) (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (productSectionAverage μ I I z f) =
      productConditionalMean μ I f z := by
  simp only [show productSectionAverage μ I I z f =
    (fun x => f (productCoordinateMix I z x)) from funext (productSectionAverage_self μ I z f)]
  rfl

theorem ProductCylinder.normalizedSection_mean (base : ∀ i, X i) (f : (∀ i, X i) → ℝ)
    (c : ProductCylinder X) (hm : c.mass μ base f ≠ 0) :
    (FiniteProbabilityWeights.pi μ).mean (c.normalizedSection μ base f) = 1 := by
  unfold ProductCylinder.normalizedSection
  rw [FiniteProbabilityWeights.mean_const_mul, productSectionAverage_self_mean]
  exact inv_mul_cancel₀ hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ExternalPivotMaskSelection
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem sum_externalNet_masked_complex_scores
    {J X Y I : Type*} [Fintype J] [Fintype I]
    (p : FiniteProbabilityWeights J) (idx : X → I)
    (physical : J → X) (point : J → Y) (w : X → ℂ) (centers : I → Y → ℂ) :
    (∑ i, p.complexMean (fun j =>
      (if idx (physical j) = i then w (physical j) else 0) * centers i (point j))) =
    p.complexMean (fun j => w (physical j) * centers (idx (physical j)) (point j)) := by
  simp only [FiniteProbabilityWeights.complexMean]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  simp only [ite_mul, zero_mul]
  simp

theorem exists_externalNet_large_masked_complex_score
    {J X Y I : Type*} [Fintype J] [Fintype I] [Nonempty I]
    (p : FiniteProbabilityWeights J) (F : X → Y → ℂ) (centers : I → Y → ℂ)
    {B ε δ : ℝ} (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε)
    (physical : J → X) (point : J → Y) (w : X → ℂ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hw : ∀ j, ‖w (physical j)‖ ≤ B)
    (hscore : δ ≤ ‖p.complexMean (fun j => w (physical j) * F (physical j) (point j))‖) :
    ∃ i, δ / (2 * Fintype.card I) ≤ ‖p.complexMean (fun j =>
      (if externalNetIndex F centers hnet (physical j) = i then w (physical j) else 0) *
        centers i (point j))‖ := by
  let idx := externalNetIndex F centers hnet
  let scores := fun i => p.complexMean (fun j =>
    (if idx (physical j) = i then w (physical j) else 0) * centers i (point j))
  have hnear := p.norm_complexMean_weighted_lower_of_perturbation
    (fun j => w (physical j)) (fun j => centers (idx (physical j)) (point j))
    (fun j => F (physical j) (point j)) hB hw
    (fun j => by rw [norm_sub_rev]; exact externalNetIndex_approx F centers hnet _ _) hscore
  have hsum : δ / 2 ≤ ‖∑ i, (1 : ℂ) * scores i‖ := by
    simp only [one_mul]
    rw [show (∑ i, scores i) = p.complexMean (fun j =>
      w (physical j) * centers (idx (physical j)) (point j)) from
        sum_externalNet_masked_complex_scores p idx physical point w centers]
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term (fun _ : I => (1 : ℂ)) scores
    (by positivity : 0 < δ / 2) (show 0 < (Fintype.card I : ℝ) from Nat.cast_pos.mpr Fintype.card_pos)
    (by simp) hsum
  refine ⟨i, ?_⟩
  simpa only [scores, idx, div_div] using hi

theorem exists_simultaneous_external_pivot_masks
    {Ω J K X Y I : Type*} [Fintype Ω] [Fintype J] [Fintype K]
    [Fintype I] [Nonempty I]
    (F : K → X → Y → ℂ) (centers : K → I → Y → ℂ)
    {B ε δ : ℝ} (hnet : ∀ k x, ∃ i, ∀ y, ‖F k x y - centers k i y‖ ≤ ε)
    (outer : FiniteProbabilityWeights Ω) (H : Finset Ω) (hH : 0 < outer.mass H)
    (localLaw : Ω → K → FiniteProbabilityWeights J)
    (physical : Ω → J → X) (point : Ω → K → J → Y) (w : X → ℂ)
    (hB : 0 ≤ B) (hδ : 0 < δ) (herror : B * ε ≤ δ / 2)
    (hw : ∀ x, ‖w x‖ ≤ B)
    (hscore : ∀ a ∈ H, ∀ k, δ ≤ ‖(localLaw a k).complexMean
      (fun j => w (physical a j) * F k (physical a j) (point a k j))‖) :
    ∃ (chosen : K → I) (masked : K → X → ℂ) (H' : Finset Ω),
      (∀ k x, masked k x =
        if externalNetIndex (F k) (centers k) (hnet k) x = chosen k then w x else 0) ∧
      (∀ k x, ‖masked k x‖ ≤ B) ∧
      H' ⊆ H ∧ 0 < outer.mass H' ∧
      outer.mass H / (Fintype.card I : ℝ) ^ Fintype.card K ≤ outer.mass H' ∧
      ∀ a ∈ H', ∀ k, δ / (2 * Fintype.card I) ≤
        ‖(localLaw a k).complexMean (fun j => masked k (physical a j) *
          centers k (chosen k) (point a k j))‖ := by
  have hex (a : Ω) (ha : a ∈ H) (k : K) :=
    exists_externalNet_large_masked_complex_score (localLaw a k) (F k) (centers k)
      (hnet k) (physical a) (point a k) w hB hδ herror
      (fun j => hw _) (hscore a ha k)
  let code : Ω → K → I := fun a k =>
    if ha : a ∈ H then Classical.choose (hex a ha k) else Classical.choice inferInstance
  obtain ⟨chosen, hmass⟩ := outer.exists_code_fiber_mass H code
  let H' := H.filter (fun a => code a = chosen)
  have hsub : H' ⊆ H := Finset.filter_subset _ _
  have hmass' : outer.mass H / (Fintype.card I : ℝ) ^ Fintype.card K ≤ outer.mass H' := by
    rw [Fintype.card_fun, Nat.cast_pow] at hmass
    convert hmass using 1
    congr 1
    ext a
    simp only [H', Finset.mem_filter]
  have hpos : 0 < outer.mass H' :=
    (div_pos hH (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)).trans_le hmass'
  let masked := fun k x =>
    if externalNetIndex (F k) (centers k) (hnet k) x = chosen k then w x else 0
  refine ⟨chosen, masked, H', fun _ _ => rfl, ?_, hsub, hpos, hmass', ?_⟩
  · intro k x
    dsimp only [masked]
    split_ifs
    · exact hw x
    · simpa only [norm_zero] using hB
  · intro a ha k
    have hcode : code a = chosen := (Finset.mem_filter.mp ha).2
    have he := Classical.choose_spec (hex a (hsub ha) k)
    have hc : code a k = Classical.choose (hex a (hsub ha) k) := by
      simp only [code, dite_eq_left (hsub ha)]
    rw [← hc, hcode] at he
    exact he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.RealPolynomialBCH
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MvPolynomial

def differenceInput {ι : Type*} (a b : ι → ℚ) : Fin 3 × ι → ℚ :=
  fun ji => ![-a ji.2, b ji.2, 0] ji.1

theorem differenceInput_mem_denominatorGrid {ι : Type*} (a b : ι → ℚ) (q : ℕ)
    (ha : a ∈ denominatorGrid q) (hb : b ∈ denominatorGrid q) :
    differenceInput a b ∈ denominatorGrid q := by
  obtain ⟨za, hza⟩ := ha
  obtain ⟨zb, hzb⟩ := hb
  refine ⟨fun ji => ![-za ji.2, zb ji.2, 0] ji.1, ?_⟩
  rintro ⟨j, i⟩
  have hai : (q : ℚ) * a i = (za i : ℚ) := hza i
  have hbi : (q : ℚ) * b i = (zb i : ℚ) := hzb i
  fin_cases j <;> simp [differenceInput, Pi.smul_apply, smul_eq_mul, hai, hbi]

theorem differenceInput_sub_mem_scaledGrid {ι : Type*} (a b : ι → ℚ) (m : ℕ)
    (hba : b - a ∈ scaledIntegerGrid m) :
    differenceInput a b - differenceInput a a ∈ scaledIntegerGrid m := by
  obtain ⟨z, hz⟩ := hba
  refine ⟨fun ji => ![0, z ji.2, 0] ji.1, ?_⟩
  funext ⟨j, i⟩
  have hi := congrFun hz i
  change b i - a i = (m : ℚ) * (z i : ℚ) at hi
  fin_cases j <;> simp [differenceInput, Pi.smul_apply, smul_eq_mul, hi]

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

theorem differenceCoordinate_eval (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (a b : NilpotentLieBCHGroup L s hnil) (i : ι) :
    eval (differenceInput (e.equivFun a.coord) (e.equivFun b.coord))
      (conjugationCoordinatePolynomial e s i) = e.repr (a⁻¹ * b).coord i := by
  let f : Fin 3 → NilpotentLieBCHGroup L s hnil := ![a⁻¹, b, 1]
  have he := bchProductCoordinatePolynomial_eval e s hnil (fun j => (f j).coord) [0, 1, 2] i
  have hp := lieBCHList_group_prod s hnil (fun j => (f j).coord) [0, 1, 2]
  rw [← hp] at he
  have hmap : ([0, 1, 2].map (fun j => (⟨(f j).coord⟩ : NilpotentLieBCHGroup L s hnil))) =
      [a⁻¹, b, 1] := by simp [f]; exact ⟨rfl, rfl⟩
  rw [hmap] at he
  simp only [List.prod_cons, List.prod_nil, mul_one] at he
  have hi : (fun ji : Fin 3 × ι => e.repr (f ji.1).coord ji.2) =
      differenceInput (e.equivFun a.coord) (e.equivFun b.coord) := by
    funext ⟨j, k⟩
    fin_cases j <;> simp [f, differenceInput]
  change eval (fun ji : Fin 3 × ι => e.repr (f ji.1).coord ji.2)
    (conjugationCoordinatePolynomial e s i) = _ at he
  rwa [hi] at he

theorem differenceCoordinate_same (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (a : NilpotentLieBCHGroup L s hnil) (i : ι) :
    eval (differenceInput (e.equivFun a.coord) (e.equivFun a.coord))
      (conjugationCoordinatePolynomial e s i) = 0 := by
  simpa using differenceCoordinate_eval e hnil a a i

theorem bch_coset_eq_of_coordinate_congruence (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (q l : ℕ) (hq : 0 < q)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (a b : NilpotentLieBCHGroup L s hnil)
    (ha : e.equivFun a.coord ∈ denominatorGrid q) (hb : e.equivFun b.coord ∈ denominatorGrid q)
    (hba : e.equivFun b.coord - e.equivFun a.coord ∈ scaledIntegerGrid
      (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * q ^ s)) :
    (QuotientGroup.mk a : _ ⧸ Γ) = QuotientGroup.mk b := by
  apply QuotientGroup.eq.mpr
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hinner
  have h := rational_polynomial_family_eval_sub_mem_grid
    (conjugationCoordinatePolynomial e s) q s l hq (conjugationCoordinatePolynomial_degree e s)
    (differenceInput (e.equivFun a.coord) (e.equivFun b.coord))
    (differenceInput (e.equivFun a.coord) (e.equivFun a.coord))
    (differenceInput_mem_denominatorGrid _ _ q ha hb)
    (differenceInput_mem_denominatorGrid _ _ q ha ha)
    (differenceInput_sub_mem_scaledGrid _ _ _ hba)
  simp only [differenceCoordinate_same] at h
  simpa only [differenceCoordinate_eval, sub_zero,
    ← Basis.equivFun_apply] using h

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def polynomialBCHMap (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (P : ι → MvPolynomial σ ℚ) (x : σ → ℤ) : NilpotentLieBCHGroup L s hnil :=
  ⟨e.equivFun.symm (fun i => eval (fun j => (x j : ℚ)) (P i))⟩

omit [Fintype σ] in
@[simp] theorem polynomialBCHMap_coordinates (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (P : ι → MvPolynomial σ ℚ) (x : σ → ℤ) :
    e.equivFun (polynomialBCHMap e hnil P x).coord = fun i => eval (fun j => (x j : ℚ)) (P i) :=
  e.equivFun.apply_symm_apply _

noncomputable def polynomialBCHPeriod (e : Basis ι ℚ L) (s l : ℕ)
    (P : ι → MvPolynomial σ ℚ) : ℕ :=
  (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) *
    polynomialFamilyDenominator P ^ s) * polynomialFamilyDenominator P

omit [Fintype σ] in
theorem polynomialBCHPeriod_pos (e : Basis ι ℚ L) (s l : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hl : 0 < l) : 0 < polynomialBCHPeriod e s l P :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hl (polynomialFamilyDenominator_pos _))
    (pow_pos (polynomialFamilyDenominator_pos _) _)) (polynomialFamilyDenominator_pos _)

theorem polynomialBCHMap_coset_eq (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l r : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (x y : σ → ℤ) (hxy : ∀ j, (polynomialBCHPeriod e s l P : ℤ) ∣ x j - y j) :
    (QuotientGroup.mk (polynomialBCHMap e hnil P x) : _ ⧸ Γ) =
      QuotientGroup.mk (polynomialBCHMap e hnil P y) := by
  apply Eq.symm
  apply bch_coset_eq_of_coordinate_congruence e hnil Γ (polynomialFamilyDenominator P) l
    (polynomialFamilyDenominator_pos _) hinner
  · simpa only [polynomialBCHMap_coordinates] using polynomial_family_integer_values_grid P y
  · simpa only [polynomialBCHMap_coordinates] using polynomial_family_integer_values_grid P x
  · simp only [polynomialBCHMap_coordinates]
    exact polynomial_family_integer_congruence P r _ hdegree x y hxy

theorem polynomialBCHMap_coset_periodic_shift (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l r : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) (x z : σ → ℤ) :
    (QuotientGroup.mk (polynomialBCHMap e hnil P (x + (polynomialBCHPeriod e s l P : ℤ) • z)) : _ ⧸ Γ) =
      QuotientGroup.mk (polynomialBCHMap e hnil P x) := by
  apply polynomialBCHMap_coset_eq e hnil Γ l r P hdegree hinner
  intro j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
  exact dvd_mul_right _ _

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial
open scoped Manifold ContDiff TensorProduct

variable {ι σ L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

noncomputable def realPolynomialBCHMap (e : Basis ι ℝ L)
    (P : ι → MvPolynomial σ ℚ) (x : σ → ℝ) : NilpotentLieBCHGroup L s hnil :=
  ⟨e.equivFun.symm (fun i => aeval x (P i))⟩

@[simp] theorem realPolynomialBCHMap_coordinates (e : Basis ι ℝ L)
    (P : ι → MvPolynomial σ ℚ) (x : σ → ℝ) :
    e.equivFun (realPolynomialBCHMap (hnil := hnil) e P x).coord =
      fun i => aeval x (P i) :=
  e.equivFun.apply_symm_apply _

section Smooth

variable [Fintype σ] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [ContinuousSMul ℝ L] [T2Space L]

theorem contMDiff_realPolynomialBCHMap (e : Basis ι ℝ L)
    (P : ι → MvPolynomial σ ℚ) (n : ℕ∞ω) :
    let := NilpotentLieBCHGroup.basisChartedSpace (hnil := hnil) e
    ContMDiff 𝓘(ℝ, σ → ℝ) 𝓘(ℝ, ι → ℝ) n (realPolynomialBCHMap (hnil := hnil) e P) := by
  let := NilpotentLieBCHGroup.basisChartedSpace (hnil := hnil) e
  apply ContMDiff.of_comp_isOpenEmbedding
    (NilpotentLieBCHGroup.basisHomeomorph e).isOpenEmbedding
  have hpoly : ContDiff ℝ n (fun x : σ → ℝ => fun i => aeval x (P i)) :=
    contDiff_pi.mpr (fun i => contDiff_mvPolynomial (P i) n)
  simpa only [Function.comp_def, NilpotentLieBCHGroup.basisHomeomorph_apply,
    realPolynomialBCHMap_coordinates] using hpoly.contMDiff

end Smooth

end Erdos3

namespace Erdos3

open Module MvPolynomial
open scoped TensorProduct

variable {ι σ L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem realPolynomialBCHMap_integer (e : Basis ι ℚ L)
    (P : ι → MvPolynomial σ ℚ) (x : σ → ℤ) :
    realPolynomialBCHMap (hnil := realification_lowerCentralSeries_eq_bot hnil)
      (e.baseChange ℝ) P (fun j => (x j : ℝ)) =
        NilpotentLieBCHGroup.realificationHom (polynomialBCHMap e hnil P x) := by
  apply NilpotentLieBCHGroup.ext
  apply (e.baseChange ℝ).equivFun.injective
  rw [realPolynomialBCHMap_coordinates, NilpotentLieBCHGroup.realificationHom_coordinates]
  funext i
  change aeval (fun j => (x j : ℝ)) (P i) =
    ((e.equivFun (polynomialBCHMap e hnil P x).coord i : ℚ) : ℝ)
  rw [polynomialBCHMap_coordinates]
  change aeval (fun j => (x j : ℝ)) (P i) = ((eval (fun j => (x j : ℚ)) (P i) : ℚ) : ℝ)
  induction P i using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, Rat.cast_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, Rat.cast_mul, hp,
      Rat.cast_intCast]

theorem realification_coset_eq
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
    (a b : NilpotentLieBCHGroup L s hnil)
    (hab : (QuotientGroup.mk a : _ ⧸ Γ) = QuotientGroup.mk b) :
    (QuotientGroup.mk (NilpotentLieBCHGroup.realificationHom a) :
      _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) =
        QuotientGroup.mk (NilpotentLieBCHGroup.realificationHom b) := by
  apply QuotientGroup.eq.mpr
  rw [← map_inv, ← map_mul]
  exact Subgroup.mem_map.mpr ⟨a⁻¹ * b, QuotientGroup.eq.mp hab, rfl⟩

variable [Fintype σ]

theorem realPolynomialBCHMap_coset_eq (e : Basis ι ℚ L)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l r : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (x y : σ → ℤ) (hxy : ∀ j, (polynomialBCHPeriod e s l P : ℤ) ∣ x j - y j) :
    (QuotientGroup.mk (realPolynomialBCHMap (e.baseChange ℝ) P (fun j => (x j : ℝ))) :
      _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) =
        QuotientGroup.mk (realPolynomialBCHMap (e.baseChange ℝ) P (fun j => (y j : ℝ))) := by
  rw [realPolynomialBCHMap_integer, realPolynomialBCHMap_integer]
  exact realification_coset_eq Γ _ _ (polynomialBCHMap_coset_eq e hnil Γ l r P hdegree hinner x y hxy)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.UniformPolynomialPeriodBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MvPolynomial

theorem polynomial_period_cost_le_exp (K r s l D Q : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hD : (D : ℝ) ≤ Real.exp ((p + K) ^ K))
    (hQ : (Q : ℝ) ≤ Real.exp ((p + (r + 3)) ^ (r + 3))) :
    (((l * D * Q ^ s) * Q : ℕ) : ℝ) ≤
      Real.exp ((p + (K + r + s + 10)) ^ (K + r + s + 10)) := by
  let C := K + r + s + 10
  let t := p + C
  have ht : 3 ≤ t := by
    dsimp [t, C]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
  have hC : 1 ≤ C := by dsimp [C]; omega
  have hpT : p ≤ t ^ (C - 1) := by
    apply (show p ≤ t by dsimp [t]; have := Nat.cast_nonneg (α := ℝ) C; linarith).trans
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (show 1 ≤ C - 1 by dsimp [C]; omega)
  have hDT : (p + K) ^ K ≤ t ^ (C - 1) := by
    apply (pow_le_pow_left₀ (by positivity : 0 ≤ p + K) (show p + K ≤ t by
      dsimp [t, C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]) K).trans
    exact pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hQT : ((s : ℝ) + 1) * (p + (r + 3)) ^ (r + 3) ≤ t ^ (C - 1) := by
    have hs : (s : ℝ) + 1 ≤ t := by
      dsimp [t, C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) r]
    have hr : p + (r + 3) ≤ t := by
      dsimp [t, C]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) K, Nat.cast_nonneg (α := ℝ) s]
    calc
      _ ≤ t * t ^ (r + 3) := mul_le_mul hs (pow_le_pow_left₀ (by positivity) hr _) (by positivity) (by linarith)
      _ = t ^ (r + 4) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by dsimp [C]; omega)
  have hQpow : (Q : ℝ) ^ (s + 1) ≤ Real.exp (((s : ℝ) + 1) * (p + (r + 3)) ^ (r + 3)) := by
    simpa only [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one] using
      pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ (s + 1)
  push_cast
  calc
    _ = (l : ℝ) * D * (Q : ℝ) ^ (s + 1) := by rw [pow_succ]; ring
    _ ≤ Real.exp p * Real.exp ((p + K) ^ K) *
        Real.exp (((s : ℝ) + 1) * (p + (r + 3)) ^ (r + 3)) :=
      mul_le_mul (mul_le_mul hl hD (by positivity) (by positivity)) hQpow (by positivity) (by positivity)
    _ = Real.exp (p + (p + K) ^ K + ((s : ℝ) + 1) * (p + (r + 3)) ^ (r + 3)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (t ^ C) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 3 * t ^ (C - 1) := by linarith
        _ ≤ t * t ^ (C - 1) := mul_le_mul_of_nonneg_right ht (by positivity)
        _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hC]
    _ = _ := by simp [t, C]

theorem exists_polynomial_BCH_period_exp_bound (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ)
      (P : ι → MvPolynomial σ ℚ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i, (P i).totalDegree ≤ r) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (∀ i m, (((P i).coeff m).den : ℝ) ≤ Real.exp p) →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ x y : σ → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
          (QuotientGroup.mk (polynomialBCHMap e hnil P x) : _ ⧸ Γ) =
            QuotientGroup.mk (polynomialBCHMap e hnil P y) := by
  obtain ⟨K, hK, hden⟩ := exists_conjugation_denominator_exp_bound s
  refine ⟨K + r + s + 10, by omega, ?_⟩
  intro ι σ L _ _ _ _ e hnil Γ l H P p hl hinner hdegree hp hd hn hH hlb hc hP
  refine ⟨polynomialBCHPeriod e s l P, polynomialBCHPeriod_pos e s l P hl, ?_, ?_⟩
  · simpa only [polynomialBCHPeriod, Nat.cast_add, Nat.cast_ofNat] using
      polynomial_period_cost_le_exp K r s l _ _ hp hlb (hden e H p hp hd hH hc)
        (polynomialFamilyDenominator_degree_budget P r hdegree hp hd hn hP)
  · intro x y hxy
    exact polynomialBCHMap_coset_eq e hnil Γ l r P hdegree hinner x y hxy

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

theorem exists_factor_through_integer_reduction {σ α : Type*}
    (f : (σ → ℤ) → α) (M : ℕ)
    (hf : ∀ x y, (∀ i, (M : ℤ) ∣ x i - y i) → f x = f y) :
    ∃ F : (σ → ZMod M) → α, ∀ x, F (fun i => (x i : ZMod M)) = f x := by
  classical
  let lift : (σ → ZMod M) → σ → ℤ := fun x i => Classical.choose (ZMod.intCast_surjective (x i))
  have hlift (x : σ → ZMod M) (i : σ) : (lift x i : ZMod M) = x i :=
    Classical.choose_spec (ZMod.intCast_surjective (x i))
  refine ⟨fun x => f (lift x), ?_⟩
  intro x
  apply hf
  intro i
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub (x i) (lift (fun j => (x j : ZMod M)) i) M).mp
  exact (hlift (fun j => (x j : ZMod M)) i).symm

theorem exists_polynomial_BCH_finite_quotient (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ)
      (P : ι → MvPolynomial σ ℚ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i, (P i).totalDegree ≤ r) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (∀ i m, (((P i).coeff m).den : ℝ) ≤ Real.exp p) →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ F : (σ → ZMod M) → (NilpotentLieBCHGroup L s hnil ⧸ Γ),
          ∀ x : σ → ℤ, F (fun j => (x j : ZMod M)) = QuotientGroup.mk (polynomialBCHMap e hnil P x) := by
  obtain ⟨C, hC, hperiod⟩ := exists_polynomial_BCH_period_exp_bound s r
  refine ⟨C, hC, ?_⟩
  intro ι σ L _ _ _ _ e hnil Γ l H P p hl hinner hdegree hp hd hn hH hlb hc hP
  obtain ⟨M, hM, hMb, hcong⟩ := hperiod e hnil Γ l H P p hl hinner hdegree hp hd hn hH hlb hc hP
  exact ⟨M, hM, hMb, exists_factor_through_integer_reduction
    (fun x => (QuotientGroup.mk (polynomialBCHMap e hnil P x) : _ ⧸ Γ)) M hcong⟩

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial

theorem polynomialDenominator_dvd_power {σ : Type*} (P : MvPolynomial σ ℚ)
    (q N : ℕ) (hden : ∀ α, (P.coeff α).den ∣ q) (hcard : P.support.card ≤ N) :
    polynomialDenominator P ∣ q ^ N := by
  classical
  have h : polynomialDenominator P ∣ q ^ P.support.card := by
    unfold polynomialDenominator arrayDenominator
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_coe] using
      Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun α : P.support => (P.coeff α.val).den)
        (fun _ : P.support => q) (fun α _ => hden α.val)
  exact h.trans (pow_dvd_pow q hcard)

theorem polynomialFamilyDenominator_dvd_power {ι σ : Type*} [Fintype ι]
    (P : ι → MvPolynomial σ ℚ) (q N : ℕ)
    (hden : ∀ i α, ((P i).coeff α).den ∣ q) (hcard : ∀ i, (P i).support.card ≤ N) :
    polynomialFamilyDenominator P ∣ q ^ (N * Fintype.card ι) := by
  classical
  unfold polynomialFamilyDenominator
  simpa only [Finset.prod_const, Finset.card_univ, ← pow_mul] using
    Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun i => polynomialDenominator (P i))
      (fun _ : ι => q ^ N) (fun i _ => polynomialDenominator_dvd_power (P i) q N (hden i) (hcard i))

variable {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def uniformPolynomialBCHPeriod (e : Basis ι ℚ L) (s r l q : ℕ) : ℕ :=
  let Q := q ^ (((r + 1) * (Fintype.card σ + 1) ^ r) * Fintype.card ι)
  (l * polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) * Q ^ s) * Q

theorem uniformPolynomialBCHPeriod_pos (e : Basis ι ℚ L) (s r l q : ℕ)
    (hl : 0 < l) (hq : 0 < q) : 0 < uniformPolynomialBCHPeriod (σ := σ) e s r l q := by
  unfold uniformPolynomialBCHPeriod
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hl (polynomialFamilyDenominator_pos _))
    (pow_pos (pow_pos hq _) _)) (pow_pos hq _)

theorem polynomialBCHPeriod_dvd_uniform (e : Basis ι ℚ L) (s r l q : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hden : ∀ i α, ((P i).coeff α).den ∣ q) :
    polynomialBCHPeriod e s l P ∣ uniformPolynomialBCHPeriod (σ := σ) e s r l q := by
  have h := polynomialFamilyDenominator_dvd_power P q ((r + 1) * (Fintype.card σ + 1) ^ r)
    hden (fun i => polynomial_support_card_le (P i) (hdegree i))
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd h s)) h

theorem polynomialBCHMap_uniform_coset_eq (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (r l q : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hden : ∀ i α, ((P i).coeff α).den ∣ q)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (x y : σ → ℤ) (hxy : ∀ j, (uniformPolynomialBCHPeriod (σ := σ) e s r l q : ℤ) ∣ x j - y j) :
    (QuotientGroup.mk (polynomialBCHMap e hnil P x) : _ ⧸ Γ) =
      QuotientGroup.mk (polynomialBCHMap e hnil P y) := by
  apply polynomialBCHMap_coset_eq e hnil Γ l r P hdegree hinner x y
  intro j
  exact (Int.natCast_dvd_natCast.mpr (polynomialBCHPeriod_dvd_uniform e s r l q P hdegree hden)).trans (hxy j)

theorem polynomialBCHMap_uniform_inverse_coset_eq (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (r l q : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hden : ∀ i α, ((P i).coeff α).den ∣ q)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (x y : σ → ℤ) (hxy : ∀ j, (uniformPolynomialBCHPeriod (σ := σ) e s r l q : ℤ) ∣ x j - y j) :
    (QuotientGroup.mk (polynomialBCHMap e hnil P x)⁻¹ : _ ⧸ Γ) =
      QuotientGroup.mk (polynomialBCHMap e hnil P y)⁻¹ := by
  have hinv (z : σ → ℤ) : polynomialBCHMap e hnil (fun i => -(P i)) z =
      (polynomialBCHMap e hnil P z)⁻¹ := by
    apply NilpotentLieBCHGroup.ext
    change e.equivFun.symm (fun i => eval (fun j => (z j : ℚ)) (-(P i))) =
      -(e.equivFun.symm (fun i => eval (fun j => (z j : ℚ)) (P i)))
    simp only [map_neg, ← Pi.neg_def]
  have h := polynomialBCHMap_uniform_coset_eq e hnil Γ r l q (fun i => -(P i))
    (fun i => by simpa only [totalDegree_neg] using hdegree i)
    (fun i α => by simpa only [coeff_neg, Rat.neg_den] using hden i α)
    hinner x y hxy
  simpa only [hinv] using h

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial
open scoped TensorProduct

theorem exists_real_polynomial_BCH_finite_quotient (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ L : Type*} [Fintype ι] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ)
      (P : ι → MvPolynomial σ ℚ) (p : ℝ),
      0 < l → scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      (∀ i, (P i).totalDegree ≤ r) →
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (∀ i m, (((P i).coeff m).den : ℝ) ≤ Real.exp p) →
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ F : (σ → ZMod M) →
          (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
            ⧸ Γ.map NilpotentLieBCHGroup.realificationHom),
          ∀ x : σ → ℤ, F (fun j => (x j : ZMod M)) =
            QuotientGroup.mk (realPolynomialBCHMap (e.baseChange ℝ) P (fun j => (x j : ℝ))) := by
  obtain ⟨C, hC, hperiod⟩ := exists_polynomial_BCH_period_exp_bound s r
  refine ⟨C, hC, ?_⟩
  intro ι σ L _ _ _ _ e hnil Γ l H P p hl hinner hdegree hp hd hn hH hlb hc hP
  obtain ⟨M, hM, hMb, hcong⟩ := hperiod e hnil Γ l H P p hl hinner hdegree hp hd hn hH hlb hc hP
  refine ⟨M, hM, hMb, exists_factor_through_integer_reduction
    (fun x : σ → ℤ =>
      (QuotientGroup.mk (realPolynomialBCHMap (e.baseChange ℝ) P (fun j => (x j : ℝ))) :
        _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom)) M ?_⟩
  intro x y hxy
  rw [realPolynomialBCHMap_integer, realPolynomialBCHMap_integer]
  exact realification_coset_eq Γ _ _ (hcong x y hxy)

end Erdos3

end

section

namespace Erdos3

open Module MvPolynomial
open scoped TensorProduct

theorem uniformPolynomialBCHPeriod_le_exp {ι σ L : Type*} [Fintype ι] [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] (e : Basis ι ℚ L) (K s r l q : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hn : (Fintype.card σ : ℝ) ≤ p) (hl : (l : ℝ) ≤ Real.exp p) (hq : (q : ℝ) ≤ Real.exp p)
    (hD : (polynomialFamilyDenominator (conjugationCoordinatePolynomial e s) : ℝ) ≤
      Real.exp ((p + K) ^ K)) :
    (uniformPolynomialBCHPeriod (σ := σ) e s r l q : ℝ) ≤
      Real.exp ((p + (K + r + s + 10)) ^ (K + r + s + 10)) := by
  let N := ((r + 1) * (Fintype.card σ + 1) ^ r) * Fintype.card ι
  let Q := q ^ N
  let t : ℝ := p + (r + 3)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right (by positivity)
  have hdt : (Fintype.card ι : ℝ) ≤ t := hd.trans hpt
  have hnt : (Fintype.card σ : ℝ) + 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hrt : (r : ℝ) + 1 ≤ t := by dsimp [t]; linarith
  have hlength : (N : ℝ) * p ≤ t ^ (r + 3) := by
    dsimp only [N]
    push_cast
    calc
      _ ≤ t * t ^ r * t * t := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hQ : (Q : ℝ) ≤ Real.exp ((p + (r + 3)) ^ (r + 3)) := by
    dsimp only [Q]
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hq N).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr hlength
  exact polynomial_period_cost_le_exp K r s l _ Q hp hl hD hQ

theorem exists_uniformPolynomialBCHPeriod_exp_bound (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ L : Type*} [Fintype ι] [Fintype σ]
      [LieRing L] [LieAlgebra ℚ L]
      (e : Basis ι ℚ L) (l H q : ℕ) (p : ℝ),
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card σ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      (uniformPolynomialBCHPeriod (σ := σ) e s r l q : ℝ) ≤
        Real.exp ((p + C) ^ C) := by
  obtain ⟨K, hK, hden⟩ := exists_conjugation_denominator_exp_bound s
  refine ⟨K + r + s + 10, by omega, ?_⟩
  intro ι σ L _ _ _ _ e l H q p hp hd hn hH hlb hqb hc
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    uniformPolynomialBCHPeriod_le_exp (σ := σ) e K s r l q hp hd hn hlb hqb
    (hden e H p hp hd hH hc)

theorem realPolynomialBCHMap_uniform_cosets {ι σ L : Type*} [Fintype ι] [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L] (e : Basis ι ℚ L) {s : ℕ}
    (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
    (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (r l q : ℕ)
    (P : ι → MvPolynomial σ ℚ) (hdegree : ∀ i, (P i).totalDegree ≤ r)
    (hP : ∀ i α, ((P i).coeff α).den ∣ q)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (x y : σ → ℤ)
    (hxy : ∀ j, (uniformPolynomialBCHPeriod (σ := σ) e s r l q : ℤ) ∣ x j - y j) :
    let f := fun z : σ → ℤ => realPolynomialBCHMap
      (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ) P
      (fun j => (z j : ℝ))
    ((QuotientGroup.mk (f x) : _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) =
      QuotientGroup.mk (f y)) ∧
    ((QuotientGroup.mk (f x)⁻¹ : _ ⧸ Γ.map NilpotentLieBCHGroup.realificationHom) =
      QuotientGroup.mk (f y)⁻¹) := by
  dsimp only
  constructor
  · rw [realPolynomialBCHMap_integer, realPolynomialBCHMap_integer]
    exact realification_coset_eq Γ _ _
      (polynomialBCHMap_uniform_coset_eq e hnil Γ r l q P hdegree hP hinner x y hxy)
  · rw [realPolynomialBCHMap_integer, realPolynomialBCHMap_integer,
      ← map_inv, ← map_inv]
    exact realification_coset_eq Γ _ _
      (polynomialBCHMap_uniform_inverse_coset_eq e hnil Γ r l q P hdegree hP hinner x y hxy)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealifiedPairCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def realPairEquiv :
    (ℝ ⊗[ℚ] (L × L)) ≃ₗ[ℝ] ((ℝ ⊗[ℚ] L) × (ℝ ⊗[ℚ] L)) :=
  TensorProduct.prodRight ℚ ℝ ℝ L L

@[simp] theorem realPairEquiv_tmul (r : ℝ) (x : L × L) :
    realPairEquiv (r ⊗ₜ[ℚ] x) = (r ⊗ₜ[ℚ] x.1, r ⊗ₜ[ℚ] x.2) := rfl

theorem realPairEquiv_first (x : ℝ ⊗[ℚ] (L × L)) :
    (realPairEquiv x).1 = (LinearMap.fst ℚ L L).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]

theorem realPairEquiv_second (x : ℝ ⊗[ℚ] (L × L)) :
    (realPairEquiv x).2 = (LinearMap.snd ℚ L L).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, Prod.snd_add, hx, hy]

theorem realPairEquiv_difference (q : ℚ) (x : ℝ ⊗[ℚ] (L × L)) :
    scaledPairDifference q (realPairEquiv x) =
      (scaledPairDifference (L := L) q).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [realPairEquiv_tmul, LinearMap.baseChange_tmul, scaledPairDifference_apply,
      TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteSumCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ : Type*} [DecidableEq σ]

def coordinateAdditionInputs (i : σ) (x : Option σ → ℤ) : Fin 3 → σ → ℤ :=
  ![Function.update (fun j => x (some j)) i (x (some i) + x none),
    fun j => x (some j), Function.update (fun j => x (some j)) i (x none)]

@[simp] theorem coordinateAdditionInputs_sum (i : σ) (x : Option σ → ℤ) :
    coordinateAdditionInputs i x 0 =
      Function.update (fun j => x (some j)) i (x (some i) + x none) := rfl

@[simp] theorem coordinateAdditionInputs_left (i : σ) (x : Option σ → ℤ) :
    coordinateAdditionInputs i x 1 = (fun j => x (some j)) := rfl

@[simp] theorem coordinateAdditionInputs_right (i : σ) (x : Option σ → ℤ) :
    coordinateAdditionInputs i x 2 = Function.update (fun j => x (some j)) i (x none) := rfl

noncomputable def coordinateAdditionProduct {I : Type*} (f : I → (σ → ℤ) → ℂ)
    (a : Fin 3 → I) (i : σ) (x : Option σ → ℤ) : ℂ :=
  f (a 0) (coordinateAdditionInputs i x 0) * star (f (a 1) (coordinateAdditionInputs i x 1)) *
    star (f (a 2) (coordinateAdditionInputs i x 2))

end Erdos3

end

section

namespace Erdos3

variable {σ : Type*} [DecidableEq σ]

def coordinateConstantInput (i : σ) (h n : ℤ) : σ → ℤ :=
  Function.update (fun _ => n) i h

def coordinatePairInput (i : σ) (a b n : ℤ) : Option σ → ℤ
  | none => b
  | some j => coordinateConstantInput i a n j

theorem coordinatePairInput_sum (i : σ) (a b n : ℤ) :
    coordinateAdditionInputs i (coordinatePairInput i a b n) 0 =
      coordinateConstantInput i (a + b) n := by
  simp [coordinateAdditionInputs, coordinatePairInput, coordinateConstantInput]

theorem coordinatePairInput_left (i : σ) (a b n : ℤ) :
    coordinateAdditionInputs i (coordinatePairInput i a b n) 1 = coordinateConstantInput i a n := rfl

theorem coordinatePairInput_right (i : σ) (a b n : ℤ) :
    coordinateAdditionInputs i (coordinatePairInput i a b n) 2 = coordinateConstantInput i b n := by
  simp [coordinateAdditionInputs, coordinatePairInput, coordinateConstantInput]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ : Type*} [DecidableEq σ] {n : ℕ}

def finiteSumCoordinateInput (i : σ) (x : (σ ⊕ Fin n) → ℤ) : σ → ℤ :=
  Function.update (fun j => x (Sum.inl j)) i (∑ a : Fin n, x (Sum.inr a))

def finiteTermCoordinateInput (i : σ) (a : Fin n) (x : (σ ⊕ Fin n) → ℤ) : σ → ℤ :=
  Function.update (fun j => x (Sum.inl j)) i (x (Sum.inr a))

def finiteSumCoordinateHom (i j : σ) : (((σ ⊕ Fin n) → ℤ) →+ ℤ) where
  toFun x := finiteSumCoordinateInput i x j
  map_zero' := by simp [finiteSumCoordinateInput]
  map_add' x y := by
    simp only [finiteSumCoordinateInput, Function.update_apply, Pi.add_apply,
      Finset.sum_add_distrib]
    split_ifs <;> rfl

def finiteTermCoordinateHom (i : σ) (a : Fin n) (j : σ) : (((σ ⊕ Fin n) → ℤ) →+ ℤ) where
  toFun x := finiteTermCoordinateInput i a x j
  map_zero' := by simp [finiteTermCoordinateInput]
  map_add' x y := by
    simp only [finiteTermCoordinateInput, Function.update_apply, Pi.add_apply]
    split_ifs <;> rfl

theorem finiteSumCoordinateInput_one (i : σ) (x : (σ ⊕ Fin 1) → ℤ) :
    finiteSumCoordinateInput i x = finiteTermCoordinateInput i 0 x := by
  simp only [finiteSumCoordinateInput, finiteTermCoordinateInput, Fin.sum_univ_one]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SmoothSpatialCostBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem selectedColumn_card {I J : Type*} [Fintype I] [Fintype J] (s : I ↪ J) :
    Fintype.card I + Fintype.card (UnselectedColumn s) = Fintype.card J := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (selectedColumnEquiv s)

theorem selectedSpatial_dimension {I J N : Type*} [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) :
    Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N) =
      1 + Fintype.card J + Fintype.card N := by
  have h := selectedColumn_card s
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

theorem scalarSpatialIndexAllowance_le_exp (I : Type*) [Fintype I] {B : ℕ} {R : ℝ}
    (hB : (B : ℝ) ≤ Real.exp R) :
    scalarSpatialIndexAllowance I B ≤ Real.exp ((Fintype.card I + 1 : ℝ) * R) := by
  unfold scalarSpatialIndexAllowance
  calc
    _ ≤ (Real.exp R)^(Fintype.card I + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hB _
    _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl

theorem scalarSpatialInverseAllowance_le_exp (I : Type*) [Fintype I] {B : ℕ} {R : ℝ}
    (hB : (B : ℝ) ≤ Real.exp R) :
    scalarSpatialInverseAllowance I B ≤
      Real.exp ((Fintype.card I + 1 : ℝ) + (Fintype.card I + 1 : ℝ)^2 + R) := by
  have hn : (Fintype.card I + 1 : ℝ) ≤ Real.exp (Fintype.card I + 1 : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card I + 1 : ℝ)]
  have hf : ((Fintype.card I + 1).factorial : ℝ) ≤ Real.exp ((Fintype.card I + 1 : ℝ)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using factorial_le_exp_sq (Fintype.card I + 1)
  unfold scalarSpatialInverseAllowance
  calc
    _ ≤ Real.exp (Fintype.card I + 1 : ℝ) * Real.exp ((Fintype.card I + 1 : ℝ)^2) * Real.exp R := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]

end Erdos3

end

section

namespace Erdos3

noncomputable def smoothSpatialMeshThreshold (I J N : Type*)
    [Fintype I] [Fintype J] [Fintype N] (L : ℕ) : ℝ :=
  2 * 4 ^ (1 + Fintype.card J + Fintype.card N) *
    (1 + Fintype.card J + Fintype.card N : ℝ) * probabilityProfileLipschitz *
      (((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I)

theorem smoothSpatial_profile_dimensions {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) :
    Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) = 1 + Fintype.card J ∧
    Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I) =
      1 + Fintype.card J + Fintype.card N := by
  have h := selectedColumn_card s
  simp only [Fintype.card_sum, Fintype.card_unit]
  omega

theorem smoothSpatial_mesh_conditions {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) {L : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hlarge : smoothSpatialMeshThreshold I J N L ≤ ρ) :
    ((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I ≤ ρ ∧
    4 ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) *
      (((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) : ℝ) *
        probabilityProfileLipschitz) *
      ((((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I) / ρ) ≤ 1 / 2 := by
  let d := 1 + Fintype.card J + Fintype.card N
  let D : ℝ := ((Fintype.card I).factorial : ℝ) * (L : ℝ)^Fintype.card I
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by dsimp [d]; omega)
  have hA : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hpow : (1 : ℝ) ≤ 4 ^ d := one_le_pow₀ (by norm_num)
  have hfactor : 1 ≤ 2 * (4 : ℝ) ^ d * d * probabilityProfileLipschitz := by
    have hprod : (1 : ℝ) ≤ 4 ^ d * d * probabilityProfileLipschitz := by
      calc
        1 = 1 * 1 * 1 := by norm_num
        _ ≤ 4 ^ d * d * probabilityProfileLipschitz :=
          mul_le_mul (mul_le_mul hpow hd zero_le_one (by positivity)) hA
            (by norm_num) (by positivity)
    nlinarith
  have hl : 2 * (4 : ℝ)^d * d * probabilityProfileLipschitz * D ≤ ρ := by
    simpa only [smoothSpatialMeshThreshold, d, D, Nat.cast_add, Nat.cast_one] using hlarge
  refine ⟨(le_mul_of_one_le_left hD hfactor).trans hl, ?_⟩
  have hc : (Fintype.card (UnselectedColumn s ⊕ N) : ℝ) + Fintype.card (Unit ⊕ I) = d := by
    exact_mod_cast (smoothSpatial_profile_dimensions (N := N) s).2
  rw [selectedSpatial_dimension s, hc]
  change (4 : ℝ)^d * ((d : ℝ) * probabilityProfileLipschitz) * (D / ρ) ≤ 1 / 2
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  have he : (4 : ℝ)^d * ((d : ℝ) * probabilityProfileLipschitz) * (D / ρ) * 2 =
      (2 * 4^d * d * probabilityProfileLipschitz * D) / ρ := by ring
  rw [he]
  exact (div_le_one hρ).mpr hl

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def smoothSpatialDiscretizationCost {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M L : ℕ) : ℝ :=
  (normalizedFiberErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
    (scalarSpatialIndexAllowance I M) (scalarSpatialInverseAllowance I M)
    (Fintype.card (UnselectedColumn s ⊕ N)) 1 1
    ((Fintype.card (UnselectedColumn s ⊕ N)+Fintype.card (Unit ⊕ I))*probabilityProfileLipschitz) *
      (Fintype.card (Unit ⊕ I)).factorial) * (L : ℝ)^Fintype.card (Unit ⊕ I)

noncomputable def smoothSpatialDisplacementCost {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M : ℕ) : ℝ :=
  scalarSpatialIndexAllowance I M *
    spatialKernelErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s))
      (scalarSpatialInverseAllowance I M) 1
      ((Fintype.card (UnselectedColumn s)+Fintype.card (Unit ⊕ I))*probabilityProfileLipschitz) *
    Fintype.card N

theorem smoothSpatialError_decomposition {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M L : ℕ) (ρ ξ : ℝ) :
    smoothSpatialError N s M L ρ ξ =
      smoothSpatialDiscretizationCost N s M L/ρ+smoothSpatialDisplacementCost N s M*ξ := by
  unfold smoothSpatialError smoothSpatialDiscretizationCost smoothSpatialDisplacementCost
  ring

theorem smoothSpatialDiscretizationCost_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M L : ℕ) :
    0 ≤ smoothSpatialDiscretizationCost N s M L := by
  unfold smoothSpatialDiscretizationCost normalizedFiberErrorConstant integerFiberErrorConstant
    scalarSpatialIndexAllowance scalarSpatialInverseAllowance
  positivity

theorem smoothSpatialDisplacementCost_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M : ℕ) :
    0 ≤ smoothSpatialDisplacementCost N s M := by
  unfold smoothSpatialDisplacementCost spatialKernelErrorConstant
    scalarSpatialIndexAllowance scalarSpatialInverseAllowance
  positivity

theorem smoothSpatial_error_choices {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (M L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let ρ := twoTermErrorResolution (smoothSpatialMeshThreshold I J N L)
      (smoothSpatialDiscretizationCost N s M L) ε
    let ξ := twoTermErrorWidth (smoothSpatialDisplacementCost N s M) ε
    0 < ρ ∧ smoothSpatialMeshThreshold I J N L ≤ ρ ∧
    0 < ξ ∧ ξ ≤ 1 ∧ smoothSpatialError N s M L ρ ξ ≤ ε := by
  dsimp only
  rw [smoothSpatialError_decomposition]
  exact twoTermErrorChoices_spec (by unfold smoothSpatialMeshThreshold; positivity)
    (smoothSpatialDiscretizationCost_nonneg N s M L) (smoothSpatialDisplacementCost_nonneg N s M) hε

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def spatialProfileLog (j d : ℕ) (p : ℝ) : ℝ :=
  (j+1)*p+(j : ℝ)^2+2*j+d+probabilityProfileLipschitz+1

theorem spatialProfileLog_nonneg (j d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ spatialProfileLog j d p := by unfold spatialProfileLog; positivity

theorem spatialProfileLog_bounds {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) {M : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) :
    let j := Fintype.card (Unit ⊕ I)
    let d := Fintype.card (UnselectedColumn s ⊕ N)
    let P := spatialProfileLog j d p
    scalarSpatialIndexAllowance I M ≤ Real.exp P ∧
    scalarSpatialInverseAllowance I M ≤ Real.exp P ∧
    (d : ℝ) ≤ Real.exp P ∧
    ((d+j : ℝ)*probabilityProfileLipschitz) ≤ Real.exp P := by
  dsimp only
  let j := Fintype.card (Unit ⊕ I)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  have hj : (Fintype.card I+1 : ℝ) = j := by
    simp only [j, Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    ring
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ probabilityProfileLipschitz := NNReal.coe_nonneg _
  have hG := scalarSpatialIndexAllowance_le_exp I hM
  have hU := scalarSpatialInverseAllowance_le_exp I hM
  rw [hj] at hG hU
  have hn : (d+j : ℝ) ≤ Real.exp (d+j : ℝ) := by
    linarith [Real.add_one_le_exp (d+j : ℝ)]
  have hk : (probabilityProfileLipschitz : ℝ) ≤ Real.exp probabilityProfileLipschitz := by
    linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
  refine ⟨hG.trans (Real.exp_le_exp.mpr ?_), hU.trans (Real.exp_le_exp.mpr ?_), ?_, ?_⟩
  · change (j : ℝ)*p ≤ spatialProfileLog j d p
    unfold spatialProfileLog
    nlinarith
  · change (j : ℝ)+j^2+p ≤ spatialProfileLog j d p
    unfold spatialProfileLog
    nlinarith
  · calc
      (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
      _ ≤ Real.exp (spatialProfileLog j d p) := by
        apply Real.exp_le_exp.mpr
        unfold spatialProfileLog
        nlinarith
  · calc
      (d+j : ℝ)*probabilityProfileLipschitz ≤
          Real.exp (d+j : ℝ)*Real.exp probabilityProfileLipschitz :=
        mul_le_mul hn hk hκ (Real.exp_pos _).le
      _ = Real.exp ((d+j : ℝ)+probabilityProfileLipschitz) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (spatialProfileLog j d p) := by
        apply Real.exp_le_exp.mpr
        unfold spatialProfileLog
        nlinarith

noncomputable def spatialDiscretizationLog (j d : ℕ) (p l : ℝ) : ℝ :=
  let P := spatialProfileLog j d p
  2*(j : ℝ)^2+(2*j+4)*P+(j+2*d)*(P+4)+4+j*l

theorem smoothSpatialDiscretizationCost_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) {M L : ℕ} {p l : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) (hL : (L : ℝ) ≤ Real.exp l) :
    smoothSpatialDiscretizationCost N s M L ≤
      Real.exp (spatialDiscretizationLog (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s ⊕ N)) p l) := by
  let j := Fintype.card (Unit ⊕ I)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  let P := spatialProfileLog j d p
  obtain ⟨hG, hU, hV, hK⟩ := spatialProfileLog_bounds N s hp hM
  have hP : 0 ≤ P := spatialProfileLog_nonneg j d hp
  have hone : (1 : ℝ) ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hc := coefficientComparisonConstant_le_exp j d
    ((d+j)*probabilityProfileLipschitz) hP
    (by unfold scalarSpatialIndexAllowance; positivity)
    (by unfold scalarSpatialInverseAllowance; positivity)
    (Nat.cast_nonneg d) zero_le_one zero_le_one zero_le_one
    hG hU hV hone hone (by simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast] using hK) hone
  simp only [one_pow, mul_one] at hc
  unfold smoothSpatialDiscretizationCost
  calc
    _ ≤ Real.exp (2*(j : ℝ)^2+(2*j+4)*P+(j+2*d)*(P+4)+4) * (Real.exp l)^j :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hL j) (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; rfl

theorem spatialKernelErrorConstant_le_exp (j e : ℕ) {U P : ℝ} (K : ℝ≥0)
    (hU0 : 0 ≤ U) (hU : U ≤ Real.exp P) (hK : (K : ℝ) ≤ Real.exp P) :
    spatialKernelErrorConstant j e U 1 K ≤
      Real.exp ((j : ℝ)^2+(j+2)*P+2*e) := by
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  unfold spatialKernelErrorConstant
  norm_num only [mul_one]
  calc
    _ ≤ (Real.exp ((j : ℝ)^2)*(Real.exp P)^j)*(Real.exp 2)^e*Real.exp P*Real.exp P := by
      gcongr
      exact factorial_le_exp_sq j
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      ring

noncomputable def spatialDisplacementLog (j d e n : ℕ) (p : ℝ) : ℝ :=
  (j : ℝ)^2+(j+3)*spatialProfileLog j d p+2*e+n

theorem smoothSpatialDisplacementCost_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) {M : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) :
    smoothSpatialDisplacementCost N s M ≤
      Real.exp (spatialDisplacementLog (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s ⊕ N)) (Fintype.card (UnselectedColumn s))
        (Fintype.card N) p) := by
  let j := Fintype.card (Unit ⊕ I)
  let d := Fintype.card (UnselectedColumn s ⊕ N)
  let e := Fintype.card (UnselectedColumn s)
  let P := spatialProfileLog j d p
  obtain ⟨hG, hU, _, hK⟩ := spatialProfileLog_bounds N s hp hM
  have he : (e : ℝ) ≤ d := by
    simp only [d, e, Fintype.card_sum, Nat.cast_add]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hsmall : ((e+j : ℝ)*probabilityProfileLipschitz) ≤ Real.exp P := by
    apply le_trans _ hK
    gcongr
  have hc := spatialKernelErrorConstant_le_exp j e ((e+j)*probabilityProfileLipschitz)
    (by unfold scalarSpatialInverseAllowance; positivity) hU
    (by simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast] using hsmall)
  have hn : (Fintype.card N : ℝ) ≤ Real.exp (Fintype.card N : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card N : ℝ)]
  unfold smoothSpatialDisplacementCost
  calc
    _ ≤ Real.exp P * Real.exp ((j : ℝ)^2+(j+2)*P+2*e) * Real.exp (Fintype.card N : ℝ) := by
      apply mul_le_mul _ hn (Nat.cast_nonneg _) (by positivity)
      exact mul_le_mul hG hc (by unfold spatialKernelErrorConstant scalarSpatialInverseAllowance; positivity)
        (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [spatialDisplacementLog, P]
      ring

noncomputable def spatialMeshLog (a b n : ℕ) (l : ℝ) : ℝ :=
  2+5*(1+b+n)+probabilityProfileLipschitz+(a : ℝ)^2+a*l

theorem smoothSpatialMeshThreshold_le_exp (I J N : Type*)
    [Fintype I] [Fintype J] [Fintype N] {L : ℕ} {l : ℝ}
    (hL : (L : ℝ) ≤ Real.exp l) :
    smoothSpatialMeshThreshold I J N L ≤
      Real.exp (spatialMeshLog (Fintype.card I) (Fintype.card J) (Fintype.card N) l) := by
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hd : (1+Fintype.card J+Fintype.card N : ℝ) ≤
      Real.exp (1+Fintype.card J+Fintype.card N : ℝ) := by
    linarith [Real.add_one_le_exp (1+Fintype.card J+Fintype.card N : ℝ)]
  have hk : (probabilityProfileLipschitz : ℝ) ≤ Real.exp probabilityProfileLipschitz := by
    linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
  unfold smoothSpatialMeshThreshold
  calc
    _ ≤ Real.exp 2 * (Real.exp 4)^(1+Fintype.card J+Fintype.card N) *
        Real.exp (1+Fintype.card J+Fintype.card N : ℝ) * Real.exp probabilityProfileLipschitz *
        (Real.exp ((Fintype.card I : ℝ)^2)*(Real.exp l)^Fintype.card I) := by
      gcongr
      exact factorial_le_exp_sq _
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      simp only [← Real.exp_add]
      congr 1
      dsimp [spatialMeshLog]
      push_cast
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SmoothSpatialKernelRegularity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def smoothSpatialOutputLaw {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (D : Matrix I J ℤ) (C : Matrix (Unit ⊕ I) N ℤ)
    (H L : ℝ) (Q : N → ℝ) (hH : 0 < H) (hL : 0 < L) (hQ : ∀ j, 0 < Q j) :
    PMF ((Unit ⊕ I) → ℤ) :=
  smoothMatrixImagePMF (Matrix.fromCols (rootDifferenceMatrix root D) C)
    (Sum.elim (spatialPivotScale J H L) Q)
    (fun k => Sum.rec (spatialPivotScale_pos J hH hL) hQ k)

noncomputable def smoothSpatialKernelDensity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hA : (selectedSpatialPivot root D s).det ≠ 0)
    (H L : ℝ) (hH : 0 < H) (hL : 0 < L) : ((Unit ⊕ I) → ℝ) → ℝ :=
  normalizedFiberDensity (selectedSpatialPivot root D s) hA (selectedSpatialFreeColumns root D s)
    (spatialPivotScale I H L) (fun _ => H) (fun _ => H / L)
    (spatialPivotScale_pos I hH hL) (fun _ => hH) (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))

theorem goodScalarKernelTuple_selected_period {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {L B : ℕ} {κ : ℝ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L)
    (root : J → ℤ) (hx : GoodScalarKernelTuple s κ B x) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B ∧
      integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) := by
  obtain ⟨m, hm, hmB, hp⟩ := rootDifferenceMatrix_bounded_period root (scalarCubeDifferenceMatrix x) hx.2
  exact ⟨m, hm, hmB, by rwa [selectedSpatial_full_image]⟩

theorem smoothSpatial_original_error {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    {L B : ℕ} {H ρ ξ : ℝ}
    (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H)
    (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x) (hroot : ∀ j, |root j| ≤ (L : ℤ))
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ) (hQ : ∀ j, 0 < Q j)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * H)
    (hρ : 0 < ρ) (hscale : ρ ≤ H / L) (hscaleQ : ∀ j, ρ ≤ Q j)
    (hlarge : smoothSpatialMeshThreshold I J N L ≤ ρ) :
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hB)) hx
    ∀ v, |(∏ _i : Unit ⊕ I, H) *
        (smoothSpatialOutputLaw root (scalarCubeDifferenceMatrix x) C H L Q hH
          (by exact_mod_cast hL) hQ v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) C)
        (fun _ => H) (smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hA
          H L hH (by exact_mod_cast hL)) v| ≤ smoothSpatialError N s B L ρ ξ := by
  obtain ⟨hsmall, hsmallMass⟩ := smoothSpatial_mesh_conditions s hρ hlarge
  have h := (smoothSpatial_probability_comparison s x root hB hL hH hx hroot C Q hQ
    hξ0 hξ1 hC hρ hscale hscaleQ hsmall hsmallMass).1
  rw [smoothSelectedSpatial_original_law root (scalarCubeDifferenceMatrix x) s C
    hH (by exact_mod_cast hL) Q hQ] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def smoothSpatialDensityCap {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) : ℝ :=
  (Fintype.card (Unit ⊕ I)).factorial *
    (scalarSpatialInverseAllowance I B)^Fintype.card (Unit ⊕ I) * 2^Fintype.card (UnselectedColumn s)

noncomputable def smoothSpatialDensityLip {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) : ℝ :=
  smoothSpatialDensityCap s B *
    ((Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) * probabilityProfileLipschitz) *
      scalarSpatialInverseAllowance I B

theorem smoothSpatialDensityCap_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) : 0 ≤ smoothSpatialDensityCap s B := by
  unfold smoothSpatialDensityCap scalarSpatialInverseAllowance
  positivity

theorem smoothSpatialDensityLip_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) : 0 ≤ smoothSpatialDensityLip s B := by
  unfold smoothSpatialDensityLip
  have h := smoothSpatialDensityCap_nonneg s B
  unfold scalarSpatialInverseAllowance
  positivity

theorem smoothSpatialKernelDensity_bounds {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {L B : ℕ} {H : ℝ} (s : I ↪ J) (x : J → IntegerScalarCubeBox I L) (root : J → ℤ)
    (hB : 0 < B) (hL : 0 < L) (hH : 0 < H)
    (hx : GoodScalarKernelTuple s (1 / (B : ℝ)) B x) (hroot : ∀ j, |root j| ≤ (L : ℤ)) :
    let hA := goodScalarKernelTuple_spatial_det_ne_zero s x root
      (one_div_pos.mpr (by exact_mod_cast hB)) hx
    let f := smoothSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hA H L hH (by exact_mod_cast hL)
    (∀ y, |f y| ≤ smoothSpatialDensityCap s B) ∧
      LipschitzWith (Real.toNNReal (smoothSpatialDensityLip s B)) f := by
  have hBp : (0 : ℝ) < B := by exact_mod_cast hB
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  let A := selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s
  have hA : A.det ≠ 0 := goodScalarKernelTuple_spatial_det_ne_zero s x root (one_div_pos.mpr hBp) hx
  let E := normalizedPivotEquiv A hA (spatialPivotScale I H L) (fun _ => H)
    (spatialPivotScale_pos I hH hLp) (fun _ => hH)
  have hi : ‖E.symm.toContinuousLinearMap‖ ≤ scalarSpatialInverseAllowance I B := by
    simpa only [E, A, scalarSpatialInverseAllowance, one_div, div_inv_eq_mul] using
      scalarSpatialPivot_inverse_bound s x root (one_div_pos.mpr hBp) hx hH hL hroot
  constructor
  · intro y
    have h := pivotOutputDensity_abs_le_uniform E
      (matrixSupCLM (normalizedIntegerColumns (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s)
        (fun _ => H / L) (fun _ => H))) (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I))
      zero_le_one zero_le_one (smoothSplitProfile_zero_outside _ _) (smoothSplitProfile_norm_le _ _) hi y
    simpa only [smoothSpatialKernelDensity, normalizedFiberDensity, smoothSpatialDensityCap,
      E, A, mul_one] using h
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, Real.coe_toNNReal _ (smoothSpatialDensityLip_nonneg s B)]
    have h := pivotOutputDensity_output_bound_uniform E
      (matrixSupCLM (normalizedIntegerColumns (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s)
        (fun _ => H / L) (fun _ => H))) (smoothSplitProfile_lipschitz (UnselectedColumn s) (Unit ⊕ I))
      zero_le_one (smoothSplitProfile_zero_outside _ _) hi v w
    simpa only [smoothSpatialKernelDensity, normalizedFiberDensity, smoothSpatialDensityLip,
      smoothSpatialDensityCap, E, A, mul_one, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      dist_eq_norm, mul_assoc] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmoothVectorSpatialLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def smoothVectorSpatialOutputLaw {D I J N : Type*}
    [Fintype D] [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (M : Matrix I J ℤ) (C : D → Matrix (Unit ⊕ I) N ℤ)
    (H : D → ℝ) (L : ℝ) (Q : D → N → ℝ)
    (hH : ∀ d, 0 < H d) (hL : 0 < L) (hQ : ∀ d j, 0 < Q d j) :
    PMF (D → (Unit ⊕ I) → ℤ) :=
  independentProductPMF (fun d => smoothSpatialOutputLaw root M (C d) (H d) L (Q d) (hH d) hL (hQ d))

theorem smoothVectorSpatialOutputLaw_scaled {D I J N : Type*}
    [Fintype D] [Fintype I] [Fintype J] [Fintype N]
    (root : J → ℤ) (M : Matrix I J ℤ) (C : D → Matrix (Unit ⊕ I) N ℤ)
    (H : D → ℝ) (L : ℝ) (Q : D → N → ℝ)
    (hH : ∀ d, 0 < H d) (hL : 0 < L) (hQ : ∀ d j, 0 < Q d j)
    (v : D → (Unit ⊕ I) → ℤ) :
    (∏ d, ∏ _i : Unit ⊕ I, H d) * (smoothVectorSpatialOutputLaw root M C H L Q hH hL hQ v).toReal =
      ∏ d, ((∏ _i : Unit ⊕ I, H d) *
        (smoothSpatialOutputLaw root M (C d) (H d) L (Q d) (hH d) hL (hQ d) (v d)).toReal) := by
  rw [smoothVectorSpatialOutputLaw, independentProductPMF_toReal, Finset.prod_mul_distrib]

theorem smoothSpatialError_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (s : I ↪ J) (B L : ℕ) {ρ ξ : ℝ}
    (hρ : 0 ≤ ρ) (hξ : 0 ≤ ξ) : 0 ≤ smoothSpatialError N s B L ρ ξ := by
  unfold smoothSpatialError normalizedFiberErrorConstant integerFiberErrorConstant
    spatialKernelErrorConstant scalarSpatialIndexAllowance scalarSpatialInverseAllowance
  positivity

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteGoodPartTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

theorem exists_weight_pos (p : FiniteProbabilityWeights Ω) : ∃ x, 0 < p.weight x := by
  by_contra h
  push Not at h
  have hs : (∑ x, p.weight x) ≤ 0 := Finset.sum_nonpos (fun x _ => h x)
  rw [p.total] at hs
  norm_num at hs

theorem exists_weight_ne_zero (p : FiniteProbabilityWeights Ω) : ∃ x, p.weight x ≠ 0 := by
  obtain ⟨x, hx⟩ := p.exists_weight_pos
  exact ⟨x, hx.ne'⟩

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem complexMean_goodPart_comparison {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (Good : X → Prop)
    (f : X → ℂ) (g : ∀ x, Good x → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hgood : ∀ x (hx : Good x), ‖f x - g x hx‖ ≤ ε) :
    ‖p.complexMean f - p.complexMean (fun x => if hx : Good x then g x hx else 0)‖ ≤
      ε + p.eventProbability (fun x => ¬Good x) := by
  have hpoint (x : X) :
      ‖f x - (if hx : Good x then g x hx else 0)‖ ≤ ε + if ¬Good x then 1 else 0 := by
    by_cases hx : Good x
    · simpa only [hx, dite_eq_left, not_true_eq_false, ite_false, add_zero] using hgood x hx
    · simpa only [hx, dite_eq_right, not_false_eq_true, ite_true, sub_zero] using
        (hf x).trans (by linarith : (1 : ℝ) ≤ ε + 1)
  apply (p.norm_complexMean_sub_le _ _ _ (fun x _ => hpoint x)).trans_eq
  unfold eventProbability mean
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : Good x <;> simp [hx]

noncomputable def goodPartBaseMean {X B : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (bases : Finset B) (Good : X → Prop)
    (reference : ∀ x, Good x → B → ℂ) : ℂ :=
  p.complexMean (fun x => if hx : Good x then 𝔼 base ∈ bases, reference x hx base else 0)

theorem complexMean_goodPart_base_comparison {X B : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (bases : Finset B) (hbases : bases.Nonempty)
    (Good : X → Prop) (f : X → B → ℂ) (reference : ∀ x, Good x → B → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ x, ‖𝔼 base ∈ bases, f x base‖ ≤ 1)
    (hgood : ∀ x (hx : Good x) base, base ∈ bases → ‖f x base - reference x hx base‖ ≤ ε) :
    ‖p.complexMean (fun x => 𝔼 base ∈ bases, f x base) -
      p.goodPartBaseMean bases Good reference‖ ≤ ε + p.eventProbability (fun x => ¬Good x) := by
  apply p.complexMean_goodPart_comparison Good _ _ hε hf
  intro x hx
  have h := (uniformFinset bases hbases).norm_complexMean_sub_le
    (fun base => f x base.val) (fun base => reference x hx base.val) (fun _ => ε)
    (fun base _ => hgood x hx base.val base.property)
  rw [uniformFinset_complexMean bases hbases (f x),
    uniformFinset_complexMean bases hbases (reference x hx), mean_const] at h
  exact h

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X : Type*} [Fintype X]

theorem complexMean_div (p : FiniteProbabilityWeights X) (f : X → ℂ) (z : ℂ) :
    p.complexMean (fun x => f x / z) = p.complexMean f / z := by
  simp only [complexMean, mul_div_assoc, Finset.sum_div]

theorem exists_positive_weight_ge_mean (p : FiniteProbabilityWeights X) (f : X → ℝ) :
    ∃ x, 0 < p.weight x ∧ p.mean f ≤ f x := by
  let A := Finset.univ.filter (fun x => 0 < p.weight x)
  have hA : A.Nonempty := by
    obtain ⟨x, hx⟩ := p.exists_weight_pos
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hmax⟩ := A.exists_max_image f hA
  refine ⟨x, (Finset.mem_filter.mp hx).2, ?_⟩
  calc
    p.mean f ≤ p.mean (fun _ => f x) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : 0 < p.weight y
      · exact mul_le_mul_of_nonneg_left
          (hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)) hy.le
      · have hz : p.weight y = 0 := le_antisymm (le_of_not_gt hy) (p.nonneg y)
        simp only [hz, zero_mul, le_refl]
    _ = f x := p.mean_const _

theorem exists_positive_weight_ge_complexMean_re (p : FiniteProbabilityWeights X) (f : X → ℂ) :
    ∃ x, 0 < p.weight x ∧ (p.complexMean f).re ≤ (f x).re := by
  rw [p.complexMean_re]
  exact p.exists_positive_weight_ge_mean _

theorem exists_good_base_of_le_re {B : Type*} (p : FiniteProbabilityWeights X)
    (bases : Finset B) (hbases : bases.Nonempty) (Good : X → Prop)
    (f : ∀ x, Good x → B → ℂ) {η : ℝ} (hη : 0 < η)
    (hmean : η ≤ (p.goodPartBaseMean bases Good f).re) :
    ∃ (x : X) (hx : Good x) (b : B),
      0 < p.weight x ∧ b ∈ bases ∧ η ≤ (f x hx b).re := by
  obtain ⟨x, hx, hhigh⟩ := p.exists_positive_weight_ge_complexMean_re
    (fun x => if hx : Good x then 𝔼 b ∈ bases, f x hx b else 0)
  have hselected := hmean.trans hhigh
  by_cases hg : Good x
  · simp only [hg, dite_true] at hselected
    rw [← uniformFinset_complexMean bases hbases (f x hg)] at hselected
    obtain ⟨b, _, hb⟩ := (uniformFinset bases hbases).exists_positive_weight_ge_complexMean_re
      (fun b => f x hg b.val)
    exact ⟨x, hg, b.val, hx, b.property, hselected.trans hb⟩
  · simp only [hg, dite_false, Complex.zero_re] at hselected
    exact (not_le_of_gt hη hselected).elim

theorem exists_normalized_good_cell_of_le_re {B : Type*}
    (p : FiniteProbabilityWeights X) (bases : Finset B) (hbases : bases.Nonempty)
    (Good : X → Prop)
    {R : ∀ x, Good x → B → Type*} [∀ x hx b, Fintype (R x hx b)]
    {C : ∀ x hx b, R x hx b → Type*} [∀ x hx b r, Fintype (C x hx b r)]
    (residue : ∀ x hx b, FiniteProbabilityWeights (R x hx b))
    (cell : ∀ x hx b r, FiniteProbabilityWeights (C x hx b r))
    (value : ∀ x hx b r, C x hx b r → ℂ) (Z : ℂ)
    {η : ℝ} (hη : 0 < η)
    (hmean : η ≤ (p.goodPartBaseMean bases Good (fun x hx b =>
      (residue x hx b).complexMean (fun r =>
        (cell x hx b r).complexMean (value x hx b r)) / Z)).re) :
    ∃ (x : X) (hx : Good x) (b : B) (r : R x hx b) (c : C x hx b r),
      0 < p.weight x ∧ b ∈ bases ∧ 0 < (residue x hx b).weight r ∧
      0 < (cell x hx b r).weight c ∧ η ≤ (value x hx b r c / Z).re := by
  obtain ⟨x, hx, b, hpx, hb, hvalue⟩ :=
    p.exists_good_base_of_le_re bases hbases Good _ hη hmean
  rw [← complexMean_div] at hvalue
  obtain ⟨r, hr, hvr⟩ := (residue x hx b).exists_positive_weight_ge_complexMean_re
    (fun r => (cell x hx b r).complexMean (value x hx b r) / Z)
  have hcell := hvalue.trans hvr
  rw [← complexMean_div] at hcell
  obtain ⟨c, hc, hvc⟩ := (cell x hx b r).exists_positive_weight_ge_complexMean_re
    (fun c => value x hx b r c / Z)
  exact ⟨x, hx, b, r, c, hpx, hb, hr, hc, hcell.trans hvc⟩

theorem exists_good_base_of_comparison {B : Type*}
    (p : FiniteProbabilityWeights X) (bases : Finset B) (hbases : bases.Nonempty)
    (Good : X → Prop) (f : ∀ x, Good x → B → ℂ)
    {source : ℂ} {δ ε : ℝ} (hδ : 0 < δ)
    (hcomparison : ‖source - p.goodPartBaseMean bases Good f‖ ≤ ε)
    (hsource : δ + ε ≤ source.re) :
    ∃ (x : X) (hx : Good x) (b : B),
      0 < p.weight x ∧ b ∈ bases ∧ δ ≤ (f x hx b).re := by
  apply p.exists_good_base_of_le_re bases hbases Good f hδ
  have herror := (Complex.re_le_norm (source - p.goodPartBaseMean bases Good f)).trans
    hcomparison
  rw [Complex.sub_re] at herror
  linarith

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem goodPartBaseMean_sub_norm_le {X B : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (bases : Finset B) (hbases : bases.Nonempty)
    (Good : X → Prop) (f g : ∀ x, Good x → B → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ x (hx : Good x) b, b ∈ bases → ‖f x hx b - g x hx b‖ ≤ ε) :
    ‖p.goodPartBaseMean bases Good f - p.goodPartBaseMean bases Good g‖ ≤ ε := by
  unfold goodPartBaseMean
  apply (p.norm_complexMean_sub_le _ _ (fun _ => ε) ?_).trans_eq (p.mean_const ε)
  intro x _
  by_cases hx : Good x
  · simp only [hx, dite_true]
    have h := (uniformFinset bases hbases).norm_complexMean_sub_le
      (fun b => f x hx b.val) (fun b => g x hx b.val) (fun _ => ε)
      (fun b _ => hgood x hx b.val b.property)
    rw [uniformFinset_complexMean bases hbases (f x hx),
      uniformFinset_complexMean bases hbases (g x hx), mean_const] at h
    exact h
  · simpa only [hx, dite_false, sub_self, norm_zero] using hε

theorem complexMean_goodPart_base_transfer {X B : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (bases : Finset B) (hbases : bases.Nonempty)
    (Good : X → Prop) (source : X → B → ℂ) (reference target : ∀ x, Good x → B → ℂ)
    {A ε : ℝ} (hε : 0 ≤ ε)
    (hsource : ‖p.complexMean (fun x => 𝔼 b ∈ bases, source x b) -
      p.goodPartBaseMean bases Good reference‖ ≤ A)
    (hgood : ∀ x (hx : Good x) b, b ∈ bases → ‖reference x hx b - target x hx b‖ ≤ ε) :
    ‖p.complexMean (fun x => 𝔼 b ∈ bases, source x b) -
      p.goodPartBaseMean bases Good target‖ ≤ A + ε := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsource
    (p.goodPartBaseMean_sub_norm_le bases hbases Good reference target hε hgood))

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteGoodSupport
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

variable {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

theorem mean_congr_on_support {f g : X → ℝ}
    (h : ∀ x, p.weight x ≠ 0 → f x = g x) : p.mean f = p.mean g :=
  le_antisymm (p.mean_mono_on_support (fun x hx => (h x hx).le))
    (p.mean_mono_on_support (fun x hx => (h x hx).ge))

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

variable {X Y : Type*} (q : X → Y) (S : Set X) (hinj : Set.InjOn q S)

include hinj

theorem restrictedChartDensity_eq_of_values (g : Y → ℝ) (f : X → ℝ)
    (hvalue : ∀ x ∈ S, g (q x) = f x) (hzero : ∀ y ∉ q '' S, g y = 0) :
    g = restrictedChartDensity q S 1 f := by
  funext y
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [restrictedChartDensity_apply q S 1 f hinj hx, one_mul, hvalue x hx]
  · rw [hzero y hy, restrictedChartDensity_zero q S 1 f hy]

theorem restrictedChartDensity_pointwise_comparison (g : Y → ℝ) (f e : X → ℝ)
    (hbound : ∀ x ∈ S, |g (q x) - f x| ≤ e x)
    (hzero : ∀ y ∉ q '' S, g y = 0) (y : Y) :
    |g y - restrictedChartDensity q S 1 f y| ≤ restrictedChartDensity q S 1 e y := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    simpa only [restrictedChartDensity_apply q S 1 f hinj hx,
      restrictedChartDensity_apply q S 1 e hinj hx, one_mul] using hbound x hx
  · rw [hzero y hy, restrictedChartDensity_zero q S 1 f hy,
      restrictedChartDensity_zero q S 1 e hy, sub_self, abs_zero]

theorem restrictedChartDensity_bound (f : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x ∈ S, f x ≤ C) (y : Y) : restrictedChartDensity q S 1 f y ≤ C := by
  by_cases hy : y ∈ q '' S
  · obtain ⟨x, hx, rfl⟩ := hy
    simpa only [restrictedChartDensity_apply q S 1 f hinj hx, one_mul] using hf x hx
  · rw [restrictedChartDensity_zero q S 1 f hy]
    exact hC

theorem restrictedChartDensity_mean_comparison {A : Type*} [Fintype A]
    (weights : FiniteProbabilityWeights A) (g : A → Y → ℝ) (f e : X → ℝ)
    (hbound : ∀ x ∈ S, |weights.mean (fun a => g a (q x)) - f x| ≤ e x)
    (hzero : ∀ a y, y ∉ q '' S → g a y = 0) (y : Y) :
    |weights.mean (fun a => g a y) - restrictedChartDensity q S 1 f y| ≤
      restrictedChartDensity q S 1 e y := by
  apply restrictedChartDensity_pointwise_comparison q S hinj _ f e hbound _ y
  intro y hy
  simp only [hzero _ y hy, weights.mean_const]

end Erdos3

end

section

namespace Erdos3

variable {X Y : Type*} (q : X → Y) (S : Set X) (hinj : Set.InjOn q S)

include hinj

theorem restrictedChartDensity_sub (f g : X → ℝ) :
    (fun y => restrictedChartDensity q S 1 f y - restrictedChartDensity q S 1 g y) =
      restrictedChartDensity q S 1 (fun x => f x - g x) := by
  apply restrictedChartDensity_eq_of_values q S hinj
  · intro x hx
    simp only [restrictedChartDensity_apply q S 1 _ hinj hx, one_mul]
  · intro y hy
    rw [restrictedChartDensity_zero q S 1 f hy, restrictedChartDensity_zero q S 1 g hy, sub_self]

theorem restrictedChartDensity_abs (f : X → ℝ) :
    (fun y => |restrictedChartDensity q S 1 f y|) =
      restrictedChartDensity q S 1 (fun x => |f x|) := by
  apply restrictedChartDensity_eq_of_values q S hinj
  · intro x hx
    simp only [restrictedChartDensity_apply q S 1 _ hinj hx, one_mul]
  · intro y hy
    rw [restrictedChartDensity_zero q S 1 f hy, abs_zero]

theorem restrictedChartDensity_abs_sub (f g : X → ℝ) :
    (fun y => |restrictedChartDensity q S 1 f y - restrictedChartDensity q S 1 g y|) =
      restrictedChartDensity q S 1 (fun x => |f x - g x|) := by
  have hs := restrictedChartDensity_sub q S hinj f g
  simpa only [← hs] using restrictedChartDensity_abs q S hinj (fun x => f x - g x)

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped Classical

theorem exists_supported_good_of_bad_lt_one {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (Good : X → Prop)
    (hbad : p.eventProbability (fun x => ¬Good x) < 1) :
    ∃ x, p.weight x ≠ 0 ∧ Good x := by
  by_contra hnone
  have hn (x) (hx : p.weight x ≠ 0) : ¬Good x := fun hg => hnone ⟨x, hx, hg⟩
  have hone : p.eventProbability (fun x => ¬Good x) = 1 := by
    calc
      _ = p.mean (fun _ => 1) := p.mean_congr_on_support (fun x hx => ite_eq_left (hn x hx))
      _ = 1 := p.mean_const 1
  linarith

theorem complexMean_goodPart_exp_error {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (Good : X → Prop)
    (f : X → ℂ) (g : ∀ x, Good x → ℂ) {E : ℝ}
    (hbad : p.eventProbability (fun x => ¬Good x) ≤ Real.exp (-(E + 1)))
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (hgood : ∀ x (hx : Good x), ‖f x - g x hx‖ ≤ Real.exp (-(E + 1))) :
    ‖p.complexMean f - p.complexMean (fun x => if hx : Good x then g x hx else 0)‖ ≤
      Real.exp (-E) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp (-(E + 1)) + p.eventProbability (fun x => ¬Good x) :=
      p.complexMean_goodPart_comparison Good f g (Real.exp_pos _).le hf hgood
    _ ≤ 2 * Real.exp (-(E + 1)) := by linarith
    _ ≤ Real.exp 1 * Real.exp (-(E + 1)) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
    _ = Real.exp (-E) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DivergenceExponentialBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem translationDivergence_le_exp (m n : ℕ) {K H S a b c : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hKa : K ≤ Real.exp a) (hHb : H ≤ Real.exp b) (hSc : S ≤ Real.exp c) :
    (m : ℝ)*(K*S+n*(K^2*H)) ≤ Real.exp (m+n+3*a+b+c+1) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hm : (m : ℝ) ≤ Real.exp m := by linarith [Real.add_one_le_exp (m : ℝ)]
  have hks : K*S ≤ Real.exp (a+c) := by rw [Real.exp_add]; gcongr
  have hnk : (n : ℝ)*(K^2*H) ≤ Real.exp (n+2*a+b) := by
    calc
      _ ≤ Real.exp n*((Real.exp a)^2*Real.exp b) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hs := add_le_exp_add_one (show 0 ≤ a+c by positivity) (show 0 ≤ (n : ℝ)+2*a+b by positivity) hks hnk
  calc
    _ ≤ Real.exp m*Real.exp (a+c+(n+2*a+b)+1) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem perturbationDivergence_le_exp (n : ℕ) {K H S a b c : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hKa : K ≤ Real.exp a) (hHb : H ≤ Real.exp b) (hSc : S ≤ Real.exp c) :
    1+2*K*S+(n : ℝ)*((2*K)^2*(H+1)) ≤ Real.exp (n+3*a+b+c+6) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have h2k : 2*K ≤ Real.exp (a+1) := by
    calc
      _ ≤ Real.exp 1*Real.exp a := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hh1 : H+1 ≤ Real.exp (b+1) := by simpa only [add_comm] using one_add_le_exp_succ hb hHb
  have hks : 2*K*S ≤ Real.exp (a+c+1) := by
    calc
      _ ≤ Real.exp (a+1)*Real.exp c := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hnk : (n : ℝ)*((2*K)^2*(H+1)) ≤ Real.exp (n+2*a+b+3) := by
    calc
      _ ≤ Real.exp n*((Real.exp (a+1))^2*Real.exp (b+1)) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hs := add_le_exp_add_one (show 0 ≤ a+c+1 by positivity) (show 0 ≤ (n : ℝ)+2*a+b+3 by positivity) hks hnk
  have hsum := one_add_le_exp_succ (show 0 ≤ a+c+1+(n+2*a+b+3)+1 by positivity) hs
  calc
    _ = 1+(2*K*S+(n : ℝ)*((2*K)^2*(H+1))) := by ring
    _ ≤ Real.exp (a+c+1+(n+2*a+b+3)+1+1) := hsum
    _ = _ := by congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteFiberLawSupport
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

theorem fiberLaw_support {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (P : Y → Prop)
    (hP : ∀ x, p.weight x ≠ 0 → P (F x))
    (y : Y) (hy : (p.fiberLaw F).weight y ≠ 0) : P y := by
  classical
  by_contra hn
  apply hy
  change p.mean (fun x => if F x = y then (1 : ℝ) else 0) = 0
  calc
    _ = p.mean (fun _ => 0) := by
      apply p.mean_congr_on_support
      intro x hx
      apply ite_eq_right
      intro he
      exact hn (he ▸ hP x hx)
    _ = 0 := p.mean_const 0

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialTupleErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem twoTermErrorWidth_spec {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    0 < twoTermErrorWidth B ε ∧ twoTermErrorWidth B ε ≤ 1 ∧
      B * twoTermErrorWidth B ε ≤ ε / 2 := by
  have hden : 0 < 2 * (1 + B) := by positivity
  refine ⟨lt_min zero_lt_one (div_pos hε hden), min_le_left _ _, ?_⟩
  calc
    _ ≤ B * (ε / (2 * (1 + B))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
    _ ≤ ε / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      nlinarith

noncomputable def spatialTupleTolerance (n : ℕ) (G V ε : ℝ) : ℝ :=
  min (1 / 4) (ε / (2 * (n + 1) * (2 + G) ^ n * (1 + V)))

theorem spatialTupleTolerance_spec (n : ℕ) {G V ε : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hε : 0 < ε) :
    0 < spatialTupleTolerance n G V ε ∧ spatialTupleTolerance n G V ε ≤ 1 / 4 ∧
      spatialTupleTolerance n G V ε * (2 * (n + 1) * (2 + G) ^ n * (1 + V)) ≤ ε := by
  have hden : 0 < 2 * (n + 1 : ℝ) * (2 + G) ^ n * (1 + V) := by positivity
  refine ⟨lt_min (by norm_num) (div_pos hε hden), min_le_left _ _, ?_⟩
  exact (le_div_iff₀ hden).mp (min_le_right _ _)

theorem spatialTupleErrorChoices (n : ℕ) {G V B ε : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hB : 0 ≤ B) (hε : 0 < ε) :
    let t := spatialTupleTolerance n G V ε
    let ξ := twoTermErrorWidth B t
    0 < ξ ∧ ξ ≤ 1 ∧
    ∀ {A K T Q D : ℝ}, 0 ≤ A → 0 ≤ K → 0 ≤ T → 0 ≤ Q → 0 ≤ D →
      let δ := twoTermErrorWidth K t
      let mesh := δ / 4
      let ρ := twoTermErrorResolution T A t + Q / ε + D / δ
      0 < δ ∧ δ ≤ 1 ∧ 0 < mesh ∧ 0 < ρ ∧ T ≤ ρ ∧ D ≤ δ * ρ ∧ Q / ρ ≤ ε ∧
      ∀ {g v : ℝ}, 0 ≤ g → g ≤ G → 0 ≤ v → v ≤ V →
        let e := A / ρ + B * ξ + K * δ
        n * (e + 4 * K * mesh) * (1 + g + e) ^ n * v ≤ ε := by
  intro t ξ
  have ht := spatialTupleTolerance_spec n hG hV hε
  have ht0 : 0 < t := ht.1
  have hξ := twoTermErrorWidth_spec hB ht.1
  have hξ0 : 0 < ξ := hξ.1
  refine ⟨hξ.1, hξ.2.1, ?_⟩
  intro A K T Q D hA hK hT hQ hD δ mesh ρ
  have hδ := twoTermErrorWidth_spec hK ht.1
  have hδ0 : 0 < δ := hδ.1
  have hmesh0 : 0 < mesh := div_pos hδ0 (by norm_num)
  have hbase := twoTermErrorChoices_spec hT hA hB ht.1
  have hQε : 0 ≤ Q / ε := div_nonneg hQ hε.le
  have hDδ : 0 ≤ D / δ := div_nonneg hD hδ.1.le
  have hρbase : twoTermErrorResolution T A t ≤ ρ := by
    dsimp [ρ]
    linarith
  have hρ : 0 < ρ := hbase.1.trans_le hρbase
  have hmove : D ≤ δ * ρ := by
    have hdiv : D / δ ≤ ρ := by dsimp [ρ]; linarith [hbase.1]
    have h := (div_le_iff₀ hδ.1).mp hdiv
    nlinarith
  have hquad : Q / ρ ≤ ε := by
    have hdiv : Q / ε ≤ ρ := by dsimp [ρ]; linarith [hbase.1]
    have h := (div_le_iff₀ hε).mp hdiv
    apply (div_le_iff₀ hρ).mpr
    nlinarith
  refine ⟨hδ.1, hδ.2.1, div_pos hδ.1 (by norm_num), hρ,
    hbase.2.1.trans hρbase, hmove, hquad, ?_⟩
  intro g v hg hgG hv hvV e
  have hpair : A / ρ + B * ξ ≤ t :=
    (add_le_add (div_le_div_of_nonneg_left hA hbase.1 hρbase) le_rfl).trans hbase.2.2.2.2
  have he0 : 0 ≤ e := by dsimp [e]; positivity
  have he1 : e ≤ 1 := by dsimp [e]; linarith [hδ.2.2, ht.2.1]
  have hinner : e + 4 * K * mesh ≤ 2 * t := by
    dsimp [e, mesh]
    linarith [hδ.2.2]
  have hpower : (1 + g + e) ^ n ≤ (2 + G) ^ n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  calc
    _ ≤ n * (2 * t) * (2 + G) ^ n * V := by gcongr
    _ = 2 * t * (2 + G) ^ n * (n * V) := by ring
    _ ≤ 2 * t * (2 + G) ^ n * ((n + 1) * (1 + V)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    _ = t * (2 * (n + 1) * (2 + G) ^ n * (1 + V)) := by ring
    _ ≤ ε := ht.2.2

end Erdos3

end

section

namespace Erdos3

def spatialTupleToleranceLog {A : Type*} [Semiring A] (P : A) : A := P ^ 2 + 5 * P + 6

theorem spatialTupleToleranceLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ spatialTupleToleranceLog P := by unfold spatialTupleToleranceLog; positivity

theorem spatialTupleTolerance_inv_bound (n : ℕ) {G V ε P : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hε : 0 < ε) (hP : 0 ≤ P)
    (hn : (n : ℝ) ≤ P) (hGP : G ≤ Real.exp P) (hVP : V ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    (spatialTupleTolerance n G V ε)⁻¹ ≤ Real.exp (spatialTupleToleranceLog P) := by
  have hone : 1 ≤ Real.exp P := Real.one_le_exp hP
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hbase : 2 + G ≤ Real.exp (P + 2) := by
    calc
      _ ≤ 3 * Real.exp P := by linarith
      _ ≤ Real.exp P * Real.exp 2 := by nlinarith [Real.exp_pos P]
      _ = _ := (Real.exp_add _ _).symm
  have hpower := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 2 + G) hbase
    (by positivity : 0 ≤ P + 2) n hn
  have hn1 : (n : ℝ) + 1 ≤ Real.exp P := by linarith [Real.add_one_le_exp P]
  have hV1 : 1 + V ≤ Real.exp (P + 1) := one_add_le_exp_succ hP hVP
  have hden : 2 * (n + 1 : ℝ) * (2 + G) ^ n * (1 + V) ≤
      Real.exp (P ^ 2 + 4 * P + 3) := by
    calc
      _ ≤ Real.exp 2 * Real.exp P * Real.exp (P * (P + 2)) * Real.exp (P + 1) := by
        gcongr
        linarith
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  unfold spatialTupleTolerance
  apply inv_min_le_of_inv_le
  · norm_num only [one_div, inv_inv]
    have h := Real.add_one_le_exp (spatialTupleToleranceLog P)
    unfold spatialTupleToleranceLog at *
    nlinarith
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp (P ^ 2 + 4 * P + 3) * Real.exp P := by gcongr
      _ = Real.exp (P ^ 2 + 5 * P + 3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold spatialTupleToleranceLog; linarith)

theorem spatialTupleEarlyWidth_inv_bound (n : ℕ) {G V B ε P : ℝ}
    (hG : 0 ≤ G) (hV : 0 ≤ V) (hB : 0 ≤ B) (hε : 0 < ε) (hP : 0 ≤ P)
    (hn : (n : ℝ) ≤ P) (hGP : G ≤ Real.exp P) (hVP : V ≤ Real.exp P)
    (hBP : B ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    (twoTermErrorWidth B (spatialTupleTolerance n G V ε))⁻¹ ≤
      Real.exp (2 * (P + spatialTupleToleranceLog P) + 4) := by
  let R := P + spatialTupleToleranceLog P
  have hT := spatialTupleToleranceLog_nonneg hP
  have hR : 0 ≤ R := add_nonneg hP hT
  have hPR : P ≤ R := le_add_of_nonneg_right hT
  have hTR : spatialTupleToleranceLog P ≤ R := le_add_of_nonneg_left hP
  have ht := (spatialTupleTolerance_spec n hG hV hε).1
  have hit := (spatialTupleTolerance_inv_bound n hG hV hε hP hn hGP hVP hεP).trans
    (Real.exp_le_exp.mpr hTR)
  exact (twoTermErrorChoices_log_bounds (A := 0) (T := 0) (by norm_num) hB ht hR
    (Real.exp_nonneg R) (Real.exp_nonneg R) (hBP.trans (Real.exp_le_exp.mpr hPR)) hit).2

theorem spatialTupleLateParameters_bound {A K T Q D t ε P : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (ht : 0 < t) (hε : 0 < ε) (hP : 0 ≤ P)
    (hAP : A ≤ Real.exp P) (hKP : K ≤ Real.exp P) (hTP : T ≤ Real.exp P)
    (hQP : Q ≤ Real.exp P) (hDP : D ≤ Real.exp P)
    (htP : t⁻¹ ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    let δ := twoTermErrorWidth K t
    let mesh := δ / 4
    let ρ := twoTermErrorResolution T A t + Q / ε + D / δ
    δ⁻¹ ≤ Real.exp (3 * P + 8) ∧ mesh⁻¹ ≤ Real.exp (3 * P + 8) ∧
      ρ ≤ Real.exp (3 * P + 8) := by
  intro δ mesh ρ
  obtain ⟨hres, hδ⟩ := twoTermErrorChoices_log_bounds hA hK ht hP hTP hAP hKP htP
  have hδ0 := (twoTermErrorWidth_spec hK ht).1
  have hmesh : mesh⁻¹ ≤ Real.exp (2 * P + 8) := by
    dsimp [mesh]
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 4 * Real.exp (2 * P + 4) := by
        apply mul_le_mul
        · linarith [Real.add_one_le_exp (4 : ℝ)]
        · exact hδ
        · exact inv_nonneg.mpr hδ0.le
        · exact (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hquad : Q / ε ≤ Real.exp (2 * P) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp P * Real.exp P := mul_le_mul hQP hεP (inv_nonneg.mpr hε.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmove : D / δ ≤ Real.exp (3 * P + 4) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp P * Real.exp (2 * P + 4) :=
        mul_le_mul hDP hδ (inv_nonneg.mpr hδ0.le) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hδ.trans (Real.exp_le_exp.mpr (by linarith)),
    hmesh.trans (Real.exp_le_exp.mpr (by linarith)), ?_⟩
  have hres' := hres.trans (Real.exp_le_exp.mpr (show 2 * P + 4 ≤ 3 * P + 4 by linarith))
  have hquad' := hquad.trans (Real.exp_le_exp.mpr (show 2 * P ≤ 3 * P + 4 by linarith))
  calc
    ρ ≤ 3 * Real.exp (3 * P + 4) := by dsimp [ρ]; linarith
    _ ≤ Real.exp 4 * Real.exp (3 * P + 4) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (4 : ℝ)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SelectedSingletonSmoothIndexLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {K X : Type*} [Fintype K] [Fintype X]
variable (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
variable (r : ColumnResiduePattern K X modulus)
variable (V : K × X → ℝ) (hV : ∀ z, 0 < V z)

include hmodulus hV in
theorem selectedResidueSmooth_singleton_mass :
    (∑' z, selectedResidueSmoothWeight modulus {r} V z) =
      shiftedSmoothProductMass (residueProfileCenter (columnResidueRepresentative modulus r) modulus)
        (residueProfileWidth modulus V) := by
  rw [residueSmoothWeight_mass _ modulus hmodulus V hV]
  apply tsum_congr
  intro z
  simp only [selectedResidueSmoothWeight, Finset.mem_singleton, residueSmoothWeight_eq_pattern]

include hmodulus hV in
theorem selectedResidueSmooth_singleton_indexMass_pos
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z) :
    0 < shiftedSmoothProductMass (residueProfileCenter (columnResidueRepresentative modulus r) modulus)
      (residueProfileWidth modulus V) := by
  rwa [← selectedResidueSmooth_singleton_mass modulus hmodulus r V hV]

theorem selectedResidueSmoothPMF_singleton_eq_residueSmooth
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z) :
    selectedResidueSmoothPMF modulus {r} V hV hZ =
      residueSmoothPMF (columnResidueRepresentative modulus r) modulus hmodulus V hV
        (selectedResidueSmooth_singleton_indexMass_pos modulus hmodulus r V hV hZ) := by
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [selectedResidueSmoothPMF_toReal, residueSmoothPMF_conditional_weight]
  congr 1
  · simp only [selectedResidueSmoothWeight, Finset.mem_singleton, residueSmoothWeight_eq_pattern]
  · apply tsum_congr
    intro y
    simp only [selectedResidueSmoothWeight, Finset.mem_singleton, residueSmoothWeight_eq_pattern]

theorem selectedResidueSmoothPMF_singleton_normalized_expectation
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z)
    (φ : (K × X → ℝ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) *
      φ (fun k => (z k : ℝ) / V k)) =
      ∑' z, ((shiftedSmoothProductPMF
        (residueProfileCenter (columnResidueRepresentative modulus r) modulus)
        (residueProfileWidth modulus V) (residueProfileWidth_pos modulus V hmodulus hV)
        (selectedResidueSmooth_singleton_indexMass_pos modulus hmodulus r V hV hZ) z).toReal : ℂ) *
        φ (rectangularLatticePoint (residueProfileCenter (columnResidueRepresentative modulus r) modulus)
          (residueProfileWidth modulus V) z) := by
  rw [selectedResidueSmoothPMF_singleton_eq_residueSmooth modulus hmodulus r V hV hZ,
    residueSmoothPMF_expectation]
  simp only [residueSmoothIndexPMF, residueProfile_point _ modulus hmodulus V hV]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedSingletonSmoothTestQuadrature
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem normalizedRealQuadrature_error {A M T E F : ℝ}
    (hM : 1 / 2 ≤ M) (hA : |A - T| ≤ E) (hm : |M - 1| ≤ F)
    (hT : |T| ≤ 1) : |A / M - T| ≤ 2 * (E + F) := by
  have hMp : 0 < M := by linarith
  have hF : 0 ≤ F := (abs_nonneg _).trans hm
  have hE : 0 ≤ E := (abs_nonneg _).trans hA
  have he : A / M - T = ((A - T) + T * (1 - M)) / M := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hMp]
  apply (div_le_iff₀ hMp).mpr
  calc
    _ ≤ |A - T| + |T| * |1 - M| := by
      simpa only [abs_mul] using abs_add_le (A - T) (T * (1 - M))
    _ ≤ E + F := by
      rw [abs_sub_comm (1 : ℝ) M]
      exact add_le_add hA ((mul_le_mul hT hm (abs_nonneg _) zero_le_one).trans_eq (one_mul F))
    _ ≤ 2 * (E + F) * M := by nlinarith

theorem shiftedSmoothProductMass_pos_of_mesh {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2) :
    0 < shiftedSmoothProductMass a S :=
  (div_pos (Finset.prod_pos (fun i _ => hS i)) (by norm_num)).trans_le
    (shiftedSmoothProductMass_lower a S hS hδ hδ1 hmesh hsmall)

theorem smoothProductProfile_test_lipschitz {I : Type*} [Fintype I]
    (φ : (I → ℝ) → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L φ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    LipschitzWith (L + Fintype.card I * probabilityProfileLipschitz)
      (fun x => smoothProductProfile I x * φ x) := by
  simpa only [one_mul] using lipschitz_real_mul_of_bounds
    (smoothProductProfile I) φ (Bf := 1) (Bg := 1)
    (smoothProductProfile_lipschitz I) hLip
    (fun x => smoothProductProfile_norm_le I x) hφ

theorem smoothProductProfile_real_test_integral_norm_le {I : Type*} [Fintype I]
    (φ : (I → ℝ) → ℝ) (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x, smoothProductProfile I x * φ x‖ ≤ 1 := by
  have hi : Integrable (smoothProductProfile I) :=
    (smoothProductProfile_contDiff I).continuous.integrable_of_hasCompactSupport
      (smoothProductProfile_compact I)
  rw [← smoothProductProfile_integral I]
  apply norm_integral_le_of_norm_le hi
  filter_upwards [] with x
  rw [norm_mul, Real.norm_of_nonneg (smoothProductProfile_range I x).1]
  exact mul_le_of_le_one_right (smoothProductProfile_range I x).1 (hφ x)

theorem shiftedSmoothProductPMF_test_quadrature {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : (I → ℝ) → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L φ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    |(∑' k, (shiftedSmoothProductPMF a S hS hZ k).toReal *
        φ (rectangularLatticePoint a S k)) -
      ∫ x, smoothProductProfile I x * φ x| ≤
      2 * (4 : ℝ) ^ Fintype.card I *
        ((L : ℝ) + 2 * ((Fintype.card I : ℝ) * probabilityProfileLipschitz)) * δ := by
  let f := fun x => smoothProductProfile I x * φ x
  have hsupp (x : I → ℝ) (hx : 1 < ‖x‖) : f x = 0 := by
    simp only [f, smoothProductProfile_zero_outside I x hx, zero_mul]
  have he := rectangularLattice_quadrature f
    (smoothProductProfile_test_lipschitz φ hLip hφ) a S hS
    zero_le_one hδ hδ1 hmesh hsupp
  have hm := rectangularLattice_quadrature (smoothProductProfile I)
    (smoothProductProfile_lipschitz I) a S hS
    zero_le_one hδ hδ1 hmesh (smoothProductProfile_zero_outside I)
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast,
    show 2 * (1 : ℝ) + 2 = 4 by norm_num] at he hm
  rw [smoothProductProfile_integral I] at hm
  change |shiftedSmoothProductMass a S / (∏ i, S i) - 1| ≤ _ at hm
  have hp : 0 < ∏ i, S i := Finset.prod_pos (fun i _ => hS i)
  have hlo : 1 / 2 ≤ shiftedSmoothProductMass a S / (∏ i, S i) := by
    apply (le_div_iff₀ hp).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      shiftedSmoothProductMass_lower a S hS hδ hδ1 hmesh hsmall
  have hn := normalizedRealQuadrature_error hlo he hm
    (smoothProductProfile_real_test_integral_norm_le φ hφ)
  have heq : (∑' k, (shiftedSmoothProductPMF a S hS hZ k).toReal *
      φ (rectangularLatticePoint a S k)) =
      ((∑' k, f (rectangularLatticePoint a S k)) / (∏ i, S i)) /
        (shiftedSmoothProductMass a S / (∏ i, S i)) := by
    simp only [shiftedSmoothProductPMF_toReal, rectangularWeight, div_mul_eq_mul_div,
      ← tsum_div_const]
    dsimp only [f]
    field_simp
  rw [heq]
  exact hn.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {I : Type*} [Fintype I]

theorem smoothProductProfile_complex_test_integrable
    (φ : (I → ℝ) → ℂ) (hφ : Continuous φ) :
    Integrable (fun x => (smoothProductProfile I x : ℂ) * φ x) := by
  apply ((Complex.continuous_ofReal.comp
    (smoothProductProfile_contDiff I).continuous).mul hφ).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : I → ℝ) 1)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hn
  apply hx
  change (smoothProductProfile I x : ℂ) * φ x = 0
  simp only [smoothProductProfile_zero_outside I x hn, Complex.ofReal_zero, zero_mul]

theorem shiftedSmoothProductPMF_complex_test_quadrature
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : (I → ℝ) → ℂ) {L : ℝ≥0} (hLip : LipschitzWith L φ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖(∑' k, ((shiftedSmoothProductPMF a S hS hZ k).toReal : ℂ) *
        φ (rectangularLatticePoint a S k)) -
      ∫ x, (smoothProductProfile I x : ℂ) * φ x‖ ≤
      4 * (4 : ℝ) ^ Fintype.card I *
        ((L : ℝ) + 2 * ((Fintype.card I : ℝ) * probabilityProfileLipschitz)) * δ := by
  have hreLip : LipschitzWith L (fun x => (φ x).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have himLip : LipschitzWith L (fun x => (φ x).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have hre := shiftedSmoothProductPMF_test_quadrature a S hS hZ hδ hδ1 hmesh hsmall
    (fun x => (φ x).re) hreLip
    (fun x => by simpa only [Real.norm_eq_abs] using
      (Complex.abs_re_le_norm (φ x)).trans (hφ x))
  have him := shiftedSmoothProductPMF_test_quadrature a S hS hZ hδ hδ1 hmesh hsmall
    (fun x => (φ x).im) himLip
    (fun x => by simpa only [Real.norm_eq_abs] using
      (Complex.abs_im_le_norm (φ x)).trans (hφ x))
  have hs : Summable (fun k => ((shiftedSmoothProductPMF a S hS hZ k).toReal : ℂ) *
      φ (rectangularLatticePoint a S k)) :=
    finite_weighted_test_summable _ (rectangularWeightIndices a S 1)
      (shiftedSmoothProductPMF_toReal_zero_off a S hS hZ) _
  have hi := smoothProductProfile_complex_test_integrable φ hLip.continuous
  have hire : (∫ x, (smoothProductProfile I x : ℂ) * φ x).re =
      ∫ x, smoothProductProfile I x * (φ x).re := by
    simpa only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using (integral_re hi).symm
  have hiim : (∫ x, (smoothProductProfile I x : ℂ) * φ x).im =
      ∫ x, smoothProductProfile I x * (φ x).im := by
    simpa only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero] using (integral_im hi).symm
  let C := 2 * (4 : ℝ) ^ Fintype.card I *
    ((L : ℝ) + 2 * ((Fintype.card I : ℝ) * probabilityProfileLipschitz)) * δ
  calc
    _ ≤ |((∑' k, ((shiftedSmoothProductPMF a S hS hZ k).toReal : ℂ) *
          φ (rectangularLatticePoint a S k)) -
        ∫ x, (smoothProductProfile I x : ℂ) * φ x).re| +
        |((∑' k, ((shiftedSmoothProductPMF a S hS hZ k).toReal : ℂ) *
          φ (rectangularLatticePoint a S k)) -
        ∫ x, (smoothProductProfile I x : ℂ) * φ x).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ C + C := by
      apply add_le_add
      · simpa only [Complex.sub_re, Complex.re_tsum hs, hire, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hre
      · simpa only [Complex.sub_im, Complex.im_tsum hs, hiim, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] using him
    _ = _ := by dsimp only [C]; ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal Classical

variable {K X : Type*} [Fintype K] [Fintype X]

theorem selectedResidueSmoothPMF_singleton_complex_quadrature
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (r : ColumnResiduePattern K X modulus) (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ z, (modulus z.2 : ℝ) / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × X) *
      ((Fintype.card (K × X) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : (K × X → ℝ) → ℂ) {A : ℝ≥0} (hLip : LipschitzWith A φ)
    (hφ : ∀ x, ‖φ x‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) *
        φ (fun k => (z k : ℝ) / V k)) -
      ∫ x, (smoothProductProfile (K × X) x : ℂ) * φ x‖ ≤
      4 * (4 : ℝ) ^ Fintype.card (K × X) *
        ((A : ℝ) + 2 * ((Fintype.card (K × X) : ℝ) * probabilityProfileLipschitz)) * δ := by
  rw [selectedResidueSmoothPMF_singleton_normalized_expectation modulus hmodulus r V hV hZ]
  apply shiftedSmoothProductPMF_complex_test_quadrature _ _
    (residueProfileWidth_pos modulus V hmodulus hV)
    (selectedResidueSmooth_singleton_indexMass_pos modulus hmodulus r V hV hZ)
    hδ hδ1 _ hsmall φ hLip hφ
  intro z
  simpa only [residueProfileWidth, one_div_div] using hmesh z

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentProductMeans
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productMean_mul_disjoint (S T : Finset ι) (hST : Disjoint S T)
    (f g : (∀ i, X i) → ℝ) (hf : ProductDependsOn S f) (hg : ProductDependsOn T g) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => f x * g x) =
      (FiniteProbabilityWeights.pi μ).mean f * (FiniteProbabilityWeights.pi μ).mean g := by
  have hleft (x y : ∀ i, X i) : f (productCoordinateMix S x y) = f x := by
    apply hf
    intro i hi
    simp only [productCoordinateMix, hi, ite_true]
  have hright (x y : ∀ i, X i) : g (productCoordinateMix S x y) = g y := by
    apply hg
    intro i hi
    have hn : i ∉ S := fun hs => Finset.disjoint_left.mp hST hs hi
    simp only [productCoordinateMix, hn, ite_false]
  rw [← productMean_coordinateMix μ S (fun x => f x * g x)]
  simp only [hleft, hright, FiniteProbabilityWeights.mean_const_mul, FiniteProbabilityWeights.mean_mul_const]

theorem productConditionalMean_mul_disjoint (S T R : Finset ι) (hST : Disjoint S T)
    (f g : (∀ i, X i) → ℝ) (hf : ProductDependsOn S f) (hg : ProductDependsOn T g) (x : ∀ i, X i) :
    productConditionalMean μ R (fun y => f y * g y) x =
      productConditionalMean μ R f x * productConditionalMean μ R g x := by
  have hdep (U : Finset ι) (h : (∀ i, X i) → ℝ) (hh : ProductDependsOn U h) :
      ProductDependsOn U (fun y => h (productCoordinateMix R x y)) := by
    intro y z hyz
    apply hh
    intro i hi
    by_cases hr : i ∈ R
    · simp only [productCoordinateMix, hr, ite_true]
    · simp only [productCoordinateMix, hr, ite_false, hyz i hi]
  exact productMean_mul_disjoint μ S T hST _ _ (hdep S f hf) (hdep T g hg)

theorem productConditionalMean_union_irrelevant (S R T : Finset ι) (hST : Disjoint S T)
    (f : (∀ i, X i) → ℝ) (hf : ProductDependsOn S f) (x : ∀ i, X i) :
    productConditionalMean μ (R ∪ T) f x = productConditionalMean μ R f x := by
  unfold productConditionalMean
  congr 1
  funext y
  apply hf
  intro i hi
  have hn : i ∉ T := fun ht => Finset.disjoint_left.mp hST hi ht
  simp only [productCoordinateMix, Finset.mem_union, hn, or_false]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProjectedTranslationGroup
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationGroup

open MvPolynomial

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def baseRangeGroup (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) :
    Subgroup (PolynomialTranslationGroup σ) where
  carrier := {g | g.base ∈ A.range}
  one_mem' := A.range.zero_mem
  mul_mem' := fun ha hb => A.range.add_mem ha hb
  inv_mem' := fun ha => A.range.neg_mem ha

omit [Fintype σ] [Fintype τ] in
@[simp] theorem mem_baseRangeGroup [Fintype σ] [Fintype τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (g : PolynomialTranslationGroup σ) : g ∈ baseRangeGroup A ↔ g.base ∈ A.range := Iff.rfl

noncomputable def projectedGroupBaseCoordinates
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) : τ → ℚ :=
  (LinearEquiv.ofInjective A hA).symm ⟨g.val.base, g.property⟩

omit [Fintype σ] [Fintype τ] in
@[simp] theorem apply_projectedGroupBaseCoordinates [Fintype σ] [Fintype τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) : A (projectedGroupBaseCoordinates A hA g) = g.val.base := by
  exact congrArg Subtype.val ((LinearEquiv.ofInjective A hA).apply_symm_apply
    ⟨g.val.base, g.property⟩)

@[simp] theorem projectedGroupBaseCoordinates_one
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A) :
    projectedGroupBaseCoordinates A hA 1 = 0 := by
  apply hA
  simp

@[simp] theorem projectedGroupBaseCoordinates_mul
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g h : baseRangeGroup A) : projectedGroupBaseCoordinates A hA (g * h) =
      projectedGroupBaseCoordinates A hA g + projectedGroupBaseCoordinates A hA h := by
  apply hA
  simp

noncomputable def projectedGroupRestriction
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A) :
    baseRangeGroup A →* PolynomialTranslationGroup τ where
  toFun g := ⟨projectedGroupBaseCoordinates A hA g,
    polynomialLinearRestriction A g.val.polynomial⟩
  map_one' := by
    apply PolynomialTranslationGroup.ext
    · exact projectedGroupBaseCoordinates_one A hA
    · exact map_zero _
  map_mul' g h := by
    apply PolynomialTranslationGroup.ext
    · exact projectedGroupBaseCoordinates_mul A hA g h
    · change polynomialLinearRestriction A
          (polynomialTranslate (-h.val.base) g.val.polynomial + h.val.polynomial) =
        polynomialTranslate (-projectedGroupBaseCoordinates A hA h)
          (polynomialLinearRestriction A g.val.polynomial) +
        polynomialLinearRestriction A h.val.polynomial
      rw [map_add]
      congr 1
      have hbase : A (-projectedGroupBaseCoordinates A hA h) = -h.val.base := by simp
      rw [← hbase, polynomialLinearRestriction_translate]

@[simp] theorem projectedGroupRestriction_base
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) :
    (projectedGroupRestriction A hA g).base = projectedGroupBaseCoordinates A hA g := rfl

@[simp] theorem projectedGroupRestriction_polynomial
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) :
    (projectedGroupRestriction A hA g).polynomial =
      polynomialLinearRestriction A g.val.polynomial := rfl

@[simp] theorem projectedGroupRestriction_coeff_zero
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) :
    (projectedGroupRestriction A hA g).polynomial.coeff 0 = g.val.polynomial.coeff 0 :=
  coeff_zero_polynomialLinearRestriction A g.val.polynomial

theorem projectedGroupRestriction_eval
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (g : baseRangeGroup A) (x : τ → ℚ) :
    eval x (projectedGroupRestriction A hA g).polynomial = eval (A x) g.val.polynomial :=
  eval_polynomialLinearRestriction A x g.val.polynomial

omit [Fintype σ] [Fintype τ] in
@[simp] theorem exponentialElement_mem_baseRangeGroup [Fintype σ] [Fintype τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    exponentialElement (A z) P ∈ baseRangeGroup A := ⟨z, rfl⟩

noncomputable def baseRangeExponentialElement
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    baseRangeGroup A := ⟨exponentialElement (A z) P, exponentialElement_mem_baseRangeGroup A z P⟩

@[simp] theorem projectedGroupBaseCoordinates_exponentialElement
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    projectedGroupBaseCoordinates A hA (baseRangeExponentialElement A z P) = z := by
  apply hA
  rw [apply_projectedGroupBaseCoordinates]
  rfl

omit [Fintype σ] [Fintype τ] in
@[simp] theorem potentialElement_mem_baseRangeGroup [Fintype σ] [Fintype τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (V : MvPolynomial σ ℚ) (z : τ → ℚ) :
    potentialElement V (A z) ∈ baseRangeGroup A := ⟨z, rfl⟩

noncomputable def baseRangePotentialElement
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (V : MvPolynomial σ ℚ) (z : τ → ℚ) :
    baseRangeGroup A := ⟨potentialElement V (A z), potentialElement_mem_baseRangeGroup A V z⟩

@[simp] theorem projectedGroupRestriction_potentialElement
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (V : MvPolynomial σ ℚ) (z : τ → ℚ) :
    projectedGroupRestriction A hA (baseRangePotentialElement A V z) =
      potentialElement (polynomialLinearRestriction A V) z := by
  apply PolynomialTranslationGroup.ext
  · apply hA
    rw [projectedGroupRestriction_base, apply_projectedGroupBaseCoordinates]
    rfl
  · change polynomialLinearRestriction A (V - polynomialTranslate (-(A z)) V) = _
    rw [map_sub, ← map_neg A, polynomialLinearRestriction_translate]
    rfl

@[simp] theorem projectedGroupRestriction_exponentialElement
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (z : τ → ℚ) (P : MvPolynomial σ ℚ) :
    projectedGroupRestriction A hA (baseRangeExponentialElement A z P) =
      exponentialElement z (polynomialLinearRestriction A P) := by
  apply PolynomialTranslationGroup.ext
  · exact projectedGroupBaseCoordinates_exponentialElement A hA z P
  · exact polynomialLinearRestriction_exponentialCoordinate A z P

end Erdos3.PolynomialTranslationGroup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearRestrictionDenominatorSize
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]

theorem polynomialLinearRestriction_denominator_pos
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ) (d : ℕ) :
    0 < polynomialDenominator P *
      matrixDenominator (fun i j => A (Pi.single j 1) i) ^ d :=
  Nat.mul_pos (polynomialDenominator_pos P)
    (pow_pos (matrixDenominator_pos _) _)

theorem polynomialLinearRestriction_denominator_le
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ) {d K H : ℕ}
    (hd : P.totalDegree ≤ d) (hP : RationalPolynomialHeightLE P K)
    (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H) :
    polynomialDenominator P * matrixDenominator (fun i j => A (Pi.single j 1) i) ^ d ≤
      K ^ ((Fintype.card σ + 1) ^ d) * H ^ ((Fintype.card σ * Fintype.card τ) * d) := by
  have hcard : P.support.card ≤ (Fintype.card σ + 1) ^ d :=
    boundedExponentSet_card_le P.support d
      (fun _ hm => (MvPolynomial.le_totalDegree hm).trans hd)
  have hpoly : polynomialDenominator P ≤ K ^ ((Fintype.card σ + 1) ^ d) :=
    (polynomialDenominator_le P hP).trans (Nat.pow_le_pow_right hP.one_le hcard)
  have hmatrix := Nat.pow_le_pow_left
    (matrixDenominator_le (fun i j => A (Pi.single j 1) i) hA) d
  rw [← pow_mul] at hmatrix
  exact Nat.mul_le_mul hpoly hmatrix

theorem polynomialLinearRestriction_denominator_bounds
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ) {d K H : ℕ}
    (hd : P.totalDegree ≤ d) (hP : RationalPolynomialHeightLE P K)
    (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H) :
    0 < polynomialDenominator P * matrixDenominator (fun i j => A (Pi.single j 1) i) ^ d ∧
      polynomialDenominator P * matrixDenominator (fun i j => A (Pi.single j 1) i) ^ d ≤
        K ^ ((Fintype.card σ + 1) ^ d) * H ^ ((Fintype.card σ * Fintype.card τ) * d) :=
  ⟨polynomialLinearRestriction_denominator_pos A P d,
    polynomialLinearRestriction_denominator_le A P hd hP hA⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ControlledLinearPolynomialRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

omit [Fintype σ] in

theorem map_polynomialLinearRestriction_ratCast
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ) :
    map (algebraMap ℚ ℝ) (polynomialLinearRestriction A P) =
      eval₂Hom C (fun i => map (algebraMap ℚ ℝ) (linearCoordinatePolynomial A i))
        (map (algebraMap ℚ ℝ) P) :=
  map_eval₂ (algebraMap ℚ ℝ) (linearCoordinatePolynomial A) P

omit [Fintype σ] [Fintype τ] in

theorem polynomialDenominator_coefficientGrid (P : MvPolynomial σ ℚ) :
    (fun m => P.coeff m) ∈ denominatorGrid (polynomialDenominator P) := by
  classical
  refine ⟨fun m => if hm : m ∈ P.support then
    clearedArray (fun n : P.support => P.coeff n.val) ⟨m, hm⟩ else 0, ?_⟩
  intro m
  change (polynomialDenominator P : ℚ) * P.coeff m = _
  by_cases hm : m ∈ P.support
  · simp only [dite_eq_left hm]
    exact (clearedArray_cast (fun n : P.support => P.coeff n.val) ⟨m, hm⟩).symm
  · simp [hm, notMem_support_iff.mp hm]

theorem linearCoordinatePolynomial_realCoefficientGrid [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (i : σ) :
    realPolynomialCoefficientGrid
      (matrixDenominator (fun i j => A (Pi.single j 1) i))
      (map (algebraMap ℚ ℝ) (linearCoordinatePolynomial A i)) := by
  classical
  let M : Matrix σ τ ℚ := fun i j => A (Pi.single j 1) i
  have hc (j : τ) : ((clearedMatrix M i j : ℤ) : ℝ) =
      (matrixDenominator M : ℝ) * (M i j : ℝ) := by
    have h := congrFun (congrFun (clearedMatrix_cast M) i) j
    change ((clearedMatrix M i j : ℤ) : ℚ) = (matrixDenominator M : ℚ) * M i j at h
    exact_mod_cast h
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  refine ⟨∑ j, C (clearedMatrix M i j) * X j, ?_⟩
  simp only [linearCoordinatePolynomial, ← C_mul', map_sum, map_mul, map_C, map_X,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hcast (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := by norm_num
  simp only [hcast, Int.coe_castRingHom]
  rw [hc, map_mul, mul_assoc]
  simp only [M]
  congr 3
  apply congrArg (fun x : τ → ℚ => (A x i : ℝ))
  ext k
  simp [Pi.single_apply]

theorem polynomialLinearRestriction_denominatorGrid [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ)
    (d : ℕ) (hd : P.totalDegree ≤ d) :
    (fun m => (polynomialLinearRestriction A P).coeff m) ∈
      denominatorGrid (polynomialDenominator P *
        matrixDenominator (fun i j => A (Pi.single j 1) i) ^ d) := by
  apply (realPolynomialCoefficientGrid_ratCast_iff _ _).mp
  rw [map_polynomialLinearRestriction_ratCast]
  apply realPolynomialCoefficientGrid_substitute
  · apply le_trans (b := P.totalDegree) ?_ hd
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact le_totalDegree (support_map_subset (algebraMap ℚ ℝ) P hm)
  · exact (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr
      (polynomialDenominator_coefficientGrid P)
  · exact linearCoordinatePolynomial_realCoefficientGrid A

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem rationalPolynomial_realMass_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℚ) {K d : ℕ}
    (hP : RationalPolynomialHeightLE P K) (hd : P.totalDegree ≤ d) :
    realPolynomialMass (map (algebraMap ℚ ℝ) P) ≤
      ((Fintype.card σ + 1) ^ d * K : ℕ) := by
  classical
  rw [realPolynomialMass_eq_sum_of_support_subset _ P.support
    (support_map_subset (algebraMap ℚ ℝ) P)]
  have hc : P.support.card ≤ (Fintype.card σ + 1) ^ d :=
    boundedExponentSet_card_le P.support d (fun _ hm => (le_totalDegree hm).trans hd)
  calc
    _ ≤ ∑ _m ∈ P.support, (K : ℝ) := by
      apply Finset.sum_le_sum
      intro m _
      rw [coeff_map]
      exact (hP m).abs_real_le
    _ = (P.support.card : ℝ) * K := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right K hc

theorem linearCoordinatePolynomial_realMass_le
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) {H : ℕ}
    (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H) (i : σ) :
    realPolynomialMass (map (algebraMap ℚ ℝ) (linearCoordinatePolynomial A i)) ≤
      (Fintype.card τ * H : ℕ) := by
  classical
  have hcast (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := by norm_num
  rw [linearCoordinatePolynomial, map_sum]
  simp only [← C_mul', map_mul, map_C, map_X, hcast]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : τ, (H : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply (realPolynomialMass_C_mul_le _ _).trans
      rw [realPolynomialMass_X, mul_one]
      convert (hA i j).abs_real_le using 1
      congr 3
      apply congrArg (fun coordinates : τ → ℚ => A coordinates i)
      ext index
      simp [Pi.single_apply]
    _ = _ := by simp

theorem polynomialLinearRestriction_realMass_le
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ)
    {H K d : ℕ} (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H)
    (hP : RationalPolynomialHeightLE P K) (hd : P.totalDegree ≤ d) :
    realPolynomialMass (map (algebraMap ℚ ℝ) (polynomialLinearRestriction A P)) ≤
      (((Fintype.card σ + 1) ^ d * K) * (Fintype.card τ * H + 1) ^ d : ℕ) := by
  have he : map (algebraMap ℚ ℝ) (polynomialLinearRestriction A P) =
      eval₂Hom C (fun i => map (algebraMap ℚ ℝ) (linearCoordinatePolynomial A i))
        (map (algebraMap ℚ ℝ) P) := map_eval₂ _ _ _
  rw [he]
  have hd' : (map (algebraMap ℚ ℝ) P).totalDegree ≤ d := by
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact (le_totalDegree (support_map_subset (algebraMap ℚ ℝ) P hm)).trans hd
  have hmass := realPolynomialMass_substitution_le (map (algebraMap ℚ ℝ) P)
    (fun i => map (algebraMap ℚ ℝ) (linearCoordinatePolynomial A i))
    (M := (Fintype.card τ * H + 1 : ℕ)) (by exact_mod_cast Nat.le_add_left 1 _)
    (fun i => (linearCoordinatePolynomial_realMass_le A hA i).trans
      (by exact_mod_cast Nat.le_succ (Fintype.card τ * H))) hd'
  refine hmass.trans ?_
  simpa only [Nat.cast_mul, Nat.cast_pow] using mul_le_mul_of_nonneg_right
    (rationalPolynomial_realMass_le P hP hd)
    (pow_nonneg (Nat.cast_nonneg (Fintype.card τ * H + 1)) d)

theorem polynomialLinearRestriction_coeff_abs_le
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ)
    {H K d : ℕ} (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H)
    (hP : RationalPolynomialHeightLE P K) (hd : P.totalDegree ≤ d) (m : τ →₀ ℕ) :
    |(((polynomialLinearRestriction A P).coeff m : ℚ) : ℝ)| ≤
      (((Fintype.card σ + 1) ^ d * K) * (Fintype.card τ * H + 1) ^ d : ℕ) := by
  have h := (realPolynomialMass_coeff_le
    (map (algebraMap ℚ ℝ) (polynomialLinearRestriction A P)) m).trans
      (polynomialLinearRestriction_realMass_le A P hA hP hd)
  rw [coeff_map] at h
  exact h

theorem rationalHeightLE_of_integral_mul_of_abs_le (q : ℚ) {Q B D : ℕ}
    (hQ : 0 < Q) (hQD : Q ≤ D) (hB : 1 ≤ B)
    (hint : ∃ z : ℤ, (Q : ℚ) * q = z) (habs : |(q : ℝ)| ≤ B) :
    RationalHeightLE q (B * D) := by
  obtain ⟨z, hz⟩ := hint
  have hzR : (Q : ℝ) * (q : ℝ) = z := by exact_mod_cast hz
  have hzbound : z.natAbs ≤ B * D := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_mul]
    rw [← hzR, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
    exact (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg Q)).trans
      (by nlinarith [show (Q : ℝ) ≤ D by exact_mod_cast hQD])
  have he : q = (z : ℚ) / (Q : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hQ.ne' : ((Q : ℤ) : ℚ) ≠ 0)).mpr
    simpa only [Int.cast_natCast, mul_comm] using hz
  rw [he]
  exact rationalHeightLE_fraction z Q (by exact_mod_cast hQ.ne') hzbound
    (by simpa only [Int.natAbs_natCast] using hQD.trans (Nat.le_mul_of_pos_left D hB))

theorem polynomialLinearRestriction_height
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ)
    {H K d : ℕ} (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H)
    (hP : RationalPolynomialHeightLE P K) (hd : P.totalDegree ≤ d) :
    RationalPolynomialHeightLE (polynomialLinearRestriction A P)
      (linearRestrictionHeight (Fintype.card σ) (Fintype.card τ) d H K) := by
  have hK : 0 < K := hP.one_le
  have hmasspos : 1 ≤ ((Fintype.card σ + 1) ^ d * K) *
      (Fintype.card τ * H + 1) ^ d := by
    change 0 < ((Fintype.card σ + 1) ^ d * K) * (Fintype.card τ * H + 1) ^ d
    positivity
  obtain ⟨z, hz⟩ := polynomialLinearRestriction_denominatorGrid A P d hd
  intro m
  exact rationalHeightLE_of_integral_mul_of_abs_le _
    (polynomialLinearRestriction_denominator_pos A P d)
    (polynomialLinearRestriction_denominator_le A P hd hP hA)
    hmasspos ⟨z m, hz m⟩ (polynomialLinearRestriction_coeff_abs_le A P hA hP hd m)

theorem polynomialLinearRestriction_height_le
    {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (P : MvPolynomial σ ℚ)
    {H K d n m : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A (Pi.single j 1) i) H)
    (hP : RationalPolynomialHeightLE P K) (hd : P.totalDegree ≤ d)
    (hn : Fintype.card σ ≤ n) (hm : Fintype.card τ ≤ m) :
    RationalPolynomialHeightLE (polynomialLinearRestriction A P)
      (linearRestrictionHeight n m d H K) :=
  (polynomialLinearRestriction_height A P hA hP hd).mono
    (linearRestrictionHeight_mono hH hP.one_le hn hm le_rfl le_rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TranslationShearCoordinateSeries
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]
  [Algebra ℚ R] [Algebra ℚ S] {w : σ ⊕ Unit → ℕ}

noncomputable def translationShearCoordinates
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    PolynomialTranslationGroupOver R σ :=
  (existsUnique_translation_of_shear_exp D b P hb hP).exists.choose

theorem translationShearCoordinates_action
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    PolynomialTranslationGroupOver.actionMonoidHom (translationShearCoordinates D b P hb hP) =
      (polynomialShearExpAut D).val :=
  (existsUnique_translation_of_shear_exp D b P hb hP).exists.choose_spec

theorem translationShearCoordinates_base
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    (translationShearCoordinates D b P hb hP).base = b := by
  funext i
  have he := congrArg
    (fun f : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R =>
      f (X (Sum.inl i))) (translationShearCoordinates_action D b P hb hP)
  change PolynomialTranslationGroupOver.actionHom _ (X (Sum.inl i)) =
    polynomialShearExp D (X (Sum.inl i)) at he
  rw [PolynomialTranslationGroupOver.actionHom_X_inl,
    polynomialShearExp_X_of_derivation_eq_C D (Sum.inl i) (b i) (hb i)] at he
  exact MvPolynomial.C_injective (σ ⊕ Unit) R (add_left_cancel he)

theorem translationShearCoordinates_map_action
    (f : R →+* S) (D : PolynomialShearLieAlgebra w R)
    (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    PolynomialTranslationGroupOver.actionMonoidHom
        (PolynomialTranslationGroupOver.map f (translationShearCoordinates D b P hb hP)) =
      (polynomialShearExpAut (polynomialShearMap f D)).val := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply MvPolynomial.algHom_ext
  intro i
  have he := congrArg
    (fun a : MvPolynomial (σ ⊕ Unit) R ≃ₐ[R] MvPolynomial (σ ⊕ Unit) R => a (X i))
    (translationShearCoordinates_action D b P hb hP)
  change PolynomialTranslationGroupOver.actionHom _ (X i) = polynomialShearExp D (X i) at he
  have hm := PolynomialTranslationGroupOver.map_actionHom f
    (translationShearCoordinates D b P hb hP) (X i)
  rw [he, polynomialShearExp_map, map_X] at hm
  exact hm.symm

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem polynomialShearMap_translation_base
    (f : R →+* S) (D : PolynomialShearLieAlgebra w R) (b : σ → R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i)) (i : σ) :
    (polynomialShearMap f D).val (X (Sum.inl i)) = C (f (b i)) := by
  rw [polynomialShearMap_X, hb, map_C]

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem polynomialShearMap_translation_polynomial
    (f : R →+* S) (D : PolynomialShearLieAlgebra w R) (P : MvPolynomial σ R)
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    (polynomialShearMap f D).val (X (Sum.inr ())) = rename Sum.inl (MvPolynomial.map f P) := by
  rw [polynomialShearMap_X, hP, MvPolynomial.map_rename]

theorem translationShearCoordinates_map
    (f : R →+* S) (D : PolynomialShearLieAlgebra w R)
    (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    PolynomialTranslationGroupOver.map f (translationShearCoordinates D b P hb hP) =
      translationShearCoordinates (polynomialShearMap f D) (fun i => f (b i))
        (MvPolynomial.map f P) (polynomialShearMap_translation_base f D b hb)
        (polynomialShearMap_translation_polynomial f D P hP) := by
  apply PolynomialTranslationGroupOver.actionMonoidHom_injective
  rw [translationShearCoordinates_map_action, translationShearCoordinates_action]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
theorem PolynomialTranslationGroupOver.action_inverse_X_inr
    (g : PolynomialTranslationGroupOver R σ) :
    (actionMonoidHom g).symm (X (Sum.inr ())) =
      X (Sum.inr ()) - rename Sum.inl g.polynomial := by
  have he : (actionMonoidHom g).symm = actionMonoidHom g⁻¹ :=
    (map_inv actionMonoidHom g).symm
  rw [he]
  change actionHom g⁻¹ (X (Sum.inr ())) = _
  rw [actionHom_X_inr]
  simp only [base_inv, polynomial_inv, map_neg, polynomialTranslate_comp_ring,
    neg_add_cancel, polynomialTranslate_zero_ring, sub_eq_add_neg]

theorem polynomialShearExpAut_neg_over {ι : Type*}
    (w : ι → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d)
    (D : PolynomialShearLieAlgebra w R) :
    polynomialShearExpAut (-D) = (polynomialShearExpAut D)⁻¹ := by
  exact (polynomialShearBCHEquivOver w d hw).map_inv
    (⟨D⟩ : (polynomialShearRatFiltration (R := R) w d hw).Group)

theorem translationShearCoordinates_inverse_exp
    (w : σ ⊕ Unit → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d)
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    polynomialShearExp (-D) (X (Sum.inr ())) =
      X (Sum.inr ()) - rename Sum.inl (translationShearCoordinates D b P hb hP).polynomial := by
  rw [← polynomialShearExpAut_apply, polynomialShearExpAut_neg_over w d hw]
  have he := translationShearCoordinates_action D b P hb hP
  change ((polynomialShearExpAut D).val).symm (X (Sum.inr ())) = _
  rw [← he]
  exact PolynomialTranslationGroupOver.action_inverse_X_inr _

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R : Type*} [CommRing R]

noncomputable def translationBaseDerivative (b : σ → R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R (fun i => C (b i))

@[simp] theorem translationBaseDerivative_C (b : σ → R) (r : R) :
    translationBaseDerivative b (C r) = 0 := MvPolynomial.derivation_C _ _

@[simp] theorem translationBaseDerivative_X (b : σ → R) (i : σ) :
    translationBaseDerivative b (X i) = C (b i) := mkDerivation_X _ _ _

theorem translationBaseDerivative_apply [Fintype σ] (b : σ → R)
    (P : MvPolynomial σ R) :
    translationBaseDerivative b P = ∑ i, b i • pderiv i P := by
  classical
  have h : translationBaseDerivative b = ∑ i, b i • pderiv i := by
    apply MvPolynomial.derivation_ext
    intro j
    rw [translationBaseDerivative_X]
    change _ = (Derivation.coeFnAddMonoidHom (∑ i, b i • pderiv i)) (X j)
    rw [map_sum]
    simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
      MvPolynomial.pderiv_X, Pi.single_apply,
      MvPolynomial.C_eq_smul_one]
  rw [h]
  change (Derivation.coeFnAddMonoidHom (∑ i, b i • pderiv i)) P = _
  rw [map_sum]
  simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

theorem translationShear_derivation_rename_eq {w : σ ⊕ Unit → ℕ}
    (D : PolynomialShearLieAlgebra w R) (b : σ → R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i)) (P : MvPolynomial σ R) :
    D.val (rename Sum.inl P) = rename Sum.inl (translationBaseDerivative b P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul,
      hb, translationBaseDerivative_X, map_add, rename_C, hP]

theorem translationShear_derivation_pow_extra {w : σ ⊕ Unit → ℕ}
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) (k : ℕ) :
    (D.val.toLinearMap ^ (k + 1)) (X (Sum.inr ())) =
      rename Sum.inl (((translationBaseDerivative b).toLinearMap ^ k) P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact translationShear_derivation_rename_eq D b hb _

variable [Algebra ℚ R]

theorem polynomialShear_neg_pow_apply {ι : Type*} {w : ι → ℕ}
    (D : PolynomialShearLieAlgebra w R) (k : ℕ) (Q : MvPolynomial ι R) :
    ((-D).val.toLinearMap ^ k) Q =
      (-1 : ℚ) ^ k • (D.val.toLinearMap ^ k) Q := by
  have h : (-D).val.toLinearMap = (-1 : ℚ) • D.val.toLinearMap := by
    change -D.val.toLinearMap = (-1 : ℚ) • D.val.toLinearMap
    exact (neg_one_smul ℚ D.val.toLinearMap).symm
  rw [h, smul_pow, LinearMap.smul_apply]

theorem translationShearCoordinates_polynomial_series
    (w : σ ⊕ Unit → ℕ) (d : ℕ) (hw : ∀ i, w i ≤ d)
    (D : PolynomialShearLieAlgebra w R) (b : σ → R) (P : MvPolynomial σ R)
    (hb : ∀ i, D.val (X (Sum.inl i)) = C (b i))
    (hP : D.val (X (Sum.inr ())) = rename Sum.inl P) :
    (translationShearCoordinates D b P hb hP).polynomial =
      ∑ k ∈ Finset.range (w (Sum.inr ())),
        ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ)) •
          ((translationBaseDerivative b).toLinearMap ^ k) P := by
  have he := translationShearCoordinates_inverse_exp w d hw D b P hb hP
  rw [polynomialShearExp_eq_sum (-D) (weightedSupportLE_X w (Sum.inr ())),
    Finset.sum_range_succ'] at he
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    Module.End.one_apply, one_smul] at he
  have hs : (∑ k ∈ Finset.range (w (Sum.inr ())),
      (((k + 1).factorial : ℚ)⁻¹) •
        ((-D).val.toLinearMap ^ (k + 1)) (X (Sum.inr ()))) =
      -rename Sum.inl (∑ k ∈ Finset.range (w (Sum.inr ())),
        ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ)) •
          ((translationBaseDerivative b).toLinearMap ^ k) P) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rw [polynomialShear_neg_pow_apply, translationShear_derivation_pow_extra D b P hb hP]
    rw [AlgHom.map_smul_of_tower, smul_smul, ← neg_smul]
    congr 1
    rw [pow_succ]
    ring
  rw [hs] at he
  apply MvPolynomial.rename_injective Sum.inl Sum.inl_injective
  apply neg_injective
  apply add_left_cancel (a := X (Sum.inr ()))
  simpa only [sub_eq_add_neg] using he.symm.trans (add_comm _ _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationPolynomialPackingDerivative
noncomputable section
namespace OAI

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators

variable {U B : Type*}

private theorem pderiv_inr_rename_inl (i : B) (P : MvPolynomial U ℝ) :
    pderiv (Sum.inr i) (rename Sum.inl P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem packTranslationPolynomial_pderiv (Q : MvPolynomial B (MvPolynomial U ℝ)) (i : B) :
    packTranslationPolynomial (pderiv i Q) =
      pderiv (Sum.inr i) (packTranslationPolynomial Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C P => simp [pderiv_inr_rename_inl]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul,
      packTranslationPolynomial_X, hP, pderiv_X, Pi.single_apply]
    by_cases h : j = i <;> simp [h]

theorem packTranslationPolynomial_directional_sum [Fintype B]
    (b : B → MvPolynomial U ℝ) (Q : MvPolynomial B (MvPolynomial U ℝ)) :
    packTranslationPolynomial (∑ i, b i • pderiv i Q) =
      translationDirectionalDerivative b (packTranslationPolynomial Q) := by
  classical
  rw [translationDirectionalDerivative_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← MvPolynomial.C_mul', map_mul, packTranslationPolynomial_C,
    packTranslationPolynomial_pderiv]

theorem packTranslationPolynomial_baseDerivative [Fintype B]
    (b : B → MvPolynomial U ℝ) (Q : MvPolynomial B (MvPolynomial U ℝ)) :
    packTranslationPolynomial (translationBaseDerivative b Q) =
      translationDirectionalDerivative b (packTranslationPolynomial Q) := by
  rw [translationBaseDerivative_apply, packTranslationPolynomial_directional_sum]

theorem packTranslationPolynomial_baseDerivative_pow [Fintype B]
    (b : B → MvPolynomial U ℝ) (Q : MvPolynomial B (MvPolynomial U ℝ)) (k : ℕ) :
    packTranslationPolynomial (((translationBaseDerivative b).toLinearMap ^ k) Q) =
      ((translationDirectionalDerivative b) ^ k) (packTranslationPolynomial Q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
    change packTranslationPolynomial (translationBaseDerivative b
      (((translationBaseDerivative b).toLinearMap ^ k) Q)) = _
    rw [packTranslationPolynomial_baseDerivative, ih]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductMarginalAtomError
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productMarginal_test_error (r g : (∀ i, X i) → ℝ) (S : Finset I)
    {η C : ℝ} (hη : 0 ≤ η) (hg : ProductDependsOn S g)
    (hr : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productConditionalMean μ S r x - 1| ≤ η)
    (hcap : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 → |g x| ≤ C) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => r x * g x) -
      (FiniteProbabilityWeights.pi μ).mean g| ≤ η * C := by
  let p := FiniteProbabilityWeights.pi μ
  have he := productConditionalMean_selfadjoint μ S r g
  simp_rw [productConditionalMean_of_depends μ S hg] at he
  have hid : p.mean (fun x => r x * g x) - p.mean g =
      p.mean (fun x => (productConditionalMean μ S r x - 1) * g x) := by
    rw [he, ← p.mean_sub]
    congr 1
    funext x
    ring
  rw [hid]
  apply p.abs_mean_le_on_support
  intro x hx
  rw [abs_mul]
  exact mul_le_mul (hr x hx) (hcap x hx) (abs_nonneg _) hη

theorem productConditionalMean_weighted_cap (r f : (∀ i, X i) → ℝ)
    (hr : ∀ x, 0 ≤ r x) {M : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M)
    (S : Finset I) (x : ∀ i, X i) :
    0 ≤ productConditionalMean μ S (fun y => r y * f y) x ∧
      productConditionalMean μ S (fun y => r y * f y) x ≤ M * productConditionalMean μ S r x := by
  constructor
  · exact (FiniteProbabilityWeights.pi μ).mean_nonneg (fun y =>
      mul_nonneg (hr _) (hf _).1)
  · unfold productConditionalMean
    rw [← FiniteProbabilityWeights.mean_const_mul]
    apply FiniteProbabilityWeights.mean_mono
    intro y
    simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (hf _).2 (hr _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productFamily_square_comparison (r : (∀ i, X i) → ℝ)
    (D : Finset (Finset I)) (u : Finset I → (∀ i, X i) → ℝ) {b : ℕ} {η C : ℝ}
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hcard : ∀ S ∈ D, S.card ≤ b)
    (hdep : ∀ S ∈ D, ProductDependsOn S (u S))
    (hcap : ∀ S ∈ D, ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 → |u S x| ≤ C)
    (hclose : ∀ S : Finset I, S.card ≤ 2 * b → ∀ x,
      (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
        |productConditionalMean μ S r x - 1| ≤ η) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => r x * (∑ S ∈ D, u S x) ^ 2) -
      (FiniteProbabilityWeights.pi μ).mean (fun x => (∑ S ∈ D, u S x) ^ 2)| ≤
        η * (D.card : ℝ) ^ 2 * C ^ 2 := by
  let p := FiniteProbabilityWeights.pi μ
  have hid : p.mean (fun x => r x * (∑ S ∈ D, u S x) ^ 2) -
      p.mean (fun x => (∑ S ∈ D, u S x) ^ 2) =
      ∑ S ∈ D, ∑ T ∈ D,
        (p.mean (fun x => r x * (u S x * u T x)) - p.mean (fun x => u S x * u T x)) := by
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum,
      FiniteProbabilityWeights.mean_sum, Finset.sum_sub_distrib]
    simp only [mul_comm]
  rw [hid]
  calc
    _ ≤ ∑ S ∈ D, ∑ T ∈ D,
        |p.mean (fun x => r x * (u S x * u T x)) - p.mean (fun x => u S x * u T x)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum (fun S _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _S ∈ D, ∑ _T ∈ D, η * C ^ 2 := by
      apply Finset.sum_le_sum
      intro S hS
      apply Finset.sum_le_sum
      intro T hT
      apply productMarginal_test_error μ r (fun x => u S x * u T x) (S ∪ T) hη
        ((hdep S hS).mul (hdep T hT))
      · apply hclose
        exact (Finset.card_union_le S T).trans (by have := hcard S hS; have := hcard T hT; omega)
      · intro x hx
        rw [abs_mul, pow_two]
        exact mul_le_mul (hcap S hS x hx) (hcap T hT x hx) (abs_nonneg _) hC
    _ = _ := by simp; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productMarginal_l1_test_error (r g : (∀ i, X i) → ℝ) (S : Finset ι)
    {eta : ℝ} (hg : ProductDependsOn S g)
    (hr : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productConditionalMean μ S r x - 1| ≤ eta) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => r x * g x) -
      (FiniteProbabilityWeights.pi μ).mean g| ≤
      eta * (FiniteProbabilityWeights.pi μ).mean (fun x => |g x|) := by
  let p := FiniteProbabilityWeights.pi μ
  have he := productConditionalMean_selfadjoint μ S r g
  simp_rw [productConditionalMean_of_depends μ S hg] at he
  have hid : p.mean (fun x => r x * g x) - p.mean g =
      p.mean (fun x => (productConditionalMean μ S r x - 1) * g x) := by
    rw [he, ← p.mean_sub]
    congr 1
    funext x
    ring
  rw [hid]
  apply (p.abs_mean_le_mean_abs _).trans
  rw [← p.mean_const_mul]
  apply p.mean_mono_on_support
  intro x hx
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hr x hx) (abs_nonneg _)

theorem productMarginal_atom_test_error (r u : (∀ i, X i) → ℝ)
    (S I : Finset ι) (base : ∀ i, X i) {eta C : ℝ} (heta : 0 ≤ eta)
    (hu : ProductDependsOn S u)
    (hcap : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 → |u x| ≤ C)
    (hr : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productConditionalMean μ (S ∪ I) r x - 1| ≤ eta) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => r x * (u x * productFiberIndicator I base x)) -
      (FiniteProbabilityWeights.pi μ).mean (fun x => u x * productFiberIndicator I base x)| ≤
      eta * C * productFiberMass (FiniteProbabilityWeights.pi μ).weight I base := by
  let p := FiniteProbabilityWeights.pi μ
  have h := productMarginal_l1_test_error μ r (fun x => u x * productFiberIndicator I base x)
    (S ∪ I) (hu.mul (productFiberIndicator_depends I base)) hr
  have hmean : p.mean (fun x => |u x * productFiberIndicator I base x|) ≤
      C * productFiberMass p.weight I base := by
    change p.mean (fun x => |u x * productFiberIndicator I base x|) ≤
      C * p.mean (productFiberIndicator I base)
    rw [← p.mean_const_mul]
    apply p.mean_mono_on_support
    intro x hx
    by_cases hi : ∀ i ∈ I, x i = base i
    · simpa only [productFiberIndicator, ite_eq_left hi, mul_one] using hcap x hx
    · simp only [productFiberIndicator, ite_eq_right hi, mul_zero, abs_zero, le_refl]
  exact h.trans ((mul_le_mul_of_nonneg_left hmean heta).trans_eq (by ring))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.MixedSelectedCoefficientProbability
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

theorem pmf_bind_toReal_point_cap {X Y : Type*} (p : PMF X) (q : X → PMF Y)
    (y : Y) {δ : ℝ} (hδ : 0 ≤ δ) (hq : ∀ x, (q x y).toReal ≤ δ) :
    (p.bind q y).toReal ≤ δ := by
  have hpoint (x : X) : q x y ≤ ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal ((q x).apply_ne_top y)]
    exact ENNReal.ofReal_le_ofReal (hq x)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (pmf_bind_point_cap p q y hpoint)).trans_eq (ENNReal.toReal_ofReal hδ)

theorem shiftedSmoothProductPMF_selected_event_probability_le
    {A J : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S)
    (bad : (J → ℤ) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ tail : SelectedCoefficientComplement e → ℤ,
      ((shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).map
        (fun c => decide (bad (selectedCoefficientJoin e (0 : ℤ) tail c))) true).toReal ≤ δ) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun f => decide (bad f)) true).toReal ≤ δ := by
  rw [shiftedSmoothProductPMF_selected_factorization e a S hS hZ, PMF.map_bind]
  simp_rw [PMF.map_comp]
  exact pmf_bind_toReal_point_cap _ _ true hδ hbad

theorem shiftedSmoothProductPMF_refresh_event_probability_le
    {A J : Type*} [Fintype A] [Fintype J]
    (e : A ↪ J) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S)
    (bad : (J → ℤ) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ fixed : J → ℤ,
      ((shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).map
        (fun c => decide (bad (Function.extend e c fixed))) true).toReal ≤ δ) :
    ((shiftedSmoothProductPMF a S hS hZ).map (fun f => decide (bad f)) true).toReal ≤ δ := by
  apply shiftedSmoothProductPMF_selected_event_probability_le e a S hS hZ bad hδ
  intro tail
  exact hbad (selectedCoefficientComplementFill e (0 : ℤ) tail)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open FiniteProbabilityWeights

theorem pmf_pair_selected_event_cap
    {X Y TX TY SX SY : Type*} (p : PMF X) (q : PMF Y)
    (pt : PMF TX) (qt : PMF TY) (ps : PMF SX) (qs : PMF SY)
    (joinX : TX → SX → X) (joinY : TY → SY → Y)
    (hp : p = pt.bind (fun t => ps.map (joinX t)))
    (hq : q = qt.bind (fun t => qs.map (joinY t)))
    (bad : X → Y → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ tx ty,
      ((ps.bind (fun x => qs.map (fun y => decide (bad (joinX tx x) (joinY ty y))))) true).toReal ≤ δ) :
    ((p.bind (fun x => q.map (fun y => decide (bad x y)))) true).toReal ≤ δ := by
  rw [hp, PMF.bind_bind]
  apply pmf_bind_toReal_point_cap _ _ true hδ
  intro tx
  rw [PMF.bind_map]
  change ((ps.bind (fun x => q.map (fun y => decide (bad (joinX tx x) y)))) true).toReal ≤ δ
  have he : ps.bind (fun x => q.map (fun y => decide (bad (joinX tx x) y))) =
      qt.bind (fun ty => ps.bind (fun x => qs.map
        (fun y => decide (bad (joinX tx x) (joinY ty y))))) := by
    simp_rw [hq, PMF.map_bind, PMF.map_comp]
    exact PMF.bind_comm ps qt _
  rw [he]
  exact pmf_bind_toReal_point_cap _ _ true hδ (hbad tx)

theorem supportedPMF_event_eq_map_true {X : Type*} (p : PMF X) (T : Finset X)
    (hT : ∀ x ∉ T, (p x).toReal = 0) (bad : X → Prop) :
    (ofSupportedPMF p T hT).eventProbability (fun x => bad x.val) =
      ((p.map (fun x => decide (bad x))) true).toReal := by
  have h := ofSupportedPMF_map_event p T hT (fun x => decide (bad x)) (fun b : Bool => b = true)
  simpa [eventProbability, mean] using h

theorem uniform_weights_toPMF {Y : Type*} [Fintype Y] [Nonempty Y] :
    (uniform Y).toPMF = PMF.uniformOnFinite Y := by
  ext y
  simp only [toPMF_apply, uniform, PMF.uniformOnFinite_apply]
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]

theorem supportedPMF_prod_uniform_event_eq_bind
    {X Y : Type*} [Fintype Y] [Nonempty Y]
    (p : PMF X) (T : Finset X) (hT : ∀ x ∉ T, (p x).toReal = 0)
    (bad : X → Y → Prop) :
    ((ofSupportedPMF p T hT).prod (uniform Y)).eventProbability
      (fun z => bad z.1.val z.2) =
      ((p.bind (fun x => (PMF.uniformOnFinite Y).map (fun y => decide (bad x y)))) true).toReal := by
  have he : p.bind (fun x => (PMF.uniformOnFinite Y).map (fun y => decide (bad x y))) =
      (PMF.uniformOnFinite Y).bind (fun y => p.map (fun x => decide (bad x y))) :=
    PMF.bind_comm p (PMF.uniformOnFinite Y) (fun x y => PMF.pure (decide (bad x y)))
  rw [he, ← uniform_weights_toPMF, toPMF_bind_toReal]
  change ((ofSupportedPMF p T hT).prod (uniform Y)).mean
    (fun z => if bad z.1.val z.2 then 1 else 0) = _
  rw [mean_prod, mean_comm]
  apply congrArg (uniform Y).mean
  funext y
  exact supportedPMF_event_eq_map_true p T hT (fun x => bad x y)

theorem mixedSmoothUniformPMF_refresh_event_probability_le
    {A J B K : Type*} [Fintype A] [Fintype J] [Fintype B] [Fintype K]
    (e : A ↪ J) (d : B ↪ K) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (N : ℕ) [NeZero N]
    (bad : (J → ℤ) → (K → ZMod N) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ (fixed : J → ℤ) (fixedDeck : K → ZMod N),
      (((shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).bind
        (fun c => (PMF.uniformOnFinite (B → ZMod N)).map
          (fun z => decide (bad (Function.extend e c fixed)
            (Function.extend d z fixedDeck))))) true).toReal ≤ δ) :
    (((shiftedSmoothProductPMF a S hS hZ).bind
      (fun x => (PMF.uniformOnFinite (K → ZMod N)).map
        (fun y => decide (bad x y)))) true).toReal ≤ δ := by
  let : Fintype (SelectedCoefficientComplement d) :=
    Subtype.fintype (fun column => column ∉ Set.range d)
  apply pmf_pair_selected_event_cap
    (shiftedSmoothProductPMF a S hS hZ) (PMF.uniformOnFinite (K → ZMod N))
    (shiftedSmoothProductPMF
      (fun k : SelectedCoefficientComplement e => a k.val)
      (fun k : SelectedCoefficientComplement e => S k.val)
      (fun k => hS k.val) (shiftedSmoothProductMass_restrict_pos Subtype.val a S hS hZ))
    (PMF.uniformOnFinite (SelectedCoefficientComplement d → ZMod N))
    (shiftedSmoothProductPMF (fun i => a (e i)) (fun i => S (e i))
      (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ))
    (PMF.uniformOnFinite (B → ZMod N))
    (selectedCoefficientJoin e (0 : ℤ)) (selectedCoefficientJoin d (0 : ZMod N))
    (shiftedSmoothProductPMF_selected_factorization e a S hS hZ)
    (uniformZMod_selected_split N d) bad hδ
  intro tx ty
  exact hbad (selectedCoefficientComplementFill e (0 : ℤ) tx)
    (selectedCoefficientComplementFill d (0 : ZMod N) ty)

theorem shiftedSmoothProductFiniteWeights_prod_uniform_event_eq_bind
    {J Y : Type*} [Fintype J] [Fintype Y] [Nonempty Y]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    (bad : (J → ℤ) → Y → Prop) :
    ((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform Y)).eventProbability
      (fun z => bad z.1.val z.2) =
      (((shiftedSmoothProductPMF a S hS hZ).bind
        (fun x => (PMF.uniformOnFinite Y).map (fun y => decide (bad x y)))) true).toReal :=
  supportedPMF_prod_uniform_event_eq_bind _ _ _ bad

theorem mixedSmoothUniform_refresh_event_probability_le
    {A J B K : Type*} [Fintype A] [Fintype J] [Fintype B] [Fintype K]
    (e : A ↪ J) (d : B ↪ K) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (N : ℕ) [NeZero N]
    (bad : (J → ℤ) → (K → ZMod N) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ (fixed : J → ℤ) (fixedDeck : K → ZMod N),
      ((shiftedSmoothProductFiniteWeights (fun i => a (e i)) (fun i => S (e i))
        (fun i => hS (e i)) (shiftedSmoothProductMass_restrict_pos e a S hS hZ)).prod
        (uniform (B → ZMod N))).eventProbability
        (fun z => bad (Function.extend e z.1.val fixed) (Function.extend d z.2 fixedDeck)) ≤ δ) :
    ((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (K → ZMod N))).eventProbability
      (fun z => bad z.1.val z.2) ≤ δ := by
  rw [shiftedSmoothProductFiniteWeights_prod_uniform_event_eq_bind]
  apply mixedSmoothUniformPMF_refresh_event_probability_le e d a S hS hZ N bad hδ
  intro fixed fixedDeck
  have he := shiftedSmoothProductFiniteWeights_prod_uniform_event_eq_bind
    (fun i => a (e i)) (fun i => S (e i)) (fun i => hS (e i))
    (shiftedSmoothProductMass_restrict_pos e a S hS hZ)
    (fun x y => bad (Function.extend e x fixed) (Function.extend d y fixedDeck))
  exact he.symm.trans_le (hbad fixed fixedDeck)

theorem independentProduct_uniform_refresh_event_probability_le
    {A J B K : Type*} [Fintype A] [Fintype J] [Fintype B] [Fintype K]
    (e : A ↪ J) (d : B ↪ K) (p : J → PMF ℤ)
    (a S : A → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hselected : independentProductPMF (fun i => p (e i)) = shiftedSmoothProductPMF a S hS hZ)
    (N : ℕ) [NeZero N] (bad : (J → ℤ) → (K → ZMod N) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ (fixed : J → ℤ) (fixedDeck : K → ZMod N),
      (((shiftedSmoothProductPMF a S hS hZ).bind
        (fun c => (PMF.uniformOnFinite (B → ZMod N)).map
          (fun z => decide (bad (Function.extend e c fixed)
            (Function.extend d z fixedDeck))))) true).toReal ≤ δ) :
    (((independentProductPMF p).bind
      (fun x => (PMF.uniformOnFinite (K → ZMod N)).map
        (fun y => decide (bad x y)))) true).toReal ≤ δ := by
  let : Fintype (SelectedCoefficientComplement e) :=
    Subtype.fintype (fun column => column ∉ Set.range e)
  let : Fintype (SelectedCoefficientComplement d) :=
    Subtype.fintype (fun column => column ∉ Set.range d)
  have hp : independentProductPMF p =
      (independentProductPMF (fun t : SelectedCoefficientComplement e => p t.val)).bind
        (fun tail => (shiftedSmoothProductPMF a S hS hZ).map
          (selectedCoefficientJoin e (0 : ℤ) tail)) := by
    rw [independentProductPMF_selected_split e (0 : ℤ) p, hselected]
  apply pmf_pair_selected_event_cap (independentProductPMF p)
    (PMF.uniformOnFinite (K → ZMod N))
    (independentProductPMF (fun t : SelectedCoefficientComplement e => p t.val))
    (PMF.uniformOnFinite (SelectedCoefficientComplement d → ZMod N))
    (shiftedSmoothProductPMF a S hS hZ) (PMF.uniformOnFinite (B → ZMod N))
    (selectedCoefficientJoin e (0 : ℤ)) (selectedCoefficientJoin d (0 : ZMod N))
    hp (uniformZMod_selected_split N d) bad hδ
  intro tx ty
  exact hbad (selectedCoefficientComplementFill e (0 : ℤ) tx)
    (selectedCoefficientComplementFill d (0 : ZMod N) ty)

theorem independentProductPMF_selected_smooth {A J : Type*} [Fintype A]
    (e : A → J) (p : J → PMF ℤ)
    (a S : A → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hcoordinate : ∀ i, p (e i) = shiftedSmoothCoefficientPMF (a i) (S i) (hS i)
      (shiftedSmoothProductMass_coordinate_pos a S hS hZ i)) :
    independentProductPMF (fun i => p (e i)) = shiftedSmoothProductPMF a S hS hZ := by
  rw [shiftedSmoothProductPMF_eq_independent]
  exact congrArg independentProductPMF (funext hcoordinate)

theorem independentProduct_uniform_smooth_selected_event_probability_le
    {A J B K : Type*} [Fintype A] [Fintype J] [Fintype B] [Fintype K]
    (e : A ↪ J) (d : B ↪ K) (p : J → PMF ℤ)
    (a S : A → ℝ) (hS : ∀ i, 0 < S i) (hZ : 0 < shiftedSmoothProductMass a S)
    (hcoordinate : ∀ i, p (e i) = shiftedSmoothCoefficientPMF (a i) (S i) (hS i)
      (shiftedSmoothProductMass_coordinate_pos a S hS hZ i))
    (N : ℕ) [NeZero N] (bad : (J → ℤ) → (K → ZMod N) → Prop) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbad : ∀ (fixed : J → ℤ) (fixedDeck : K → ZMod N),
      ((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (B → ZMod N))).eventProbability
        (fun z => bad (Function.extend e z.1.val fixed) (Function.extend d z.2 fixedDeck)) ≤ δ) :
    (((independentProductPMF p).bind
      (fun x => (PMF.uniformOnFinite (K → ZMod N)).map
        (fun y => decide (bad x y)))) true).toReal ≤ δ := by
  apply independentProduct_uniform_refresh_event_probability_le e d p a S hS hZ
    (independentProductPMF_selected_smooth e p a S hS hZ hcoordinate) N bad hδ
  intro fixed fixedDeck
  have he := shiftedSmoothProductFiniteWeights_prod_uniform_event_eq_bind a S hS hZ
    (fun x y => bad (Function.extend e x fixed) (Function.extend d y fixedDeck))
  exact he.symm.trans_le (hbad fixed fixedDeck)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVAEnergyOrder
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem alternating_powerset_sum_zero {I : Type*} [DecidableEq I]
    (S : Finset I) {i : I} (hi : i ∈ S) (g : Finset I → ℝ)
    (hpair : ∀ U ⊆ S.erase i, g (insert i U) = g U) :
    (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * g U) = 0 := by
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i S), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro U hU
  have hu := Finset.mem_powerset.mp hU
  have hni : i ∉ U := fun h => Finset.notMem_erase i S (hu h)
  rw [Finset.card_insert_of_notMem hni, pow_succ, hpair U hu]
  ring

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

noncomputable def productANOVA (S : Finset I) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * productConditionalMean μ (S \ U) f x

theorem productANOVA_inclusion_exclusion (S : Finset I) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productANOVA μ S f x = ∑ T ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - T.card) * productConditionalMean μ T f x := by
  unfold productANOVA
  apply Finset.sum_bij' (fun U _ => S \ U) (fun T _ => S \ T)
  · intro U _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro T _
    exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro U hU
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
  · intro T hT
    exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)
  · intro U hU
    have hu := Finset.mem_powerset.mp hU
    have hc : S.card - (S \ U).card = U.card := by
      rw [Finset.card_sdiff_of_subset hu]
      exact Nat.sub_sub_self (Finset.card_le_card hu)
    rw [hc]

theorem productANOVA_depends (S : Finset I) (f : (∀ i, X i) → ℝ) :
    ProductDependsOn S (productANOVA μ S f) := by
  intro x y hxy
  unfold productANOVA
  apply Finset.sum_congr rfl
  intro U _
  congr 1
  exact productConditionalMean_depends μ (S \ U) f x y
    (fun i hi => hxy i (Finset.sdiff_subset hi))

theorem productConditionalMean_ANOVA (S T : Finset I) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) :
    productConditionalMean μ T (productANOVA μ S f) x =
      if S ⊆ T then productANOVA μ S f x else 0 := by
  classical
  change productConditionalMean μ T (fun y => ∑ U ∈ S.powerset,
    (-1 : ℝ) ^ U.card * productConditionalMean μ (S \ U) f y) x =
      if S ⊆ T then (∑ U ∈ S.powerset,
        (-1 : ℝ) ^ U.card * productConditionalMean μ (S \ U) f x) else 0
  simp only [productConditionalMean_sum, productConditionalMean_smul, productConditionalMean_comp]
  by_cases hST : S ⊆ T
  · rw [ite_eq_left hST]
    apply Finset.sum_congr rfl
    intro U _
    rw [Finset.inter_eq_right.mpr (Finset.sdiff_subset.trans hST)]
  · rw [ite_eq_right hST]
    obtain ⟨i, hi, hni⟩ := Finset.not_subset.mp hST
    apply alternating_powerset_sum_zero S hi
    intro U _
    have he : T ∩ (S \ insert i U) = T ∩ (S \ U) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [hni]
      · simp [hj]
    rw [he]

theorem productANOVA_selfadjoint (S : Finset I) (f g : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => f x * productANOVA μ S g x) =
      (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x * g x) := by
  let p := FiniteProbabilityWeights.pi μ
  simp only [productANOVA, Finset.mul_sum, Finset.sum_mul, FiniteProbabilityWeights.mean_sum]
  apply Finset.sum_congr rfl
  intro U _
  calc
    _ = (-1 : ℝ) ^ U.card * p.mean (fun x => f x * productConditionalMean μ (S \ U) g x) := by
      rw [← p.mean_const_mul]
      congr 1
      funext x
      ring
    _ = (-1 : ℝ) ^ U.card * p.mean (fun x => productConditionalMean μ (S \ U) f x * g x) := by
      rw [productConditionalMean_selfadjoint]
    _ = _ := by
      rw [← p.mean_const_mul]
      congr 1
      funext x
      ring

theorem productANOVA_pairing_self (S : Finset I) (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x ^ 2) =
      (FiniteProbabilityWeights.pi μ).mean (fun x => f x * productANOVA μ S f x) := by
  let p := FiniteProbabilityWeights.pi μ
  calc
    _ = p.mean (fun x => productANOVA μ S f x * productANOVA μ S f x) := by
      simp only [pow_two]
      rfl
    _ = ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
        p.mean (fun x => f x * productConditionalMean μ (S \ U) (productANOVA μ S f) x) := by
      change p.mean (fun x => (∑ U ∈ S.powerset,
        (-1 : ℝ) ^ U.card * productConditionalMean μ (S \ U) f x) * productANOVA μ S f x) = _
      simp only [Finset.sum_mul, FiniteProbabilityWeights.mean_sum]
      apply Finset.sum_congr rfl
      intro U _
      calc
        _ = (-1 : ℝ) ^ U.card * p.mean (fun x =>
            productConditionalMean μ (S \ U) f x * productANOVA μ S f x) := by
          rw [← p.mean_const_mul]
          congr 1
          funext x
          ring
        _ = _ := by rw [← productConditionalMean_selfadjoint]
    _ = _ := by
      rw [Finset.sum_eq_single ∅]
      · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
          productConditionalMean_ANOVA, Finset.Subset.refl, ite_true]
        rfl
      · intro U hU hUne
        have hUS := Finset.mem_powerset.mp hU
        have hn : ¬ S ⊆ S \ U := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hUne
          intro h
          exact (Finset.mem_sdiff.mp (h (hUS hi))).2 hi
        simp only [productConditionalMean_ANOVA, hn, ite_false, mul_zero, p.mean_const]
      · simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productANOVA_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : ι → Type*} [∀ i, Fintype (Y i)] (ν : ∀ i, FiniteProbabilityWeights (Y i))
    (S : Finset ι) (f : (∀ i, Y i) → ℝ) (x : ∀ i, Y i) :
    productANOVA ν S (productANOVA ν S f) x = productANOVA ν S f x := by
  rw [productANOVA, Finset.sum_eq_single ∅]
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
      productConditionalMean_ANOVA, Finset.Subset.refl, ite_true]
  · intro U hU hne
    have hUS := Finset.mem_powerset.mp hU
    have hn : ¬ S ⊆ S \ U := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      intro h
      exact (Finset.mem_sdiff.mp (h (hUS hi))).2 hi
    simp only [productConditionalMean_ANOVA, hn, ite_false, mul_zero]
  · simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_mul_blocks (I J A B : Finset ι) (hIJ : Disjoint I J)
    (hAI : A ⊆ I) (hBJ : B ⊆ J) (f g : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn I f) (hg : ProductDependsOn J g) (x : ∀ i, X i) :
    productANOVA μ (A ∪ B) (fun y => f y * g y) x = productANOVA μ A f x * productANOVA μ B g x := by
  have hAB := hIJ.mono hAI hBJ
  simp only [productANOVA_inclusion_exclusion]
  rw [disjoint_powerset_sum A B hAB]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  apply Finset.sum_congr rfl
  intro V hV
  have hUA := Finset.mem_powerset.mp hU
  have hVB := Finset.mem_powerset.mp hV
  have hUV := hAB.mono hUA hVB
  rw [productConditionalMean_mul_disjoint μ I J (U ∪ V) hIJ f g hf hg x,
    productConditionalMean_union_irrelevant μ I U V (hIJ.mono_right (hVB.trans hBJ)) f hf x]
  have he := productConditionalMean_union_irrelevant μ J V U
    (hIJ.symm.mono_right (hUA.trans hAI)) g hg x
  rw [Finset.union_comm] at he
  rw [he]
  have hc : (A ∪ B).card - (U ∪ V).card = (A.card - U.card) + (B.card - V.card) := by
    rw [Finset.card_union_of_disjoint hAB, Finset.card_union_of_disjoint hUV]
    have := Finset.card_le_card hUA
    have := Finset.card_le_card hVB
    omega
  rw [hc, pow_add]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_orthogonal_of_not_subset (S T : Finset I) (hTS : ¬ T ⊆ S)
    (f g : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x * productANOVA μ T g x) = 0 := by
  have h := productConditionalMean_selfadjoint μ S (productANOVA μ S f) (productANOVA μ T g)
  simpa [productConditionalMean_ANOVA, hTS, FiniteProbabilityWeights.mean_const] using h.symm

theorem productANOVA_orthogonal (S T : Finset I) (hST : S ≠ T)
    (f g : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x * productANOVA μ T g x) = 0 := by
  by_cases hTS : T ⊆ S
  · have hn : ¬ S ⊆ T := fun h => hST (Finset.Subset.antisymm h hTS)
    simpa only [mul_comm] using productANOVA_orthogonal_of_not_subset μ T S hn g f
  · exact productANOVA_orthogonal_of_not_subset μ S T hTS f g

noncomputable def productANOVATruncation (D : Finset (Finset I))
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ := ∑ S ∈ D, productANOVA μ S f x

noncomputable def productANOVAEnergy (D : Finset (Finset I)) (f : (∀ i, X i) → ℝ) : ℝ :=
  ∑ S ∈ D, (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVA μ S f x ^ 2)

theorem productANOVAEnergy_nonneg (D : Finset (Finset I)) (f : (∀ i, X i) → ℝ) :
    0 ≤ productANOVAEnergy μ D f :=
  Finset.sum_nonneg (fun _ _ => (FiniteProbabilityWeights.pi μ).mean_nonneg (fun _ => sq_nonneg _))

theorem productANOVAEnergy_pairing (D : Finset (Finset I)) (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ D f =
      (FiniteProbabilityWeights.pi μ).mean (fun x => f x * productANOVATruncation μ D f x) := by
  simp only [productANOVAEnergy, productANOVATruncation, Finset.mul_sum,
    FiniteProbabilityWeights.mean_sum, productANOVA_pairing_self]

theorem productANOVAEnergy_square (D : Finset (Finset I)) (f : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => productANOVATruncation μ D f x ^ 2) =
      productANOVAEnergy μ D f := by
  simp only [productANOVATruncation, productANOVAEnergy, pow_two, Finset.sum_mul,
    Finset.mul_sum, FiniteProbabilityWeights.mean_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.sum_eq_single S]
  · intro T _ hTS
    exact productANOVA_orthogonal μ T S hTS f f
  · exact fun h => False.elim (h hS)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem ProductDependsOn.prod {I J : Type*} {X : I → Type*}
    (S : Finset I) (D : Finset J) (f : J → (∀ i, X i) → ℝ)
    (hf : ∀ j ∈ D, ProductDependsOn S (f j)) :
    ProductDependsOn S (fun x => ∏ j ∈ D, f j x) := by
  intro x y hxy
  exact Finset.prod_congr rfl (fun j hj => hf j hj x y hxy)

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productMean_mul_zero_of_conditionalMean_zero (S : Finset I)
    (f g : (∀ i, X i) → ℝ) (hf : ProductDependsOn S f)
    (hg : ∀ x, productConditionalMean μ S g x = 0) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => f x * g x) = 0 := by
  have h := productConditionalMean_selfadjoint μ S f g
  simpa only [hg, productConditionalMean_of_depends μ S hf, mul_zero,
    FiniteProbabilityWeights.mean_const] using h.symm

theorem productANOVA_unique_coordinate_zero {J : Type*} (D : Finset J)
    (S : J → Finset I) (f : J → (∀ i, X i) → ℝ) {j₀ : J} (hj₀ : j₀ ∈ D)
    {i : I} (hi : i ∈ S j₀) (hother : ∀ j ∈ D, j ≠ j₀ → i ∉ S j) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ j ∈ D, productANOVA μ (S j) (f j) x) = 0 := by
  classical
  let T : Finset I := Finset.univ.erase i
  let g := fun x => ∏ j ∈ D.erase j₀, productANOVA μ (S j) (f j) x
  have hg : ProductDependsOn T g := by
    apply ProductDependsOn.prod
    intro j hj
    apply (productANOVA_depends μ (S j) (f j)).mono
    intro a ha
    apply Finset.mem_erase.mpr
    constructor
    · intro hai
      subst a
      exact hother j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 ha
    · exact Finset.mem_univ _
  have hnot : ¬ S j₀ ⊆ T := by
    intro hST
    exact Finset.notMem_erase i Finset.univ (hST hi)
  have hcenter (x : ∀ i, X i) : productConditionalMean μ T (productANOVA μ (S j₀) (f j₀)) x = 0 := by
    rw [productConditionalMean_ANOVA, ite_eq_right hnot]
  calc
    (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ j ∈ D, productANOVA μ (S j) (f j) x) =
        (FiniteProbabilityWeights.pi μ).mean (fun x => g x * productANOVA μ (S j₀) (f j₀) x) := by
      congr 1
      funext x
      exact (Finset.prod_erase_mul D (fun j => productANOVA μ (S j) (f j) x) hj₀).symm
    _ = 0 := productMean_mul_zero_of_conditionalMean_zero μ T g _ hg hcenter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_abs_le (S : Finset I) (f : (∀ i, X i) → ℝ)
    (x : ∀ i, X i) {L : ℝ}
    (hraw : ∀ T ⊆ S, |productConditionalMean μ T f x| ≤ L) :
    |productANOVA μ S f x| ≤ (2 : ℝ) ^ S.card * L := by
  unfold productANOVA
  calc
    _ ≤ ∑ U ∈ S.powerset, |(-1 : ℝ) ^ U.card * productConditionalMean μ (S \ U) f x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ S.powerset, L := by
      apply Finset.sum_le_sum
      intro U _
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
        hraw (S \ U) Finset.sdiff_subset
    _ = _ := by simp

theorem productANOVA_weighted_cap (r f : (∀ i, X i) → ℝ)
    (hr : ∀ x, 0 ≤ r x) {M η : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ M) (S : Finset I)
    (hclose : ∀ T ⊆ S, ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productConditionalMean μ T r x - 1| ≤ η)
    (x : ∀ i, X i) (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    |productANOVA μ S (fun y => r y * f y) x| ≤ (2 : ℝ) ^ S.card * (M * (1 + η)) := by
  apply productANOVA_abs_le μ S _ x
  intro T hT
  have hc := productConditionalMean_weighted_cap μ r f hr hf T x
  rw [abs_of_nonneg hc.1]
  have he := (abs_le.mp (hclose T hT x hx)).2
  exact hc.2.trans (mul_le_mul_of_nonneg_left (by linarith) hM)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_sectionAverage (T A U : Finset I) (hAT : A ⊆ T)
    (hTU : Disjoint T U) (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ U (productSectionAverage μ T A z f) x =
      ∑ B ∈ U.powerset, (-1 : ℝ) ^ (U.card - B.card) *
        productConditionalMean μ (A ∪ B) f (productCoordinateMix T z x) := by
  rw [productANOVA_inclusion_exclusion]
  apply Finset.sum_congr rfl
  intro B hB
  rw [productConditionalMean_sectionAverage μ T A B hAT]
  have hBT : Disjoint B T := hTU.symm.mono_left (Finset.mem_powerset.mp hB)
  rw [Finset.sdiff_eq_self_of_disjoint hBT]

theorem productANOVA_disjoint_section (T U : Finset I) (hTU : Disjoint T U)
    (z : ∀ i, X i) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ (T ∪ U) f (productCoordinateMix T z x) =
      ∑ A ∈ T.powerset, (-1 : ℝ) ^ (T.card - A.card) *
        productANOVA μ U (productSectionAverage μ T A z f) x := by
  rw [productANOVA_inclusion_exclusion, disjoint_powerset_sum T U hTU]
  apply Finset.sum_congr rfl
  intro A hA
  have hAT := Finset.mem_powerset.mp hA
  rw [productANOVA_sectionAverage μ T A U hAT hTU, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  have hBU := Finset.mem_powerset.mp hB
  have hAB : Disjoint A B := hTU.mono hAT hBU
  have he : (T ∪ U).card - (A ∪ B).card = (T.card - A.card) + (U.card - B.card) := by
    rw [Finset.card_union_of_disjoint hTU, Finset.card_union_of_disjoint hAB]
    have ha := Finset.card_le_card hAT
    have hb := Finset.card_le_card hBU
    omega
  rw [he, pow_add, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem productANOVAEnergy_le_mean_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))
    (D : Finset (Finset ι)) (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ D f ≤ (FiniteProbabilityWeights.pi μ).mean (fun x => f x ^ 2) := by
  have hcs := (FiniteProbabilityWeights.pi μ).mean_mul_sq_le f (productANOVATruncation μ D f)
  rw [productANOVAEnergy_square, ← productANOVAEnergy_pairing] at hcs
  by_cases hz : productANOVAEnergy μ D f = 0
  · rw [hz]
    exact FiniteProbabilityWeights.mean_nonneg _ (fun x => sq_nonneg (f x))
  · have hp : 0 < productANOVAEnergy μ D f :=
      lt_of_le_of_ne (productANOVAEnergy_nonneg μ D f) (Ne.symm hz)
    rw [pow_two] at hcs
    exact le_of_mul_le_mul_right hcs hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_reconstruct (S : Finset ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    (∑ T ∈ S.powerset, productANOVA μ T f x) = productConditionalMean μ S f x :=
  subsetAlternatingTransform_sum S (fun T => productConditionalMean μ T f x)

theorem productANOVATruncation_of_depends (S : Finset ι) (f : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn S f) : productANOVATruncation μ S.powerset f = f := by
  funext x
  exact (productANOVA_reconstruct μ S f x).trans (productConditionalMean_of_depends μ S hf x)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_conditional_commute (S T : Finset ι) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ S (productConditionalMean μ T f) x =
      productConditionalMean μ T (productANOVA μ S f) x := by
  change (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
      productConditionalMean μ (S \ U) (productConditionalMean μ T f) x) =
    productConditionalMean μ T (fun y => ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card *
      productConditionalMean μ (S \ U) f y) x
  simp only [productConditionalMean_sum, productConditionalMean_smul,
    productConditionalMean_comp, Finset.inter_comm]

theorem productANOVA_of_depends_not_subset (T : Finset ι) (f : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn T f) (S : Finset ι) (hS : ¬S ⊆ T) (x : ∀ i, X i) :
    productANOVA μ S f x = 0 := by
  have he : productConditionalMean μ T f = f := funext (productConditionalMean_of_depends μ T hf)
  calc
    _ = productANOVA μ S (productConditionalMean μ T f) x := by rw [he]
    _ = productConditionalMean μ T (productANOVA μ S f) x := productANOVA_conditional_commute μ S T f x
    _ = 0 := by rw [productConditionalMean_ANOVA, ite_eq_right hS]

theorem productANOVAEnergy_of_depends_filter (T : Finset ι) (f : (∀ i, X i) → ℝ)
    (hf : ProductDependsOn T f) (D : Finset (Finset ι)) :
    productANOVAEnergy μ D f = productANOVAEnergy μ (D.filter (fun S => S ⊆ T)) f := by
  classical
  unfold productANOVAEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S ⊆ T
  · rw [ite_eq_left hS]
  · simp only [ite_eq_right hS, productANOVA_of_depends_not_subset μ T f hf S hS,
      zero_pow (by decide : 2 ≠ 0), FiniteProbabilityWeights.mean_const]

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_energy_le_lp (D : Finset (Finset I)) (f : (∀ i, X i) → ℝ)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    productANOVAEnergy μ D f ≤
      finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight p f *
        finiteWeightedLp (FiniteProbabilityWeights.pi μ).weight q (productANOVATruncation μ D f) := by
  rw [productANOVAEnergy_pairing]
  exact (le_abs_self _).trans (finiteWeightedHolder_pair
    (FiniteProbabilityWeights.pi μ).weight (FiniteProbabilityWeights.pi μ).nonneg
    p q hp hq hpq f (productANOVATruncation μ D f))

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVAEnergy_mono {D E : Finset (Finset I)} (hDE : D ⊆ E)
    (f : (∀ i, X i) → ℝ) : productANOVAEnergy μ D f ≤ productANOVAEnergy μ E f := by
  apply Finset.sum_le_sum_of_subset_of_nonneg hDE
  intro U _ _
  exact (FiniteProbabilityWeights.pi μ).mean_nonneg (fun _ => sq_nonneg _)

theorem productANOVAEnergy_le_level (D : Finset (Finset I)) (d : ℕ)
    (hD : ∀ U ∈ D, U.card = d) (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ D f ≤ productANOVAEnergy μ (Finset.univ.powersetCard d) f := by
  apply productANOVAEnergy_mono μ _ f
  intro U hU
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hD U hU⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ObservedSourceEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem mean_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (e : X ≃ Y)
    (hweight : ∀ x, q.weight (e x) = p.weight x) (f : Y → ℝ) :
    p.mean (fun x => f (e x)) = q.mean f := by
  calc
    _ = ∑ x, q.weight (e x) * f (e x) := by
      unfold mean
      simp only [hweight]
    _ = _ := e.sum_comp (fun y => q.weight y * f y)

theorem uniform_mean_equiv {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (e : X ≃ Y) (f : Y → ℝ) :
    (uniform X).mean (fun x => f (e x)) = (uniform Y).mean f := by
  simp only [uniform_mean]
  exact Fintype.expect_equiv e _ f (fun _ => rfl)

theorem fiberMean_equiv {Ω X Y : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (e : X ≃ Y) (F : Ω → X) (w : Ω → ℝ) (x : X) :
    p.fiberMean (fun z => e (F z)) (e x) w = p.fiberMean F x w := by
  unfold fiberMean
  simp only [e.injective.eq_iff]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped Classical

theorem uniform_observedProductDensity_source_equiv {Ω Ω' ι : Type*}
    [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω'] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (e : Ω ≃ Ω')
    (F : Ω' → ∀ i, X i) (w : Ω' → ℝ) :
    observedProductDensity μ (FiniteProbabilityWeights.uniform Ω)
      (fun z => F (e z)) (fun z => w (e z)) =
      observedProductDensity μ (FiniteProbabilityWeights.uniform Ω') F w := by
  classical
  funext x
  unfold observedProductDensity finiteWeightDensity
  congr 1
  unfold FiniteProbabilityWeights.fiberMean
  dsimp only
  rw [FiniteProbabilityWeights.uniform_mean, FiniteProbabilityWeights.uniform_mean]
  exact Fintype.expect_equiv e _ _ (fun _ => rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ObservedDensityTesting
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

noncomputable def productSectionDensityWeight (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  productSectionAverage μ T A z (fun y => rho y * F y) x /
    productSectionAverage μ T A z rho x

theorem productSectionDensityWeight_nonneg (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x)
    (x : ∀ i, X i) : 0 ≤ productSectionDensityWeight μ T A z rho F x := by
  apply div_nonneg
  · exact productSectionAverage_nonneg μ T A z _ (fun y => mul_nonneg (hrho y) (hF y)) x
  · exact productSectionAverage_nonneg μ T A z rho hrho x

theorem productSectionDensityWeight_le (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i) :
    productSectionDensityWeight μ T A z rho F x ≤ M := by
  unfold productSectionDensityWeight
  by_cases hz : productSectionAverage μ T A z rho x = 0
  · rw [hz, div_zero]
    exact hM
  · have hp : 0 < productSectionAverage μ T A z rho x :=
      lt_of_le_of_ne (productSectionAverage_nonneg μ T A z rho hrho x) (Ne.symm hz)
    exact (div_le_iff₀ hp).mpr (productSectionAverage_weighted_cap μ T A z rho F hrho hF x).2

theorem productSectionDensityWeight_mul (T A : Finset I) (z : ∀ i, X i)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) {M : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i) :
    productSectionAverage μ T A z rho x * productSectionDensityWeight μ T A z rho F x =
      productSectionAverage μ T A z (fun y => rho y * F y) x := by
  by_cases hz : productSectionAverage μ T A z rho x = 0
  · rw [hz, zero_mul, productSectionAverage_weighted_zero μ T A z rho F hrho hF x hz]
  · unfold productSectionDensityWeight
    field_simp

noncomputable def productNormalizedSectionWeight (T A : Finset I) (z : ∀ i, X i)
    (K : ℝ) (rho F : (∀ i, X i) → ℝ) (x : ∀ i, X i) : ℝ :=
  (K ^ A.card)⁻¹ * productSectionDensityWeight μ T A z rho F x

theorem productNormalizedSectionWeight_nonneg (T A : Finset I) (z : ∀ i, X i)
    {K : ℝ} (hK : 0 ≤ K) (rho F : (∀ i, X i) → ℝ)
    (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x) (x : ∀ i, X i) :
    0 ≤ productNormalizedSectionWeight μ T A z K rho F x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hK _)) (productSectionDensityWeight_nonneg μ T A z rho F hrho hF x)

theorem productNormalizedSectionWeight_le (T A : Finset I) (z : ∀ i, X i)
    {K M : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) (rho F : (∀ i, X i) → ℝ)
    (hrho : ∀ x, 0 ≤ rho x) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i) :
    productNormalizedSectionWeight μ T A z K rho F x ≤ M := by
  have hp : 1 ≤ K ^ A.card := one_le_pow₀ hK
  exact (mul_le_mul_of_nonneg_left (productSectionDensityWeight_le μ T A z rho F hrho hM hF x)
    (inv_nonneg.mpr (zero_le_one.trans hp))).trans
    ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hp) hM).trans_eq (one_mul M))

theorem productNormalizedSection_weighted_eq (T A : Finset I) (z : ∀ i, X i) (K : ℝ)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x) {M : ℝ}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M) (x : ∀ i, X i) :
    productNormalizedSection μ T A z K (fun y => rho y * F y) x =
      productSectionAverage μ T A z rho x * productNormalizedSectionWeight μ T A z K rho F x := by
  unfold productNormalizedSection productNormalizedSectionWeight
  rw [← productSectionDensityWeight_mul μ T A z rho F hrho hF x]
  ring

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem observedProductDensity_nonneg (f : Ω → ℝ) (hf : ∀ z, 0 ≤ f z) (x : ∀ i, X i) :
    0 ≤ observedProductDensity μ p F f x := by
  apply finiteWeightDensity_nonneg
  intro y
  exact p.fiberMean_nonneg F y f hf

theorem observedProductDensity_mono {f g : Ω → ℝ} (hfg : ∀ z, f z ≤ g z) (x : ∀ i, X i) :
    observedProductDensity μ p F f x ≤ observedProductDensity μ p F g x := by
  classical
  apply div_le_div_of_nonneg_right _ ((FiniteProbabilityWeights.pi μ).nonneg x)
  apply p.mean_mono
  intro z
  split_ifs
  · exact hfg z
  · exact le_rfl

theorem observedProductDensity_add (f g : Ω → ℝ) (x : ∀ i, X i) :
    observedProductDensity μ p F (fun z => f z + g z) x =
      observedProductDensity μ p F f x + observedProductDensity μ p F g x := by
  classical
  have he : p.fiberMean F x (fun z => f z + g z) = p.fiberMean F x f + p.fiberMean F x g := by
    unfold FiniteProbabilityWeights.fiberMean
    rw [← p.mean_add]
    congr 1
    funext z
    split_ifs <;> simp
  change p.fiberMean F x (fun z => f z + g z) / _ = p.fiberMean F x f / _ + p.fiberMean F x g / _
  rw [he, add_div]

theorem observedProductDensity_zero (x : ∀ i, X i) :
    observedProductDensity μ p F (fun _ => 0) x = 0 := by
  classical
  simp [observedProductDensity, finiteWeightDensity, FiniteProbabilityWeights.fiberMean,
    FiniteProbabilityWeights.mean_const]

theorem observedProductDensity_mean (hμ : ∀ i x, 0 < (μ i).weight x)
    (f : Ω → ℝ) (base : ∀ i, X i) :
    (FiniteProbabilityWeights.pi μ).mean (observedProductDensity μ p F f) = p.mean f := by
  have h := observedProductDensity_conditional μ hμ p F f ∅ base
  rw [productConditionalMean_empty, productFiberMass_empty, (FiniteProbabilityWeights.pi μ).total,
    div_one] at h
  simpa [productFiberIndicator] using h

theorem observedProductDensity_marginal_le (hμ : ∀ i x, 0 < (μ i).weight x)
    (f : Ω → ℝ) (hf : ∀ z, f z ≤ 1) {η : ℝ} {r : ℕ}
    (hbase : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η r)
    (S : Finset ι) (hS : S.card ≤ r) (x : ∀ i, X i) :
    productConditionalMean μ S (observedProductDensity μ p F f) x ≤ 1 + η := by
  have hm : productConditionalMean μ S (observedProductDensity μ p F f) x ≤
      productConditionalMean μ S (observedProductDensity μ p F (fun _ => 1)) x :=
    (FiniteProbabilityWeights.pi μ).mean_mono
      (fun y => observedProductDensity_mono μ p F hf (productCoordinateMix S x y))
  have hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0 :=
    (Finset.prod_pos (fun i _ => hμ i (x i))).ne'
  have hb := (abs_le.mp (hbase S hS x hx)).2
  linarith

end Erdos3

end

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem exists_massNormalizedSection_density_data
    (T A : Finset ι) (hAT : A ⊆ T) (z : ∀ i, X i)
    (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {m τ η : ℝ} (hτ : 0 < τ) (hm : τ ≤ m) {s : ℕ} (hAs : A.card ≤ s)
    (rho f : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hclose : ProductMarginalsClose μ rho η s) :
    ∃ rho' f' : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ rho' x) ∧ (∀ x, 0 ≤ f' x ∧ f' x ≤ τ⁻¹) ∧
      (fun x => m⁻¹ * productSectionAverage μ T A z (fun y => rho y * f y) x) =
        (fun x => rho' x * f' x) ∧
      ProductMarginalsClose μ rho' η (s - A.card) := by
  let rho' := productSectionAverage μ T A z rho
  let f' := fun x => m⁻¹ * productSectionDensityWeight μ T A z rho f x
  have hmpos : 0 < m := hτ.trans_le hm
  have hinv : m⁻¹ ≤ τ⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hτ hm
  refine ⟨rho', f', productSectionAverage_nonneg μ T A z rho hrho, ?_, ?_, ?_⟩
  · intro x
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hmpos.le)
        (productSectionDensityWeight_nonneg μ T A z rho f hrho (fun y => (hf y).1) x)
    · change m⁻¹ * productSectionDensityWeight μ T A z rho f x ≤ τ⁻¹
      calc
        _ ≤ m⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (productSectionDensityWeight_le μ T A z rho f hrho zero_le_one hf x) (inv_nonneg.mpr hmpos.le)
        _ ≤ τ⁻¹ := by simpa only [mul_one] using hinv
  · funext x
    dsimp only [rho', f']
    rw [← productSectionDensityWeight_mul μ T A z rho f hrho hf x]
    ring
  · exact ProductMarginalsClose.section μ hclose T A hAT hAs z hz

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productNormalizedSection_density_data (T A : Finset I) (hAT : A ⊆ T)
    (z : ∀ i, X i) (hz : (FiniteProbabilityWeights.pi μ).weight z ≠ 0)
    {K M eta : ℝ} (hK : 1 ≤ K) (hM : 0 ≤ M) {r s : ℕ}
    (hAr : A.card ≤ r) (hAs : A.card ≤ s)
    (rho F : (∀ i, X i) → ℝ) (hrho : ∀ x, 0 ≤ rho x)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ M)
    (hclose : ProductMarginalsClose μ rho eta s)
    (hbound : ProductBoundedMarginals μ (fun x => rho x * F x) K r) :
    ∃ rho' F' : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ rho' x) ∧ (∀ x, 0 ≤ F' x ∧ F' x ≤ M) ∧
      productNormalizedSection μ T A z K (fun x => rho x * F x) = (fun x => rho' x * F' x) ∧
      ProductMarginalsClose μ rho' eta (s - A.card) ∧
      ProductBoundedMarginals μ (fun x => rho' x * F' x) K (r - A.card) := by
  let rho' := productSectionAverage μ T A z rho
  let F' := productNormalizedSectionWeight μ T A z K rho F
  have he : productNormalizedSection μ T A z K (fun x => rho x * F x) = (fun x => rho' x * F' x) :=
    funext (productNormalizedSection_weighted_eq μ T A z K rho F hrho hF)
  refine ⟨rho', F', productSectionAverage_nonneg μ T A z rho hrho, ?_, he, ?_, ?_⟩
  · intro x
    exact ⟨productNormalizedSectionWeight_nonneg μ T A z (zero_le_one.trans hK) rho F hrho
      (fun y => (hF y).1) x, productNormalizedSectionWeight_le μ T A z hK hM rho F hrho hF x⟩
  · exact ProductMarginalsClose.section μ hclose T A hAT hAs z hz
  · rw [← he]
    exact productNormalizedSection_boundedMarginals μ T A hAT z hz hK hAr _ hbound

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem observedProductDensity_factor (w : Ω → ℝ) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ M) (x : ∀ i, X i) :
    observedProductDensity μ p F w x =
      observedProductDensity μ p F (fun _ => 1) x * p.fiberTest F w x := by
  change p.fiberMean F x w / (FiniteProbabilityWeights.pi μ).weight x =
    (p.fiberMean F x (fun _ => 1) / (FiniteProbabilityWeights.pi μ).weight x) * p.fiberTest F w x
  rw [← p.mass_mul_fiberTest F w M hw x]
  ring

theorem observedProductDensity_bounded_factor (w : Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ M) :
    ∃ f : (∀ i, X i) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ M) ∧
      observedProductDensity μ p F w = (fun x => observedProductDensity μ p F (fun _ => 1) x * f x) := by
  exact ⟨p.fiberTest F w, p.fiberTest_bounds F w M hM hw,
    funext (observedProductDensity_factor μ p F w M hw)⟩

end Erdos3

end

section

namespace Erdos3.ProductCylinder

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
  (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)

include hμ

theorem normalized_density_data (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (c : ProductCylinder X) {τ η : ℝ} (hτ : 0 < τ)
    (hm : τ ≤ c.mass μ base (observedProductDensity μ p F w))
    {s : ℕ} (hcs : c.1.card ≤ s)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η s) :
    ∃ rho' f' : (∀ i, X i) → ℝ,
      (∀ x, 0 ≤ rho' x) ∧ (∀ x, 0 ≤ f' x ∧ f' x ≤ τ⁻¹) ∧
      normalizedSection μ base (observedProductDensity μ p F w) c = (fun x => rho' x * f' x) ∧
      ProductMarginalsClose μ rho' η (s - c.1.card) := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w 1 zero_le_one hw
  have hrho := observedProductDensity_nonneg μ p F (fun _ => 1) (fun _ => zero_le_one)
  have hz : (FiniteProbabilityWeights.pi μ).weight (c.assignment base) ≠ 0 :=
    (Finset.prod_pos (fun i _ => hμ i (c.assignment base i))).ne'
  obtain ⟨rho', f', hrho', hf', he', hc⟩ := exists_massNormalizedSection_density_data μ c.1 c.1
    (by rfl) (c.assignment base) hz hτ hm hcs
    (observedProductDensity μ p F (fun _ => 1)) f hrho hf hclose
  refine ⟨rho', f', hrho', hf', ?_, hc⟩
  have hsec := congrArg (productSectionAverage μ c.1 c.1 (c.assignment base)) he
  unfold normalizedSection
  rw [hsec]
  exact he'

end Erdos3.ProductCylinder

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

noncomputable def normalizedObservedDensity (w : Ω → ℝ) (scale : ℝ) (x : ∀ i, X i) : ℝ :=
  scale⁻¹ * observedProductDensity μ p F w x

theorem normalizedObservedDensity_factor (w : Ω → ℝ) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    (scale : ℝ) (hscale : 0 < scale) :
    ∃ f : (∀ i, X i) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ scale⁻¹) ∧
      normalizedObservedDensity μ p F w scale =
        (fun x => observedProductDensity μ p F (fun _ => 1) x * f x) := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w 1 zero_le_one hw
  refine ⟨fun x => scale⁻¹ * f x, ?_, ?_⟩
  · intro x
    refine ⟨mul_nonneg (inv_nonneg.mpr hscale.le) (hf x).1, ?_⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf x).2 (inv_nonneg.mpr hscale.le)
  · funext x
    unfold normalizedObservedDensity
    rw [congrFun he x]
    ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem FiniteProbabilityWeights.mean_fiber_factor {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (p : FiniteProbabilityWeights Ω) (F : Ω → Y) (w : Ω → ℝ) (a : Y → ℝ) :
    p.mean (fun z => w z * a (F z)) = ∑ y, p.fiberMean F y w * a y := by
  unfold FiniteProbabilityWeights.fiberMean FiniteProbabilityWeights.mean
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [mul_ite, ite_mul, mul_assoc]

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i)

theorem observedProductDensity_test (hμ : ∀ i x, 0 < (μ i).weight x)
    (w : Ω → ℝ) (a : (∀ i, X i) → ℝ) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => observedProductDensity μ p F w x * a x) =
      p.mean (fun z => w z * a (F z)) := by
  unfold observedProductDensity
  rw [mean_finiteWeightDensity]
  · exact (p.mean_fiber_factor F w a).symm
  · intro x hx
    exact False.elim ((Finset.prod_pos (fun i _ => hμ i (x i))).ne' hx)

theorem observedProductDensity_component_cap (hμ : ∀ i x, 0 < (μ i).weight x)
    (w : Ω → ℝ) {M eta : ℝ} (hM : 0 ≤ M) (heta : 0 ≤ eta)
    (hw : ∀ z, 0 ≤ w z ∧ w z ≤ M) {b : ℕ}
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) eta b)
    (S : Finset ι) (hS : S.card ≤ b) (x : ∀ i, X i) :
    |productANOVA μ S (observedProductDensity μ p F w) x| ≤ (2 : ℝ) ^ b * M * (1 + eta) := by
  obtain ⟨f, hf, he⟩ := observedProductDensity_bounded_factor μ p F w M hM hw
  rw [he]
  have hc := productANOVA_weighted_cap μ (observedProductDensity μ p F (fun _ => 1)) f
    (observedProductDensity_nonneg μ p F (fun _ => 1) (fun _ => zero_le_one)) hM hf S
    (fun T hT => hclose T ((Finset.card_le_card hT).trans hS)) x
    (Finset.prod_pos (fun i _ => hμ i (x i))).ne'
  have hp : (2 : ℝ) ^ S.card ≤ (2 : ℝ) ^ b := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS
  calc
    _ ≤ (2 : ℝ) ^ S.card * (M * (1 + eta)) := hc
    _ ≤ (2 : ℝ) ^ b * (M * (1 + eta)) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductEquivTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

omit [DecidableEq ι] [∀ i, Fintype (Y i)] in
theorem productCoordinate_indicator (x y : ∀ i, Y i) :
    (if x = y then (1 : ℝ) else 0) = ∏ i, if x i = y i then (1 : ℝ) else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

theorem productMean_coordinate_transport (p : ∀ i, FiniteProbabilityWeights (X i))
    (q : ∀ i, FiniteProbabilityWeights (Y i)) (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (p i).mean (fun x => f (F i x)) = (q i).mean f)
    (f : (∀ i, Y i) → ℝ) :
    (FiniteProbabilityWeights.pi p).mean (fun x => f (fun i => F i (x i))) =
      (FiniteProbabilityWeights.pi q).mean f := by
  classical
  have he (x : ∀ i, X i) : f (fun i => F i (x i)) =
      ∑ y : ∀ i, Y i, f y * ∏ i, if F i (x i) = y i then (1 : ℝ) else 0 := by
    simp_rw [← productCoordinate_indicator]
    simp
  have hi (i : ι) (y : Y i) : (p i).mean (fun z => if F i z = y then (1 : ℝ) else 0) =
      (q i).weight y := by
    rw [hF i (fun z => if z = y then (1 : ℝ) else 0)]
    simp [FiniteProbabilityWeights.mean]
  have hp (y : ∀ i, Y i) : (FiniteProbabilityWeights.pi p).mean
      (fun x => ∏ i, if F i (x i) = y i then (1 : ℝ) else 0) = ∏ i, (q i).weight (y i) := by
    rw [FiniteProbabilityWeights.mean_pi_product p (fun i z => if F i z = y i then (1 : ℝ) else 0)]
    exact Finset.prod_congr rfl (fun i _ => hi i (y i))
  simp_rw [he, FiniteProbabilityWeights.mean_sum, FiniteProbabilityWeights.mean_const_mul, hp]
  unfold FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro y _
  change f y * (∏ i, (q i).weight (y i)) = (∏ i, (q i).weight (y i)) * f y
  ring

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
theorem productCoordinateMix_map (F : ∀ i, X i → Y i) (S : Finset ι) (x y : ∀ i, X i) :
    (fun i => F i (productCoordinateMix S x y i)) =
      productCoordinateMix S (fun i => F i (x i)) (fun i => F i (y i)) := by
  funext i
  by_cases hi : i ∈ S <;> simp [productCoordinateMix, hi]

theorem productConditionalMean_coordinate_transport (p : ∀ i, FiniteProbabilityWeights (X i))
    (q : ∀ i, FiniteProbabilityWeights (Y i)) (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (p i).mean (fun x => f (F i x)) = (q i).mean f)
    (S : Finset ι) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean p S (fun y => f (fun i => F i (y i))) x =
      productConditionalMean q S f (fun i => F i (x i)) := by
  simp only [productConditionalMean, productCoordinateMix_map]
  exact productMean_coordinate_transport p q F hF
    (fun y => f (productCoordinateMix S (fun i => F i (x i)) y))

theorem productANOVA_coordinate_transport (p : ∀ i, FiniteProbabilityWeights (X i))
    (q : ∀ i, FiniteProbabilityWeights (Y i)) (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (p i).mean (fun x => f (F i x)) = (q i).mean f)
    (S : Finset ι) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productANOVA p S (fun y => f (fun i => F i (y i))) x =
      productANOVA q S f (fun i => F i (x i)) := by
  simp only [productANOVA, productConditionalMean_coordinate_transport p q F hF]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (ν : ∀ i, FiniteProbabilityWeights (Y i))

theorem productANOVATruncation_coordinate_transport (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => f (F i x)) = (ν i).mean f)
    (D : Finset (Finset ι)) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productANOVATruncation μ D (fun y => f (fun i => F i (y i))) x =
      productANOVATruncation ν D f (fun i => F i (x i)) := by
  simp only [productANOVATruncation, productANOVA_coordinate_transport μ ν F hF]

theorem productANOVAEnergy_coordinate_transport (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => f (F i x)) = (ν i).mean f)
    (D : Finset (Finset ι)) (f : (∀ i, Y i) → ℝ) :
    productANOVAEnergy μ D (fun x => f (fun i => F i (x i))) = productANOVAEnergy ν D f := by
  unfold productANOVAEnergy
  apply Finset.sum_congr rfl
  intro S _
  simp only [productANOVA_coordinate_transport μ ν F hF]
  exact productMean_coordinate_transport μ ν F hF (fun y => productANOVA ν S f y ^ 2)

theorem productSectionAverage_coordinate_transport (F : ∀ i, X i → Y i)
    (hF : ∀ i (f : Y i → ℝ), (μ i).mean (fun x => f (F i x)) = (ν i).mean f)
    (T A : Finset ι) (z : ∀ i, X i) (f : (∀ i, Y i) → ℝ) (x : ∀ i, X i) :
    productSectionAverage μ T A z (fun y => f (fun i => F i (y i))) x =
      productSectionAverage ν T A (fun i => F i (z i)) f (fun i => F i (x i)) := by
  simp only [productSectionAverage, productCoordinateMix_map]
  exact productMean_coordinate_transport μ ν F hF
    (fun y => f (productCoordinateMix T (productCoordinateMix A (fun i => F i (z i)) y)
      (fun i => F i (x i))))

theorem productWeight_coordinate_equiv (e : ∀ i, X i ≃ Y i)
    (hweight : ∀ i x, (ν i).weight (e i x) = (μ i).weight x) (x : ∀ i, X i) :
    (FiniteProbabilityWeights.pi ν).weight (fun i => e i (x i)) =
      (FiniteProbabilityWeights.pi μ).weight x := by
  exact Finset.prod_congr rfl (fun i _ => hweight i (x i))

theorem observedProductDensity_coordinate_equiv {Ω : Type*} [Fintype Ω]
    (e : ∀ i, X i ≃ Y i) (hweight : ∀ i x, (ν i).weight (e i x) = (μ i).weight x)
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (x : ∀ i, X i) :
    observedProductDensity ν p (fun z i => e i (F z i)) w (fun i => e i (x i)) =
      observedProductDensity μ p F w x := by
  unfold observedProductDensity finiteWeightDensity
  rw [productWeight_coordinate_equiv μ ν e hweight]
  congr 1
  exact p.fiberMean_equiv (Equiv.piCongrRight e) F w x

theorem observedProductDensity_coordinate_energy {Ω : Type*} [Fintype Ω]
    (e : ∀ i, X i ≃ Y i) (hweight : ∀ i x, (ν i).weight (e i x) = (μ i).weight x)
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (D : Finset (Finset ι)) :
    productANOVAEnergy μ D (observedProductDensity μ p F w) =
      productANOVAEnergy ν D (observedProductDensity ν p (fun z i => e i (F z i)) w) := by
  rw [← productANOVAEnergy_coordinate_transport μ ν (fun i => e i)
    (fun i => (μ i).mean_equiv (ν i) (e i) (hweight i))]
  congr 1
  funext x
  exact (observedProductDensity_coordinate_equiv μ ν e hweight p F w x).symm

theorem productMarginalsClose_coordinate_equiv_iff (e : ∀ i, X i ≃ Y i)
    (hweight : ∀ i x, (ν i).weight (e i x) = (μ i).weight x)
    (f : (∀ i, Y i) → ℝ) (η : ℝ) (r : ℕ) :
    ProductMarginalsClose ν f η r ↔ ProductMarginalsClose μ (fun x => f (fun i => e i (x i))) η r := by
  have hmean := fun i => (μ i).mean_equiv (ν i) (e i) (hweight i)
  constructor
  · intro h S hS x hx
    rw [productConditionalMean_coordinate_transport μ ν (fun i => e i) hmean]
    apply h S hS
    rw [productWeight_coordinate_equiv μ ν e hweight]
    exact hx
  · intro h S hS y hy
    let x : ∀ i, X i := fun i => (e i).symm (y i)
    have he : (fun i => e i (x i)) = y := by funext i; exact (e i).apply_symm_apply (y i)
    have hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0 := by
      rw [← productWeight_coordinate_equiv μ ν e hweight x, he]
      exact hy
    have hh := h S hS x hx
    rw [productConditionalMean_coordinate_transport μ ν (fun i => e i) hmean, he] at hh
    exact hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RegularCylinderDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.ProductCylinder

variable {Ω ι : Type*} {X : ι → Type*}

noncomputable def cut (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (z : Ω) : ℝ := by
  classical
  exact if c.Contains (F z) then w z else 0

noncomputable def erase (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (z : Ω) : ℝ := by
  classical
  exact if c.Contains (F z) then 0 else w z

theorem cut_add_erase (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (z : Ω) :
    c.cut F w z + c.erase F w z = w z := by
  unfold cut erase
  split_ifs <;> simp

theorem cut_nonneg (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (z : Ω) : 0 ≤ c.cut F w z := by
  unfold cut
  split_ifs <;> simp [hw]

theorem erase_nonneg (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (z : Ω) : 0 ≤ c.erase F w z := by
  unfold erase
  split_ifs <;> simp [hw]

theorem cut_le (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (z : Ω) : c.cut F w z ≤ w z := by
  unfold cut
  split_ifs <;> simp [hw]

theorem erase_le (c : ProductCylinder X) (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (z : Ω) : c.erase F w z ≤ w z := by
  unfold erase
  split_ifs <;> simp [hw]

variable [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

instance containsDecidable (c : ProductCylinder X) (x : ∀ i, X i) : Decidable (c.Contains x) := by
  unfold Contains
  infer_instance

theorem density_cut (c : ProductCylinder X) (μ : ∀ i, FiniteProbabilityWeights (X i))
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (x : ∀ i, X i) :
    observedProductDensity μ p F (c.cut F w) x =
      if c.Contains x then observedProductDensity μ p F w x else 0 := by
  classical
  by_cases hx : c.Contains x
  · rw [ite_eq_left hx]
    change p.fiberMean F x (c.cut F w) / _ = p.fiberMean F x w / _
    congr 1
    unfold FiniteProbabilityWeights.fiberMean
    congr 1
    funext z
    by_cases hz : F z = x
    · simp [cut, hz, hx]
    · simp [hz]
  · rw [ite_eq_right hx]
    have he : p.fiberMean F x (c.cut F w) = 0 := by
      calc
        _ = p.mean (fun _ => 0) := by
          unfold FiniteProbabilityWeights.fiberMean
          congr 1
          funext z
          by_cases hz : F z = x
          · simp [cut, hz, hx]
          · simp [hz]
        _ = 0 := p.mean_const 0
    change p.fiberMean F x (c.cut F w) / _ = 0
    rw [he, zero_div]

theorem density_erase (c : ProductCylinder X) (μ : ∀ i, FiniteProbabilityWeights (X i))
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) (x : ∀ i, X i) :
    observedProductDensity μ p F (c.erase F w) x =
      if c.Contains x then 0 else observedProductDensity μ p F w x := by
  classical
  have he : (fun z => c.cut F w z + c.erase F w z) = w := funext (c.cut_add_erase F w)
  have hs := observedProductDensity_add μ p F (c.cut F w) (c.erase F w) x
  rw [he, c.density_cut] at hs
  by_cases hx : c.Contains x
  · rw [ite_eq_left hx] at hs ⊢
    linarith
  · rw [ite_eq_right hx] at hs ⊢
    linarith

theorem mass_erase_self (c : ProductCylinder X) (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ) :
    c.mass μ base (observedProductDensity μ p F (c.erase F w)) = 0 := by
  have hc (y : ∀ i, X i) : c.Contains (productCoordinateMix c.1 (c.assignment base) y) := by
    intro i
    simpa only [productCoordinateMix, i.property, ite_true] using c.assignment_mem base i.val i.property
  change (FiniteProbabilityWeights.pi μ).mean
    (fun y => observedProductDensity μ p F (c.erase F w) (productCoordinateMix c.1 (c.assignment base) y)) = 0
  have he : (fun y => observedProductDensity μ p F (c.erase F w)
      (productCoordinateMix c.1 (c.assignment base) y)) = (fun _ => 0) := by
    funext y
    rw [c.density_erase, ite_eq_left (hc y)]
  rw [he, FiniteProbabilityWeights.mean_const]

omit [∀ i, DecidableEq (X i)] in
theorem mass_erase_le (c d : ProductCylinder X) (μ : ∀ i, FiniteProbabilityWeights (X i))
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) :
    d.mass μ base (observedProductDensity μ p F (c.erase F w)) ≤
      d.mass μ base (observedProductDensity μ p F w) :=
  mass_mono μ base (observedProductDensity_mono μ p F (c.erase_le F w hw)) d

end Erdos3.ProductCylinder

end

section

namespace Erdos3

inductive CylinderRemovalChain {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
    (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (K τ : ℝ) (j r : ℕ) :
    (Ω → ℝ) → (Ω → ℝ) → List (ProductCylinder X) → Prop where
  | nil (w : Ω → ℝ) : CylinderRemovalChain μ base p F K τ j r w w []
  | cons {w v : Ω → ℝ} {cs : List (ProductCylinder X)} (c : ProductCylinder X)
      (hsize : c.1.card ≤ j)
      (hmass : τ < c.mass μ base (observedProductDensity μ p F w))
      (hbounded : ProductBoundedMarginals μ
        (ProductCylinder.normalizedSection μ base (observedProductDensity μ p F w) c) K r)
      (rest : CylinderRemovalChain μ base p F K τ j r (c.erase F w) v cs) :
      CylinderRemovalChain μ base p F K τ j r w v (c :: cs)

end Erdos3

end

section

namespace Erdos3.ProductCylinder

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (c : ProductCylinder X) (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
  (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i) (w : Ω → ℝ)

theorem mass_cut_self : c.mass μ base (observedProductDensity μ p F (c.cut F w)) =
    c.mass μ base (observedProductDensity μ p F w) := by
  unfold mass productConditionalMean
  congr 1
  funext y
  rw [c.density_cut]
  apply ite_eq_left
  intro i
  simpa only [productCoordinateMix, i.property, ite_true] using c.assignment_mem base i.val i.property

theorem section_cut (x : ∀ i, X i) :
    productSectionAverage μ c.1 c.1 (c.assignment base) (observedProductDensity μ p F (c.cut F w)) x =
      productSectionAverage μ c.1 c.1 (c.assignment base) (observedProductDensity μ p F w) x := by
  unfold productSectionAverage
  congr 1
  funext y
  rw [c.density_cut]
  apply ite_eq_left
  intro i
  simpa only [productCoordinateMix, i.property, ite_true] using c.assignment_mem base i.val i.property

theorem normalizedSection_cut :
    normalizedSection μ base (observedProductDensity μ p F (c.cut F w)) c =
      normalizedSection μ base (observedProductDensity μ p F w) c := by
  funext x
  unfold normalizedSection
  rw [c.mass_cut_self μ base p F w, c.section_cut μ base p F w x]

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
 theorem normalized_cut_bounds (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1)
    {m : ℝ} (hm : 0 < m) (z : Ω) : 0 ≤ c.cut F w z / m ∧ c.cut F w z / m ≤ m⁻¹ := by
  constructor
  · exact div_nonneg (c.cut_nonneg F w hw0 z) hm.le
  · simpa only [one_div] using div_le_div_of_nonneg_right ((c.cut_le F w hw0 z).trans (hw1 z)) hm.le

end Erdos3.ProductCylinder

end

section

namespace Erdos3.ProductCylinder

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (base : ∀ i, X i)
  (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)

noncomputable def positiveCandidates (b : ℕ) (w : Ω → ℝ) : Finset (ProductCylinder X) := by
  classical
  exact (bounded (X := X) b).filter (fun c => 0 < c.mass μ base (observedProductDensity μ p F w))

theorem mem_positiveCandidates (b : ℕ) (w : Ω → ℝ) (c : ProductCylinder X) :
    c ∈ positiveCandidates μ base p F b w ↔
      c.1.card ≤ b ∧ 0 < c.mass μ base (observedProductDensity μ p F w) := by
  classical
  simp only [positiveCandidates, Finset.mem_filter, mem_bounded]

theorem positiveCandidates_card_le (b : ℕ) (w : Ω → ℝ) :
    (positiveCandidates μ base p F b w).card ≤ (bounded (X := X) b).card := by
  classical
  exact Finset.card_filter_le _ _

theorem positiveCandidates_erase_card_lt [∀ i, DecidableEq (X i)] (b : ℕ) (w : Ω → ℝ)
    (hw : ∀ z, 0 ≤ w z) (c : ProductCylinder X) (hc : c.1.card ≤ b)
    (hm : 0 < c.mass μ base (observedProductDensity μ p F w)) :
    (positiveCandidates μ base p F b (c.erase F w)).card <
      (positiveCandidates μ base p F b w).card := by
  classical
  have hsub : positiveCandidates μ base p F b (c.erase F w) ⊆
      (positiveCandidates μ base p F b w).erase c := by
    intro d hd
    obtain ⟨hdsize, hdmass⟩ := (mem_positiveCandidates μ base p F b (c.erase F w) d).mp hd
    apply Finset.mem_erase.mpr
    constructor
    · intro heq
      subst d
      rw [c.mass_erase_self] at hdmass
      exact (lt_irrefl 0) hdmass
    · exact (mem_positiveCandidates μ base p F b w d).mpr
        ⟨hdsize, hdmass.trans_le (c.mass_erase_le d μ base p F w hw)⟩
  have hcpos := (mem_positiveCandidates μ base p F b w c).mpr ⟨hc, hm⟩
  exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hcpos)

end Erdos3.ProductCylinder

end

section

namespace Erdos3

variable {Ω ι : Type*} {X : ι → Type*}

noncomputable def removedCylinderWeights (F : Ω → ∀ i, X i) :
    (Ω → ℝ) → List (ProductCylinder X) → List (Ω → ℝ)
  | _, [] => []
  | w, c :: cs => c.cut F w :: removedCylinderWeights F (c.erase F w) cs

theorem removedCylinderWeights_length (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (cs : List (ProductCylinder X)) : (removedCylinderWeights F w cs).length = cs.length := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih => simp only [removedCylinderWeights, List.length_cons, ih]

theorem removedCylinderWeights_zero (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (cs : List (ProductCylinder X)) {f : Ω → ℝ} (hf : f ∈ removedCylinderWeights F w cs)
    (z : Ω) (hz : w z = 0) : f z = 0 := by
  classical
  induction cs generalizing w with
  | nil => simp only [removedCylinderWeights, List.not_mem_nil] at hf
  | cons c cs ih =>
    change f ∈ c.cut F w :: removedCylinderWeights F (c.erase F w) cs at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · unfold ProductCylinder.cut
      split_ifs <;> simp [hz]
    · apply ih (c.erase F w) hf
      unfold ProductCylinder.erase
      split_ifs <;> simp [hz]

theorem removedCylinderWeights_pairwise (F : Ω → ∀ i, X i) (w : Ω → ℝ)
    (cs : List (ProductCylinder X)) :
    (removedCylinderWeights F w cs).Pairwise (fun f g => ∀ z, f z = 0 ∨ g z = 0) := by
  classical
  induction cs generalizing w with
  | nil => exact List.Pairwise.nil
  | cons c cs ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro f hf z
      by_cases hc : c.Contains (F z)
      · right
        apply removedCylinderWeights_zero F (c.erase F w) cs hf z
        simp [ProductCylinder.erase, hc]
      · left
        simp [ProductCylinder.cut, hc]
    · exact ih (c.erase F w)

end Erdos3

end

section

namespace Erdos3

open ProductCylinder

theorem exists_finite_cylinder_removal {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)
    (K τ η : ℝ) (j r : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hη : η ≤ 1)
    (hcut : 2 ≤ τ * K ^ (j + 1))
    (hbase : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (j + r))
    (w : Ω → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    ∃ (v : Ω → ℝ) (cs : List (ProductCylinder X)),
      CylinderRemovalChain μ base p F K τ j r w v cs ∧
      cs.length ≤ (ProductCylinder.bounded (X := X) (j + r)).card ∧ p.mean v ≤ τ ∧
      (∀ z, 0 ≤ v z ∧ v z ≤ 1) := by
  have aux : ∀ n : ℕ, ∀ w : Ω → ℝ, (∀ z, 0 ≤ w z) → (∀ z, w z ≤ 1) →
      (positiveCandidates μ base p F (j + r) w).card ≤ n →
      ∃ (v : Ω → ℝ) (cs : List (ProductCylinder X)),
        CylinderRemovalChain μ base p F K τ j r w v cs ∧ cs.length ≤ n ∧ p.mean v ≤ τ ∧
        (∀ z, 0 ≤ v z ∧ v z ≤ 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro w hw0 hw1 hn
      by_cases hs : p.mean w ≤ τ
      · exact ⟨w, [], .nil w, by simp, hs, fun z => ⟨hw0 z, hw1 z⟩⟩
      · have hm : τ < (FiniteProbabilityWeights.pi μ).mean (observedProductDensity μ p F w) := by
          rw [observedProductDensity_mean μ p F hμ w base]
          exact lt_of_not_ge hs
        have hcap : ∀ d : ProductCylinder X, d.1.card ≤ j + r →
            d.mass μ base (observedProductDensity μ p F w) ≤ 2 := by
          intro d hd
          have hb := observedProductDensity_marginal_le μ p F hμ w hw1 hbase d.1 hd (d.assignment base)
          change productConditionalMean μ d.1 (observedProductDensity μ p F w) (d.assignment base) ≤ 2
          linarith
        obtain ⟨c, hc, hmass, hregular⟩ := ProductCylinder.exists_regular hK hτ hm hcap hcut
        have hpos : 0 < c.mass μ base (observedProductDensity μ p F w) := hτ.trans_lt hmass
        have hsize : c.1.card ≤ j + r := by omega
        have hlt := positiveCandidates_erase_card_lt μ base p F (j + r) w hw0 c hsize hpos
        have hnext : (positiveCandidates μ base p F (j + r) (c.erase F w)).card < n := hlt.trans_le hn
        obtain ⟨v, cs, hchain, hcs, hv, hvbounds⟩ := ih _ hnext (c.erase F w)
          (c.erase_nonneg F w hw0) (fun z => (c.erase_le F w hw0 z).trans (hw1 z)) le_rfl
        refine ⟨v, c :: cs, .cons c hc hmass hregular hchain, ?_, hv, hvbounds⟩
        simp only [List.length_cons]
        omega
  exact aux _ w hw0 hw1 (positiveCandidates_card_le μ base p F (j + r) w)

end Erdos3

end

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
  {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
  {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}

theorem CylinderRemovalChain.decomposition (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (z : Ω) : w z = ((removedCylinderWeights F w cs).map (fun f => f z)).sum + v z := by
  induction hchain with
  | nil => simp only [removedCylinderWeights, List.map_nil, List.sum_nil, zero_add]
  | @cons w v cs c hsize hmass hbounded rest ih =>
    calc
      w z = c.cut F w z + c.erase F w z := (c.cut_add_erase F w z).symm
      _ = c.cut F w z + (((removedCylinderWeights F (c.erase F w) cs).map (fun f => f z)).sum + v z) := by rw [ih]
      _ = _ := by simp only [removedCylinderWeights, List.map_cons, List.sum_cons, add_assoc]

theorem CylinderRemovalChain.mem_mass_gt (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hw : ∀ z, 0 ≤ w z) {d : ProductCylinder X} (hd : d ∈ cs) :
    τ < d.mass μ base (observedProductDensity μ p F w) := by
  revert hw hd
  induction hchain with
  | nil => intro hw hd; simp only [List.not_mem_nil] at hd
  | @cons w v cs c hsize hmass hbounded rest ih =>
    intro hw hd
    rcases List.mem_cons.mp hd with hd | hd
    · subst d
      exact hmass
    · exact (ih (c.erase_nonneg F w hw) hd).trans_le (c.mass_erase_le d μ base p F w hw)

theorem CylinderRemovalChain.nodup [∀ i, DecidableEq (X i)]
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs)
    (hτ : 0 ≤ τ) (hw : ∀ z, 0 ≤ w z) : cs.Nodup := by
  revert hw
  induction hchain with
  | nil => intro _; exact List.nodup_nil
  | @cons w v cs c hsize hmass hbounded rest ih =>
    intro hw
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (c.erase_nonneg F w hw)⟩
    intro hc
    have hm := rest.mem_mass_gt (c.erase_nonneg F w hw) hc
    rw [c.mass_erase_self] at hm
    linarith

end Erdos3

end

section

namespace Erdos3

theorem CylinderRemovalChain.removed_size_mass {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
    {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
    {K τ : ℝ} {j r : ℕ} {w v : Ω → ℝ} {cs : List (ProductCylinder X)}
    (hchain : CylinderRemovalChain μ base p F K τ j r w v cs) :
    ∀ cf ∈ cs.zip (removedCylinderWeights F w cs), cf.1.1.card ≤ j ∧
      τ < cf.1.mass μ base (observedProductDensity μ p F cf.2) := by
  induction hchain with
  | nil =>
    intro cf hcf
    simp only [removedCylinderWeights, List.zip_nil_left, List.not_mem_nil] at hcf
  | @cons w v cs d hsize hmass hbounded rest ih =>
    intro cf hcf
    change cf ∈ (d, d.cut F w) :: cs.zip (removedCylinderWeights F (d.erase F w) cs) at hcf
    rcases List.mem_cons.mp hcf with hcf | hcf
    · subst cf
      exact ⟨hsize, by rwa [d.mass_cut_self μ base p F w]⟩
    · exact ih cf hcf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem removedCylinderWeights_bounds {Ω ι : Type*} {X : ι → Type*}
    (F : Ω → ∀ i, X i) (w : Ω → ℝ) (cs : List (ProductCylinder X))
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1)
    {f : Ω → ℝ} (hf : f ∈ removedCylinderWeights F w cs) (z : Ω) :
    0 ≤ f z ∧ f z ≤ 1 := by
  induction cs generalizing w with
  | nil => simp only [removedCylinderWeights, List.not_mem_nil] at hf
  | cons c cs ih =>
    change f ∈ c.cut F w :: removedCylinderWeights F (c.erase F w) cs at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨c.cut_nonneg F w hw0 z, (c.cut_le F w hw0 z).trans (hw1 z)⟩
    · exact ih (c.erase F w) (c.erase_nonneg F w hw0)
        (fun x => (c.erase_le F w hw0 x).trans (hw1 x)) hf

theorem exists_regular_cylinder_decomposition {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (hμ : ∀ i x, 0 < (μ i).weight x)
    (base : ∀ i, X i) (p : FiniteProbabilityWeights Ω) (F : Ω → ∀ i, X i)
    (K τ η : ℝ) (j r A : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hη : η ≤ 1)
    (hA : 1 ≤ A) (hX : ∀ i, Fintype.card (X i) ≤ A)
    (hcut : 2 ≤ τ * K ^ (j + 1))
    (hbase : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η (j + r))
    (w : Ω → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hw1 : ∀ z, w z ≤ 1) :
    ∃ (v : Ω → ℝ) (cs : List (ProductCylinder X)),
      CylinderRemovalChain μ base p F K τ j r w v cs ∧ cs.Nodup ∧
      cs.length ≤ (∑ k ∈ Finset.range (j + r + 1), (Fintype.card ι).choose k) * A ^ (j + r) ∧
      (removedCylinderWeights F w cs).Pairwise (fun f g => ∀ z, f z = 0 ∨ g z = 0) ∧
      (∀ z, w z = ((removedCylinderWeights F w cs).map (fun f => f z)).sum + v z) ∧
      (∀ f ∈ removedCylinderWeights F w cs, ∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      p.mean v ≤ τ ∧ (∀ z, 0 ≤ v z ∧ v z ≤ 1) := by
  obtain ⟨v, cs, hchain, hcount, hsmall, hv⟩ :=
    exists_finite_cylinder_removal μ hμ base p F K τ η j r hK hτ hη hcut hbase w hw0 hw1
  exact ⟨v, cs, hchain, hchain.nodup hτ hw0,
    hcount.trans (ProductCylinder.bounded_card_le (j + r) A hA hX),
    removedCylinderWeights_pairwise F w cs, hchain.decomposition,
    fun _ hf z => removedCylinderWeights_bounds F w cs hw0 hw1 hf z, hsmall, hv⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProductDensityRepresentative
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem lowDegreeCoordinateSets_zero (I : Type*) [Fintype I] [DecidableEq I] :
    lowDegreeCoordinateSets I 0 = {∅} := by
  simp [lowDegreeCoordinateSets]

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productConditionalMean_of_weighted_eq (f g : (∀ i, X i) → ℝ)
    (he : ∀ y, (FiniteProbabilityWeights.pi μ).weight y * f y =
      (FiniteProbabilityWeights.pi μ).weight y * g y)
    (S : Finset I) (x : ∀ i, X i) (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    productConditionalMean μ S f x = productConditionalMean μ S g x := by
  have hp : 0 < (FiniteProbabilityWeights.pi μ).weight x :=
    lt_of_le_of_ne ((FiniteProbabilityWeights.pi μ).nonneg x) (Ne.symm hx)
  apply mul_left_cancel₀ (ne_of_gt (productFiberMass_pos (FiniteProbabilityWeights.pi μ) S x hp))
  calc
    _ = productFiberMass (fun y => (FiniteProbabilityWeights.pi μ).weight y * f y) S x :=
      productConditionalMean_fiber_identity μ S f x
    _ = productFiberMass (fun y => (FiniteProbabilityWeights.pi μ).weight y * g y) S x := by
      congr 1
      funext y
      exact he y
    _ = _ := (productConditionalMean_fiber_identity μ S g x).symm

theorem productANOVA_of_weighted_eq (f g : (∀ i, X i) → ℝ)
    (he : ∀ y, (FiniteProbabilityWeights.pi μ).weight y * f y =
      (FiniteProbabilityWeights.pi μ).weight y * g y)
    (S : Finset I) (x : ∀ i, X i) (hx : (FiniteProbabilityWeights.pi μ).weight x ≠ 0) :
    productANOVA μ S f x = productANOVA μ S g x := by
  unfold productANOVA
  apply Finset.sum_congr rfl
  intro U _
  rw [productConditionalMean_of_weighted_eq μ f g he (S \ U) x hx]

theorem productANOVAEnergy_of_weighted_eq (f g : (∀ i, X i) → ℝ)
    (he : ∀ y, (FiniteProbabilityWeights.pi μ).weight y * f y =
      (FiniteProbabilityWeights.pi μ).weight y * g y) (D : Finset (Finset I)) :
    productANOVAEnergy μ D f = productANOVAEnergy μ D g := by
  unfold productANOVAEnergy
  apply Finset.sum_congr rfl
  intro S _
  unfold FiniteProbabilityWeights.mean
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  by_cases hx : (FiniteProbabilityWeights.pi μ).weight x = 0
  · rw [hx, zero_mul, zero_mul]
  · rw [productANOVA_of_weighted_eq μ f g he S x hx]

theorem productANOVA_empty (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productANOVA μ ∅ f x = (FiniteProbabilityWeights.pi μ).mean f := by
  simp [productANOVA, productConditionalMean_empty]

theorem productANOVAEnergy_zero (f : (∀ i, X i) → ℝ) :
    productANOVAEnergy μ (lowDegreeCoordinateSets I 0) f =
      ((FiniteProbabilityWeights.pi μ).mean f) ^ 2 := by
  rw [lowDegreeCoordinateSets_zero]
  simp only [productANOVAEnergy, Finset.sum_singleton, productANOVA_empty,
    FiniteProbabilityWeights.mean_const]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalOutputAxisReindex
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

def outputAxisReindexAddEquiv {A B : Type*} (e : A ≃ B)
    (H : Type*) [AddCommGroup H] : (A → H) ≃+ (B → H) where
  toFun x b := x (e.symm b)
  invFun y a := y (e a)
  left_inv x := by funext a; simp
  right_inv y := by funext b; simp
  map_add' _ _ := rfl

@[simp] theorem outputAxisReindexAddEquiv_apply {A B H : Type*} [AddCommGroup H]
    (e : A ≃ B) (x : A → H) (b : B) :
    outputAxisReindexAddEquiv e H x b = x (e.symm b) := rfl

theorem rationalOutputDensity_axis_reindex {Ω A B : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (p : FiniteProbabilityWeights Ω) (Y : Ω → A → ℤ)
    (N : ℕ) [NeZero N] (r : A → ZMod N) :
    rationalOutputDensity p Y N r =
      rationalOutputDensity p (fun ω b => Y ω (e.symm b)) N (fun b => r (e.symm b)) := by
  have hcard : Fintype.card (A → ZMod N) = Fintype.card (B → ZMod N) :=
    Fintype.card_congr (outputAxisReindexAddEquiv e (ZMod N)).toEquiv
  have heq (ω : Ω) :
      ((fun b : B => (Y ω (e.symm b) : ZMod N)) = fun b => r (e.symm b)) ↔
        ((fun a : A => (Y ω a : ZMod N)) = r) := by
    constructor
    · intro h
      funext a
      simpa only [Equiv.symm_apply_apply] using congrFun h (e a)
    · intro h
      exact congrArg (fun f : A → ZMod N => fun b => f (e.symm b)) h
  unfold rationalOutputDensity finiteImageMass
  simp only [hcard, heq]

theorem rationalInactiveForecast_axis_reindex {I Ω Z A B : Type*}
    [Fintype I] [Fintype Ω] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (inactive : FiniteProbabilityWeights I)
    (active : I → FiniteProbabilityWeights Ω) (gridPoint : I → Z)
    (Y : I → Ω → A → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (z : Z) (r : A → ZMod N) :
    rationalInactiveForecast inactive active gridPoint Y N gridVolume z r =
      rationalInactiveForecast inactive active gridPoint
        (fun i ω b => Y i ω (e.symm b)) N gridVolume z (fun b => r (e.symm b)) := by
  unfold rationalInactiveForecast
  apply congrArg (gridVolume * ·)
  apply congrArg (inactive.fiberMean gridPoint z)
  funext i
  exact rationalOutputDensity_axis_reindex e (active i) (Y i) N r

theorem outputAxisCharacterPullback_order {A B : Type*} (e : A ≃ B)
    (N : ℕ) (χ : AddChar (B → ZMod N) ℂ) :
    orderOf (characterPullback (outputAxisReindexAddEquiv e (ZMod N)).toAddMonoidHom χ) =
      orderOf χ :=
  characterPullback_order _ (outputAxisReindexAddEquiv e (ZMod N)).surjective χ

theorem finiteImageCharacteristic_axis_reindex {Ω A B : Type*} [Fintype Ω]
    (e : A ≃ B) (p : FiniteProbabilityWeights Ω) (Y : Ω → A → ℤ)
    (N : ℕ) (χ : AddChar (B → ZMod N) ℂ) :
    finiteImageCharacteristic p (fun ω b => (Y ω (e.symm b) : ZMod N)) χ =
      finiteImageCharacteristic p (fun ω a => (Y ω a : ZMod N))
        (characterPullback (outputAxisReindexAddEquiv e (ZMod N)).toAddMonoidHom χ) := rfl

theorem finiteImageCharacteristic_axis_reindex_bound {Ω A B : Type*} [Fintype Ω]
    (e : A ≃ B) (p : FiniteProbabilityWeights Ω) (Y : Ω → A → ℤ)
    (N : ℕ) {D P : ℝ}
    (hdecay : ∀ χ : AddChar (A → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun ω a => (Y ω a : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P)) :
    ∀ χ : AddChar (B → ZMod N) ℂ,
      ‖finiteImageCharacteristic p (fun ω b => (Y ω (e.symm b) : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P) := by
  intro χ
  rw [finiteImageCharacteristic_axis_reindex]
  simpa only [outputAxisCharacterPullback_order] using
    hdecay (characterPullback (outputAxisReindexAddEquiv e (ZMod N)).toAddMonoidHom χ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ObservedTruncationResidual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productConditionalMean_truncation_eq (D : Finset (Finset ι)) (S : Finset ι)
    (hDS : ∀ T ⊆ S, T ∈ D) (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ S (productANOVATruncation μ D f) x = productConditionalMean μ S f x := by
  have he : D.filter (fun T => T ⊆ S) = S.powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun hT => ⟨hDS T hT, hT⟩⟩
  change productConditionalMean μ S (fun y => ∑ T ∈ D, productANOVA μ T f y) x = _
  simp only [productConditionalMean_sum, productConditionalMean_ANOVA]
  rw [← Finset.sum_filter, he]
  exact productANOVA_reconstruct μ S f x

theorem productConditionalMean_lowDegreeTruncation (b : ℕ) (S : Finset ι) (hS : S.card ≤ b)
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    productConditionalMean μ S (productANOVATruncation μ (lowDegreeCoordinateSets ι b) f) x =
      productConditionalMean μ S f x :=
  productConditionalMean_truncation_eq μ _ S
    (fun T hT => (mem_lowDegreeCoordinateSets ι b T).mpr ((Finset.card_le_card hT).trans hS)) f x

theorem productTruncation_fiber_pairing (D : Finset (Finset ι)) (S : Finset ι)
    (hDS : ∀ T ⊆ S, T ∈ D) (f : (∀ i, X i) → ℝ) (base : ∀ i, X i) :
    (FiniteProbabilityWeights.pi μ).mean (fun x => f x * productFiberIndicator S base x) =
      (FiniteProbabilityWeights.pi μ).mean
        (fun x => productANOVATruncation μ D f x * productFiberIndicator S base x) := by
  have hf := productConditionalMean_selfadjoint μ S f (productFiberIndicator S base)
  have hp := productConditionalMean_selfadjoint μ S (productANOVATruncation μ D f) (productFiberIndicator S base)
  simp_rw [productConditionalMean_of_depends μ S (productFiberIndicator_depends S base)] at hf hp
  simp_rw [productConditionalMean_truncation_eq μ D S hDS f] at hp
  exact hf.trans hp.symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i) (hμ : ∀ i x, 0 < (μ i).weight x)
  (w : Ω → ℝ) (D : Finset (Finset ι))
  {b : ℕ} {eta C : ℝ} (heta : 0 ≤ eta) (hC : 0 ≤ C)
  (hcard : ∀ S ∈ D, S.card ≤ b)
  (hcap : ∀ S ∈ D, ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
    |productANOVA μ S (observedProductDensity μ p F w) x| ≤ C)
  (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) eta (2 * b))

include hμ heta hC hcard hcap hclose

theorem observed_truncation_square_error :
    |p.mean (fun z => (productANOVATruncation μ D (observedProductDensity μ p F w) (F z)) ^ 2) -
      productANOVAEnergy μ D (observedProductDensity μ p F w)| ≤ eta * (D.card : ℝ) ^ 2 * C ^ 2 := by
  have h := productFamily_square_comparison μ (observedProductDensity μ p F (fun _ => 1)) D
    (fun S => productANOVA μ S (observedProductDensity μ p F w)) heta hC hcard
    (fun S _ => productANOVA_depends μ S _) hcap hclose
  change |(FiniteProbabilityWeights.pi μ).mean (fun x => observedProductDensity μ p F (fun _ => 1) x *
      (productANOVATruncation μ D (observedProductDensity μ p F w) x) ^ 2) -
      (FiniteProbabilityWeights.pi μ).mean (fun x => (productANOVATruncation μ D (observedProductDensity μ p F w) x) ^ 2)| ≤ _ at h
  rw [observedProductDensity_test μ p F hμ, productANOVAEnergy_square] at h
  simpa only [one_mul] using h

theorem observed_truncation_residual_square :
    p.mean (fun z => (w z - productANOVATruncation μ D (observedProductDensity μ p F w) (F z)) ^ 2) ≤
      p.mean (fun z => w z ^ 2) + eta * (D.card : ℝ) ^ 2 * C ^ 2 := by
  let f := observedProductDensity μ p F w
  let P := productANOVATruncation μ D f
  let E := productANOVAEnergy μ D f
  have he := observed_truncation_square_error μ p F hμ w D heta hC hcard hcap hclose
  have hp := observedProductDensity_test μ p F hμ w P
  rw [← productANOVAEnergy_pairing] at hp
  have hid : p.mean (fun z => (w z - P (F z)) ^ 2) =
      p.mean (fun z => w z ^ 2) - 2 * E + p.mean (fun z => P (F z) ^ 2) := by
    calc
      _ = p.mean (fun z => w z ^ 2 - 2 * (w z * P (F z)) + P (F z) ^ 2) := by
        congr 1
        funext z
        ring
      _ = _ := by rw [p.mean_add, p.mean_sub, p.mean_const_mul, ← hp]
  change p.mean (fun z => (w z - P (F z)) ^ 2) ≤ _
  rw [hid]
  have hE : 0 ≤ E := productANOVAEnergy_nonneg μ D f
  have hupper := (abs_le.mp he).2
  change p.mean (fun z => P (F z) ^ 2) - E ≤ _ at hupper
  linarith

omit hC in
theorem observed_truncation_local_test_error (I : Finset ι) (hI : I.card ≤ b)
    (hDI : ∀ S ⊆ I, S ∈ D) (a : (∀ i, X i) → ℝ) (ha : ProductDependsOn I a) :
    |p.mean (fun z => (w z - productANOVATruncation μ D (observedProductDensity μ p F w) (F z)) * a (F z))| ≤
      eta * D.card * C * (FiniteProbabilityWeights.pi μ).mean (fun x => |a x|) := by
  let ref := FiniteProbabilityWeights.pi μ
  let f := observedProductDensity μ p F w
  let rho := observedProductDensity μ p F (fun _ => 1)
  let P := productANOVATruncation μ D f
  have hterm (S) (hS : S ∈ D) :
      |ref.mean (fun x => rho x * (productANOVA μ S f x * a x)) -
        ref.mean (fun x => productANOVA μ S f x * a x)| ≤ eta * C * ref.mean (fun x => |a x|) := by
    have ht := productMarginal_l1_test_error μ rho (fun x => productANOVA μ S f x * a x) (S ∪ I)
      ((productANOVA_depends μ S f).mul ha)
      (hclose (S ∪ I) ((Finset.card_union_le S I).trans (by have := hcard S hS; omega)))
    have hl : ref.mean (fun x => |productANOVA μ S f x * a x|) ≤ C * ref.mean (fun x => |a x|) := by
      rw [← ref.mean_const_mul]
      apply ref.mean_mono_on_support
      intro x hx
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hcap S hS x hx) (abs_nonneg _)
    exact ht.trans ((mul_le_mul_of_nonneg_left hl heta).trans_eq (by ring))
  have hsum : |ref.mean (fun x => rho x * (P x * a x)) - ref.mean (fun x => P x * a x)| ≤
      eta * D.card * C * ref.mean (fun x => |a x|) := by
    have hid : ref.mean (fun x => rho x * (P x * a x)) - ref.mean (fun x => P x * a x) =
        ∑ S ∈ D, (ref.mean (fun x => rho x * (productANOVA μ S f x * a x)) -
          ref.mean (fun x => productANOVA μ S f x * a x)) := by
      simp only [P, productANOVATruncation, Finset.sum_mul, Finset.mul_sum,
        FiniteProbabilityWeights.mean_sum, Finset.sum_sub_distrib]
    rw [hid]
    calc
      _ ≤ ∑ S ∈ D, |ref.mean (fun x => rho x * (productANOVA μ S f x * a x)) -
          ref.mean (fun x => productANOVA μ S f x * a x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ D, eta * C * ref.mean (fun x => |a x|) := Finset.sum_le_sum hterm
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have hcond := productConditionalMean_selfadjoint μ I f a
  have hcondP := productConditionalMean_selfadjoint μ I P a
  simp_rw [productConditionalMean_of_depends μ I ha] at hcond hcondP
  have hPeq : ∀ x, productConditionalMean μ I P x = productConditionalMean μ I f x :=
    productConditionalMean_truncation_eq μ D I hDI f
  simp_rw [hPeq] at hcondP
  have hcancel : p.mean (fun z => w z * a (F z)) = ref.mean (fun x => P x * a x) :=
    (observedProductDensity_test μ p F hμ w a).symm.trans (hcond.trans hcondP.symm)
  have hphysical := observedProductDensity_test μ p F hμ (fun _ => 1) (fun x => P x * a x)
  simp only [one_mul] at hphysical
  have hid : (fun z => (w z - P (F z)) * a (F z)) =
      (fun z => w z * a (F z) - P (F z) * a (F z)) := by funext z; ring
  change |p.mean (fun z => (w z - P (F z)) * a (F z))| ≤ _
  rw [hid, p.mean_sub, hcancel, ← hphysical, abs_sub_comm]
  exact hsum

omit hC in
theorem observed_truncation_atom_error (I : Finset ι) (hI : I.card ≤ b)
    (hDI : ∀ S ⊆ I, S ∈ D) (base : ∀ i, X i) :
    |p.mean (fun z => (w z - productANOVATruncation μ D (observedProductDensity μ p F w) (F z)) *
      productFiberIndicator I base (F z))| ≤
      eta * D.card * C * productFiberMass (FiniteProbabilityWeights.pi μ).weight I base := by
  have h := observed_truncation_local_test_error μ p F hμ w D heta hcard hcap hclose I hI hDI
    (productFiberIndicator I base) (productFiberIndicator_depends I base)
  have hind : (fun x => |productFiberIndicator I base x|) = productFiberIndicator I base := by
    funext x
    unfold productFiberIndicator
    split_ifs <;> norm_num
  rw [hind] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductMarginalSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productLaw_supported_of_singleton_marginals (w : (∀ i, X i) → ℝ)
    (hw : ∀ x, 0 ≤ w x) {η : ℝ}
    (he : ∀ i x,
      |productFiberMass w {i} x - productFiberMass (FiniteProbabilityWeights.pi μ).weight {i} x| ≤
        η * productFiberMass (FiniteProbabilityWeights.pi μ).weight {i} x) :
    ∀ x, (FiniteProbabilityWeights.pi μ).weight x = 0 → w x = 0 := by
  intro x hx
  change (∏ i, (μ i).weight (x i)) = 0 at hx
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
  have hbase : productFiberMass (FiniteProbabilityWeights.pi μ).weight {i} x = 0 := by
    unfold productFiberMass
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : ∀ j ∈ ({i} : Finset I), y j = x j
    · have hp : (FiniteProbabilityWeights.pi μ).weight y = 0 := by
        change (∏ j, (μ j).weight (y j)) = 0
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [hy i (Finset.mem_singleton_self i), hi]
      rw [hp, zero_mul]
    · simp only [productFiberIndicator, hy, ite_false, mul_zero]
  have h := he i x
  rw [hbase, sub_zero, mul_zero] at h
  exact le_antisymm ((weight_le_productFiberMass w hw {i} x).trans
    ((le_abs_self _).trans h)) (hw x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductFamilyMomentComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
  {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productFamily_moment_comparison (rho : (∀ i, X i) → ℝ)
    (S : J → Finset I) (u : J → (∀ i, X i) → ℝ) (b q : ℕ) {eta C : ℝ}
    (heta : 0 ≤ eta) (_hC : 0 ≤ C) (hcard : ∀ j, (S j).card ≤ b)
    (hdep : ∀ j, ProductDependsOn (S j) (u j))
    (hcap : ∀ j x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 → |u j x| ≤ C)
    (hclose : ∀ T : Finset I, T.card ≤ q * b → ∀ x,
      (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
        |productConditionalMean μ T rho x - 1| ≤ eta) :
    |(FiniteProbabilityWeights.pi μ).mean (fun x => rho x * (∑ j, u j x) ^ q) -
      (FiniteProbabilityWeights.pi μ).mean (fun x => (∑ j, u j x) ^ q)| ≤
        eta * (Fintype.card J : ℝ) ^ q * C ^ q := by
  classical
  have hterm (a : Fin q → J) :
      |(FiniteProbabilityWeights.pi μ).mean (fun x => rho x * ∏ j, u (a j) x) -
        (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ j, u (a j) x)| ≤ eta * C ^ q := by
    let T := Finset.univ.biUnion (fun j : Fin q => S (a j))
    have hT : T.card ≤ q * b := by
      calc
        T.card ≤ ∑ j : Fin q, (S (a j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin q, b := Finset.sum_le_sum (fun j _ => hcard (a j))
        _ = q * b := by simp
    apply productMarginal_test_error μ rho (fun x => ∏ j, u (a j) x) T heta ?_ (hclose T hT) ?_
    · apply ProductDependsOn.prod
      intro j _
      apply (hdep (a j)).mono
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩
    · intro x hx
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => abs_nonneg (u (a j) x)) (fun j _ => hcap (a j) x hx)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  simp_rw [Fintype.sum_pow, Finset.mul_sum, FiniteProbabilityWeights.mean_sum]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : Fin q → J,
        |(FiniteProbabilityWeights.pi μ).mean (fun x => rho x * ∏ j, u (a j) x) -
          (FiniteProbabilityWeights.pi μ).mean (fun x => ∏ j, u (a j) x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin q → J, eta * C ^ q := Finset.sum_le_sum (fun a _ => hterm a)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProductANOVAWeightedEnergy
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
  [∀ i, Fintype (X i)] (μ : ∀ i, FiniteProbabilityWeights (X i))

theorem productANOVA_weighted_energy_le_lp (rho F : (∀ i, X i) → ℝ)
    (hrho : ∀ x, 0 ≤ rho x) (D : Finset (Finset I))
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : 1 / p + 1 / q = 1) :
    productANOVAEnergy μ D (fun x => rho x * F x) ≤
      finiteWeightedLp (fun x => (FiniteProbabilityWeights.pi μ).weight x * rho x) p F *
        finiteWeightedLp (fun x => (FiniteProbabilityWeights.pi μ).weight x * rho x) q
          (productANOVATruncation μ D (fun x => rho x * F x)) := by
  let P := productANOVATruncation μ D (fun x => rho x * F x)
  rw [productANOVAEnergy_pairing]
  have he : (FiniteProbabilityWeights.pi μ).mean (fun x => (rho x * F x) * P x) =
      ∑ x, ((FiniteProbabilityWeights.pi μ).weight x * rho x) * (F x * P x) := by
    unfold FiniteProbabilityWeights.mean
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [he]
  exact (le_abs_self _).trans (finiteWeightedHolder_pair _
    (fun x => mul_nonneg ((FiniteProbabilityWeights.pi μ).nonneg x) (hrho x)) p q hp hq hpq F P)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformRestrictedMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem uniformFinset_restricted_mean {Ω : Type*} (S : Finset Ω) (hS : S.Nonempty)
    (P : Ω → Prop) [DecidablePred P] (f : Ω → ℝ) :
    (FiniteProbabilityWeights.uniformFinset S hS).mean (fun z => if P z.val then f z.val else 0) =
      ((S.filter P).card : ℝ) / S.card * (𝔼 z : S.filter P, f z.val) := by
  classical
  rw [FiniteProbabilityWeights.uniformFinset_mean S hS (fun z => if P z then f z else 0)]
  rw [Finset.expect_eq_sum_div_card]
  calc
    (∑ z ∈ S, if P z then f z else 0) / (S.card : ℝ) =
        (∑ z : S.filter P, f z.val) / (S.card : ℝ) := by
      rw [Finset.sum_coe_sort, Finset.sum_filter]
    _ = ((S.filter P).card : ℝ) / S.card * (𝔼 z : S.filter P, f z.val) := by
      have h := Fintype.card_mul_expect (fun z : S.filter P => f z.val)
      rw [Fintype.card_coe] at h
      rw [← h]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProductReferenceFiber
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem productFiberMass_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, FiniteProbabilityWeights (X i)) (S : Finset ι) (x : ∀ i, X i) :
    productFiberMass (FiniteProbabilityWeights.pi μ).weight S x = ∏ i ∈ S, (μ i).weight (x i) := by
  classical
  have hind : ∀ y : ∀ i, X i, productFiberIndicator S x y =
      ∏ i, (if i ∈ S then if y i = x i then (1 : ℝ) else 0 else 1) := by
    intro y
    unfold productFiberIndicator
    split_ifs with h
    · symm
      apply Finset.prod_eq_one
      intro i _
      by_cases hi : i ∈ S
      · simp only [hi, h i hi, ite_true]
      · simp only [hi, ite_false]
    · push Not at h
      obtain ⟨i, hi, heq⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [hi, heq, ite_true, ite_false]
  simp only [productFiberMass, hind, FiniteProbabilityWeights.pi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (y : X i) => (μ i).weight y *
    (if i ∈ S then if y = x i then (1 : ℝ) else 0 else 1))]
  have hsum : ∀ i, (∑ y : X i, (μ i).weight y * (if i ∈ S then if y = x i then 1 else 0 else 1)) =
      if i ∈ S then (μ i).weight (x i) else 1 := by
    intro i
    by_cases hi : i ∈ S
    · simp [hi]
    · simpa only [hi, ite_false, mul_one] using (μ i).total
  simp only [hsum]
  rw [Finset.prod_ite]
  simp

theorem productFiberMass_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (S : Finset ι) (x : ∀ i, X i) :
    productFiberMass (FiniteProbabilityWeights.pi (fun i => FiniteProbabilityWeights.uniform (X i))).weight S x =
      ∏ i ∈ S, (Fintype.card (X i) : ℝ)⁻¹ := by
  rw [productFiberMass_pi]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CylinderUniformMass
noncomputable section
namespace OAI

section

namespace Erdos3

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {μ : ∀ i, FiniteProbabilityWeights (X i)} {base : ∀ i, X i}
  {p : FiniteProbabilityWeights Ω} {F : Ω → ∀ i, X i}
  {K τ : ℝ} {j r : ℕ} {w rem : Ω → ℝ} {cs : List (ProductCylinder X)}

omit [∀ i, DecidableEq (X i)] in
theorem CylinderRemovalChain.size_le (hchain : CylinderRemovalChain μ base p F K τ j r w rem cs) :
    ∀ d ∈ cs, d.1.card ≤ j := by
  induction hchain with
  | nil => simp
  | @cons w rem cs d hsize hmass hbounded rest ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hsize
    · exact ih c hc

theorem CylinderRemovalChain.removed_mass_le_two
    (hchain : CylinderRemovalChain μ base p F K τ j r w rem cs)
    (hμ : ∀ i x, 0 < (μ i).weight x) (hw : ∀ z, 0 ≤ w z ∧ w z ≤ 1)
    {η : ℝ} (hη : η ≤ 1)
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) η j) :
    ∀ cf ∈ cs.zip (removedCylinderWeights F w cs),
      cf.1.mass μ base (observedProductDensity μ p F cf.2) ≤ 2 := by
  intro cf hcf
  have hf := removedCylinderWeights_bounds F w cs (fun z => (hw z).1) (fun z => (hw z).2)
    (List.of_mem_zip hcf).2
  have hb := observedProductDensity_marginal_le μ p F hμ cf.2 (fun z => (hf z).2)
    hclose cf.1.1 (hchain.removed_size_mass cf hcf).1 (cf.1.assignment base)
  change productConditionalMean μ cf.1.1 (observedProductDensity μ p F cf.2) (cf.1.assignment base) ≤ 2
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ObservedMarginalTesting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
  {X : ι → Type*} [∀ i, Fintype (X i)]
  (μ : ∀ i, FiniteProbabilityWeights (X i)) (p : FiniteProbabilityWeights Ω)
  (F : Ω → ∀ i, X i) (hμ : ∀ i x, 0 < (μ i).weight x)

include hμ

theorem observedProductDensity_test_error (S : Finset ι) (g : (∀ i, X i) → ℝ)
    {eta C : ℝ} (heta : 0 ≤ eta) (hg : ProductDependsOn S g)
    (hclose : ∀ x, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 →
      |productConditionalMean μ S (observedProductDensity μ p F (fun _ => 1)) x - 1| ≤ eta)
    (hcap : ∀ x, |g x| ≤ C) :
    |p.mean (fun z => g (F z)) - (FiniteProbabilityWeights.pi μ).mean g| ≤ eta * C := by
  have h := productMarginal_test_error μ (observedProductDensity μ p F (fun _ => 1))
    g S heta hg hclose (fun x _ => hcap x)
  rw [observedProductDensity_test μ p F hμ] at h
  simpa only [one_mul] using h

theorem observedProductDensity_family_test_error (D : Finset (Finset ι))
    (g : Finset ι → (∀ i, X i) → ℝ) {b : ℕ} {eta C : ℝ} (heta : 0 ≤ eta)
    (hcard : ∀ S ∈ D, S.card ≤ b) (hg : ∀ S ∈ D, ProductDependsOn S (g S))
    (hclose : ProductMarginalsClose μ (observedProductDensity μ p F (fun _ => 1)) eta b)
    (hcap : ∀ S ∈ D, ∀ x, |g S x| ≤ C) :
    |p.mean (fun z => ∑ S ∈ D, g S (F z)) -
      (FiniteProbabilityWeights.pi μ).mean (fun x => ∑ S ∈ D, g S x)| ≤
      eta * D.card * C := by
  simp only [FiniteProbabilityWeights.mean_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ S ∈ D, |p.mean (fun z => g S (F z)) - (FiniteProbabilityWeights.pi μ).mean (g S)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ D, eta * C := by
      apply Finset.sum_le_sum
      intro S hS
      exact observedProductDensity_test_error μ p F hμ S (g S) heta (hg S hS)
        (hclose S (hcard S hS)) (hcap S hS)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

