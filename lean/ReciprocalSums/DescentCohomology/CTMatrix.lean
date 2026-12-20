import ReciprocalSums.DescentCohomology.CTShift
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# An actual square residual presentation at precision nine

Use the matrix of multiplication by u on the strict jets of length nine
in *any* basis. The pencil uI minus this matrix has for its kernel
modulo u^9 exactly the given normalized strict jets, with a compatible
readout modulo u. In particular the test at nine does not rely on the
existence of a perfect complex or an abstract cohomology comparison.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower PowerSeries Filter Matrix
open scoped Classical Topology
variable {K : Type} [Field K] {m D : K} {P : Γ K → PS}
  {I : Set (Γ K)} {F : K →+* ℚ_[2]} {n : ℕ}
  {J : Type} [Fintype J] [DecidableEq J]

def digit (x : J → PS) (i : ℕ) : J → ZMod 2 := fun j => coeff i (x j)

variable (e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D P I F n)

def block : Matrix J J (ZMod 2) :=
  LinearMap.toMatrix' (e.symm.toLinearMap.comp (up.comp e.toLinearMap))

def pencil : Matrix J J PS :=
  (X:PS) • (1 : Matrix J J PS) - (block e).map PowerSeries.C

def track (x : J → PS) (i : ℕ) := e (digit x i)

theorem block_action (x : J → ZMod 2) :
    e (block e *ᵥ x) = forward (e x) := by
  rw [block,LinearMap.toMatrix'_mulVec]
  exact e.apply_symm_apply (up (e x))

theorem digit_block (x : J → PS) (i : ℕ) :
    digit ((block e).map PowerSeries.C *ᵥ x) i=block e *ᵥ digit x i := by
  funext j
  simp only [digit,mulVec_apply_eq_sum,Matrix.map_apply,map_sum,coeff_C_mul]

omit [Fintype J] [DecidableEq J] in
theorem arr_neg (x : J → ZMod 2) : e (-x)= -e x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←e.map_add,neg_add_cancel,e.map_zero]

omit [Fintype J] [DecidableEq J] in
theorem arr_sub (x y : J → ZMod 2) : e (x-y)=e x-e y := by
  rw [sub_eq_add_neg,e.map_add,arr_neg,sub_eq_add_neg]

theorem digit_zero (x : J → PS) :
    track e (pencil e *ᵥ x) 0= -forward (track e x 0) := by
  have h : digit (pencil e *ᵥ x) 0= - (block e *ᵥ digit x 0) := by
    rw [←digit_block e x 0,pencil,sub_mulVec,smul_mulVec,one_mulVec]
    funext i
    simp only [digit,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,coeff_zero_X_mul,zero_sub,
      Pi.neg_apply]
  rw [track,h,arr_neg,block_action,track]

theorem digit_next (x : J → PS) (j : ℕ) :
    track e (pencil e *ᵥ x) (j+1)= track e x j - forward (track e x (j+1)) := by
  have h : digit (pencil e *ᵥ x) (j+1) = digit x j - (block e *ᵥ digit x (j+1)) := by
    rw [←digit_block e x (j+1),pencil,sub_mulVec,smul_mulVec,one_mulVec]
    funext i
    simp only [digit,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,coeff_succ_X_mul]
  rw [track,h,arr_sub,block_action,track,track]

omit [Fintype J] [DecidableEq J] in
theorem digits_iff (x : J → PS) (d : ℕ) :
    (∀ i, X^d ∣ x i) ↔ ∀ j < d, track e x j=0 := by
  constructor
  · intro h j hj
    exact (congrArg e (show digit x j=0 from
      funext fun i => X_pow_dvd_iff.mp (h i) j hj)).trans e.map_zero
  intro h i
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  exact congrFun (e.injective ((h j hj).trans e.map_zero.symm)) i

theorem trajectory (x : J → PS) (d : ℕ) :
    (∀ i, X^(d+1) ∣ (pencil e *ᵥ x) i) ↔
      forward (track e x 0) = 0 ∧ ∀ j < d, forward (track e x (j+1))=track e x j := by
  rw [digits_iff e]
  constructor
  · intro h
    refine ⟨?_,fun j hj => ?_⟩
    · have hh := h 0 (by omega)
      rwa [digit_zero,neg_eq_zero] at hh
    have hh := h (j+1) (by omega)
    rw [digit_next,sub_eq_zero] at hh
    exact hh.symm
  rintro ⟨h₀,h⟩ (_|j) hj
  · rw [digit_zero,h₀,neg_zero]
  rw [digit_next,h _ (by omega),sub_self]

def readout (x : J → PS) : Terms m D :=
  (fun σ j => (track e x j).val σ n, 0)

theorem readout_cycle (x : J → PS) (hx : ∀ i, X^(n+1) ∣ (pencil e *ᵥ x) i) :
    readout e x ∈ cycles m D P I F n := by
  have hr := ((trajectory e x n).mp hx).2
  have h (σ : Γ K) : ∀ j ≤ n, (readout e x).1 σ j=(track e x n).val σ j :=
    coupled (track e x) hr σ
  have hv := (track e x n).property.1
  refine ⟨fun j hj => ⟨?_,?_⟩,?_,?_⟩
  · intro σ
    filter_upwards [(hv.1 j hj).1 σ] with τ hτ
    exact (h τ j hj).trans (hτ.trans (h σ j hj).symm)
  · intro σ τ
    rw [h (σ*τ) j hj,h σ j hj,turn_agree P σ (h τ) j hj]
    exact (hv.1 j hj).2 σ τ
  · exact fun τ hτ j hj => (h τ j hj).trans (hv.2.1 τ hτ j hj)
  exact fun σ j hj => (h (resGal F σ) j hj).trans (hv.2.2 σ j hj)

theorem reflect_one (x : J → PS) (hx : ∀ i, X ∣ (pencil e *ᵥ x) i)
    (hz : readout e x ∈ boundaries m D P 0) : ∀ i, X ∣ x i := by
  have ht : forward (track e x 0) = 0 := ((trajectory e x 0).mp (by simpa using hx)).1
  have hv : track e x 0 = 0 := by
    apply first_kernel ht
    intro σ
    have hh : (track e x 0).val σ n=boundary P 0 σ 0 := hz σ 0 (le_refl _)
    rwa [boundary,turn_zero,Pi.zero_apply,sub_zero] at hh
  intro i
  rw [X_dvd_iff,←coeff_zero_eq_constantCoeff_apply]
  exact congrFun (e.injective (hv.trans e.map_zero.symm)) i

theorem reads (b : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D P I F 8) :
    Nine.Reads m D P I F (pencil b) :=
  ⟨readout b,readout_cycle b,reflect_one b⟩

/-- Conversely every honest jet gives a kernel vector. -/
def pack (v : Jet m D P I F n) : J → PS :=
  fun i => PowerSeries.mk (fun j => e.symm ((up^(n-j)) v) i)

omit [Fintype J] [DecidableEq J] in
theorem track_pack (v : Jet m D P I F n) (j : ℕ) :
    track e (pack e v) j=(up^(n-j)) v := by
  have hd : digit (pack e v) j = e.symm ((up^(n-j)) v) :=
    funext (fun _ => coeff_mk _ _)
  rw [track,hd,LinearEquiv.apply_symm_apply]

theorem pack_kernel (v : Jet m D P I F n) :
    (∀ i, X^(n+1) ∣ (pencil e *ᵥ pack e v) i) ∧
    track e (pack e v) n = v := by
  refine ⟨(trajectory e _ _).mpr ⟨?_,?_⟩,?_⟩
  · rw [track_pack,Nat.sub_zero]
    change up ((up^n) v) = 0
    rw [←mul_apply_eq_comp up,←pow_succ']
    apply Subtype.ext
    funext σ i
    by_cases hi : i≤n
    · change ((up^(n+1)) v).val σ i=0
      rw [up_pow _ _ _ _ hi,ite_eq_right (by omega : ¬n+1 ≤ i)]
    exact ((up^(n+1)) v).property.2 σ i (by omega)
  · intro j hj
    rw [track_pack,track_pack,show n-j=n-(j+1)+1 by omega,pow_succ',mul_apply_eq_comp]
    rfl
  simp [track_pack]

theorem kernel_iff (x y : J → PS)
    (hx : ∀ i, X^(n+1) ∣ (pencil e *ᵥ x) i)
    (hy : ∀ i, X^(n+1) ∣ (pencil e *ᵥ y) i) :
    track e x n = track e y n ↔ ∀ i, X^(n+1) ∣ (x i - y i) := by
  have hw (a : J → PS) (ha : ∀ i, X^(n+1) ∣ (pencil e *ᵥ a) i) (j : ℕ) (hj : j≤n) :
      track e a (n-j)=(up^j) (track e a n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,←ih (by omega)]
      have hh := ((trajectory e a n).mp ha).2 (n-(j+1)) (by omega)
      rw [show n-(j+1)+1=n-j by omega] at hh
      exact hh.symm
  constructor
  · intro h i
    refine X_pow_dvd_iff.mpr fun j hj => ?_
    have ht := (hw x hx (n-j) (by omega)).trans
      ((congrArg (fun u => (up^(n-j)) u) h).trans (hw y hy (n-j) (by omega)).symm)
    rw [Nat.sub_sub_self (by omega : j≤n)] at ht
    rw [map_sub,sub_eq_zero]
    exact congrFun (e.injective ht) i
  intro h
  apply congrArg e
  funext i
  exact sub_eq_zero.mp ((map_sub (coeff n) _ _).symm.trans
    (X_pow_dvd_iff.mp (h i) n (Nat.lt_succ_self _)))

end ReciprocalSums.DescentCohomology.Wires
