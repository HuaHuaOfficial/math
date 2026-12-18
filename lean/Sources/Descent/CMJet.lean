import ReceiverCMRigid
import Mathlib.Algebra.MvPolynomial.Rename

/-! RR19b. Common word chart for the actual odd deletions, both at
the formal cusp and on the marked CM disk. The polynomial calculation
counts each word with its actual substitution order. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace DotsCurve.Center.Receiver.CM.QSeries.Jet
open Tate IsUltrametricDist MvPolynomial
open scoped Classical
local notation "P₂" => PowerSeries (ZMod 2)
local notation "K₂" => ℂ_[2]

abbrev Word := List ℕ
abbrev FormRing := MvPolynomial Word ℤ_[2]
abbrev Degrees := Word →₀ ℕ

def wt (d : Degrees) : ℕ := ∑ w ∈ d.support, d w * w.prod

def Separated (P : FormRing) : Prop :=
  Function.Injective (fun d : P.support => wt d.val) ∧
    ∀ d ∈ P.support, ∀ w ∈ d.support, w.prod ≠ 0

def cusp : FormRing →+* P₂ := eval₂Hom reduceCoeff (fun w => col w.prod)

theorem evaluate {R : Type} [CommRing R] (f : ℤ_[2] →+* R) (F : Word → R) (P : FormRing) :
    eval₂Hom f F P = ∑ d : P.support, f (P.coeff d.val) *
      ∏ w ∈ d.val.support, F w ^ d.val w := by
  rw [coe_eval₂Hom,eval₂_eq]
  exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

theorem int_prod {F : Word → K₂} (hb : ∀ w, ‖F w‖ ≤ 1) (d : Degrees) :
    ‖∏ w ∈ d.support, F w ^ d w‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hb w)

theorem separate (P : FormRing) (hs : Separated P) (hz : cusp P = 0)
    (F : Word → K₂) (hb : ∀ w, ‖F w‖ ≤ 1) :
    ‖eval₂Hom incl F P‖ ≤ 1/2 := by
  rw [cusp,evaluate] at hz
  rw [evaluate]
  refine detect (Q := fun d : P.support =>
      ∏ w ∈ d.val.support, col w.prod ^ d.val w)
    hs.1 ?_ (fun d => P.coeff d.val) hz _ (fun d => int_prod hb d.val)
  intro d
  rw [PowerSeries.order_prod,wt,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro w hw
  rw [PowerSeries.order_pow,ord_col (hs.2 _ d.property _ hw),nsmul_eq_mul,Nat.cast_mul]

/-- For r odd, P_r(V_r) on the Eisenstein row reduces to 1+V_r².
The same nested words are used on both sides, without commuting shifts. -/
def tree : List ℕ → FormRing
  | [] => MvPolynomial.X []
  | r::rs => tree rs + rename (fun w => r::r::w) (tree rs)

theorem col_append {r : ℕ} (hr : r ≠ 0) (w : Word) :
    col (r::r::w).prod = PowerSeries.expand (r^2) (pow_ne_zero 2 hr) (col w.prod) := by
  rw [List.prod_cons,List.prod_cons,←mul_assoc,←sq]
  by_cases h : w.prod = 0
  · simp [h,col]
  rw [col,dite_eq_left (mul_ne_zero (pow_ne_zero 2 hr) h),PowerSeries.expand_mul,
    col,dite_eq_left h]

theorem cusp_move {r : ℕ} (hr : r ≠ 0) (P : FormRing) :
    cusp (rename (fun w => r::r::w) P) =
      PowerSeries.expand (r^2) (pow_ne_zero 2 hr) (cusp P) := by
  induction P using MvPolynomial.induction_on with
  | C z => simp [cusp,reduceCoeff,PowerSeries.expand_C]
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ,map_add,map_add]
  | mul_X P w hP =>
    rw [map_mul,map_mul,hP,map_mul,map_mul]
    rw [rename_X,cusp,eval₂Hom_X',eval₂Hom_X']
    exact congrArg (_ * ·) (col_append hr w)

theorem cusp_tree (rs : List ℕ) (hp : ∀ r ∈ rs, r.Prime ∧ Odd r) :
    cusp (tree rs) = rs.foldr eject reducedJ := by
  induction rs with
  | nil =>
    rw [tree,cusp,eval₂Hom_X',List.prod_nil,col,dite_eq_left one_ne_zero,
      PowerSeries.expand_one_apply,List.foldr_nil]
  | cons r rs ih =>
    obtain ⟨hr,ho⟩ := hp r List.mem_cons_self
    rw [tree,map_add,cusp_move hr.ne_zero,ih (fun p h => hp _ (List.mem_cons_of_mem _ h)),
      List.foldr_cons,eject_at hr ho]

theorem full (N : ℕ) : cusp (tree (tame N).toList) = deprived N :=
  cusp_tree _ (fun _ h =>
    ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2).1,
      tame_odd (Finset.mem_toList.mp h)⟩)

variable {A : Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)] {n : ℕ}
    (τ : ℕ → Disk A n ≃ Disk A n) (F : Disk A n → K₂)

def walk (d : Disk A n) : Word → K₂
  | [] => F d
  | r::rs => walk ((τ r).symm d) rs

def onDisk (d : Disk A n) : FormRing →+* K₂ := eval₂Hom incl (walk τ F d)

omit [Fintype (ClassGroup A)] in
theorem walk_bdd (hb : ∀ d, ‖F d‖ ≤ 1) (d : Disk A n) (w : Word) :
    ‖walk τ F d w‖ ≤ 1 := by
  induction w generalizing d with
  | nil => exact hb d
  | cons r rs ih => rw [walk]; exact ih _

omit [Fintype (ClassGroup A)] in
theorem disk_move (r : ℕ) (d : Disk A n) (P : FormRing) :
    onDisk τ F d (rename (fun w => r::r::w) P) =
      onDisk τ F ((τ r).symm ((τ r).symm d)) P := by
  rw [onDisk,eval₂Hom_rename]
  have h : (walk τ F d) ∘ (fun w => r::r::w) =
      walk τ F ((τ r).symm ((τ r).symm d)) := by
    funext w
    simp only [Function.comp_apply,walk]
  rw [h,onDisk]

theorem disk_bdd (hb : ∀ d, ‖F d‖ ≤ 1) (d : Disk A n) (P : FormRing) :
    ‖onDisk τ F d P‖ ≤ 1 := by
  rw [onDisk,evaluate]
  apply Half.ultra _ _ zero_le_one
  intro e _
  rw [norm_mul,incl_norm]
  exact (mul_le_of_le_one_right (norm_nonneg _) (int_prod (walk_bdd τ F hb d) _)).trans
    (PadicInt.norm_le_one _)

theorem disk_tree (hb : ∀ d, ‖F d‖ ≤ 1)
    (rs : List ℕ) (hp : ∀ r ∈ rs, Odd r) (d : Disk A n) :
    ‖onDisk τ F d (tree rs) - sieve τ (eisA K₂) (eisB K₂) F rs d‖ ≤ 1/2 := by
  induction rs generalizing d with
  | nil =>
    rw [tree,onDisk,eval₂Hom_X',walk,sieve,List.foldr_nil,sub_self,norm_zero]
    norm_num
  | cons r rs ih =>
    have hi := ih (fun p h => hp _ (List.mem_cons_of_mem _ h))
    let A₀ := fun i => onDisk τ F i (tree rs)
    let B₀ := sieve τ (eisA K₂) (eisB K₂) F rs
    have hv (i : Disk A n) : ‖B₀ i‖ ≤ 1 := by
      rw [←sub_sub_cancel (A₀ i) (B₀ i)]
      exact sub_norm_le (disk_bdd τ F hb _ _) ((hi i).trans (by norm_num))
    obtain ⟨ha,hb'⟩ := odd_terms (hp r List.mem_cons_self)
    have hx : ‖1-eisB K₂ r‖ ≤ 1/2 := by
      have hn : r ≠ 0 := by intro h; have ht := hp r List.mem_cons_self; simp [h] at ht
      have hn' : (r:K₂) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [show 1-eisB K₂ r=eisA K₂ r-2*eisB K₂ r by unfold eisA eisB; field_simp; ring]
      apply sub_norm_le ha
      rw [norm_mul,two_norm,hb',mul_one]
    let i := (τ r).symm d
    let j := (τ r).symm i
    rw [tree,map_add,disk_move]
    change ‖A₀ d+A₀ j - (B₀ d-eisA K₂ r * B₀ i + eisB K₂ r*B₀ j)‖ ≤ 1/2
    rw [show A₀ d+A₀ j - (B₀ d-eisA K₂ r * B₀ i + eisB K₂ r*B₀ j) =
          (A₀ d-B₀ d)+(A₀ j-B₀ j)+eisA K₂ r*B₀ i+(1-eisB K₂ r)*B₀ j by ring]
    refine add_norm_le (add_norm_le (add_norm_le (hi d) (hi j)) ?_) ?_
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hv i)).trans ha
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv j)).trans hx

#print axioms separate
#print axioms cusp_move
#print axioms full
#print axioms disk_bdd
#print axioms disk_tree
end DotsCurve.Center.Receiver.CM.QSeries.Jet