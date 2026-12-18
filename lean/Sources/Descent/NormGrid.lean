import ReceiverTraceKernel
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! RR23a. A square coefficient array for a genuine two-variable relation.
All four corners of the array are allowed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Center.Receiver.CM.QSeries.Sheet
open Polynomial Polynomial.Bivariate
open scoped Classical
variable {R : Type} [CommRing R] {d : ℕ}
abbrev Grid (d : ℕ) (R : Type) := Fin (d+1) → Fin (d+1) → R

def row (a : Fin (d+1) → R) : R[X] := ∑ i, C (a i)*X^i.val
def sheet (a : Grid d R) : Polynomial (R[X]) := ∑ j, C (row (a j))*X^j.val

def grid (d : ℕ) (H : Polynomial (R[X])) : Grid d R :=
  fun j i => (H.coeff j.val).coeff i.val

theorem row_deg (a : Fin (d+1) → R) : (row a).natDegree≤d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt))

theorem sheet_deg (a : Grid d R) : (sheet a).natDegree≤d :=
  row_deg (fun j => row (a j))

theorem sheet_lat (a : Grid d R) : (swap (sheet a)).natDegree≤d := by
  simp only [sheet,map_sum,map_mul,map_pow,swap_Y,swap_C]
  simp only [← C_pow]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_mul_C_le _ _).trans (natDegree_map_le.trans (row_deg (a j)))

theorem transpose (H : Polynomial (R[X])) (i j : ℕ) :
    ((swap H).coeff i).coeff j = (H.coeff j).coeff i := by
  induction H using Polynomial.induction_on' with
  | add u v hu hv => rw [map_add,coeff_add,coeff_add,coeff_add,coeff_add,hu,hv]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,swap_Y,swap_C,← C_pow,
      coeff_mul_C,coeff_map,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem row_coeff (a : Fin (d+1) → R) (j : Fin (d+1)) : (row a).coeff j.val=a j := by
  rw [row,finsetSum_coeff,Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro i _ hi
    rw [coeff_C_mul_X_pow,ite_eq_right (fun h => hi (Fin.ext h.symm))]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem grid_sheet (a : Grid d R) : grid d (sheet a) = a := by
  funext j i
  change ((row (fun j => row (a j))).coeff j.val).coeff i.val=_
  rw [row_coeff,row_coeff]

theorem reconstruct (P : R[X]) (hp : P.natDegree≤d) :
    row (d:=d) (fun i => P.coeff i.val) = P := by
  exact (Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i)*X^i) (d+1)).trans
    (P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

theorem sheet_grid {H : Polynomial (R[X])} (hu : H.natDegree≤d) (hv : (swap H).natDegree≤d) :
    sheet (grid d H)=H := by
  have he (j : Fin (d+1)) : (H.coeff j.val).natDegree≤d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [←transpose,coeff_eq_zero_of_natDegree_lt (hv.trans_lt hi),coeff_zero]
  unfold sheet grid
  simp_rw [fun j => reconstruct _ (he j)]
  exact reconstruct H hu

theorem evalRow {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (x : B) (a : Fin (d+1) → A) :
    eval₂RingHom φ x (row a)=∑ i, φ (a i)*x^i.val := by
  rw [row,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_mul,map_pow,show eval₂RingHom φ x X=x from eval₂_X _ _,
      show eval₂RingHom φ x (C (a i))=φ (a i) from eval₂_C _ _]

theorem assemble {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* B) (x y : B) (a : Grid d A) :
    (eval₂RingHom (eval₂RingHom φ x) y) (sheet a) =
    ∑ j, ∑ i, φ (a j i)*(x^i.val*y^j.val) := by
  change eval₂RingHom (eval₂RingHom φ x) y (row (fun j => row (a j))) = _
  simp only [evalRow,Finset.sum_mul,mul_assoc]

#print axioms sheet_grid
#print axioms grid_sheet
#print axioms assemble
end DotsCurve.Center.Receiver.CM.QSeries.Sheet
end

/-! RR23b. Rationalize and take a primitive integral relation at once,
without assuming any coefficient of the analytic construction is rational. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace DotsCurve.Center.Receiver.CM.QSeries.Sheet
open Polynomial
open scoped Classical
local notation "IS" => PowerSeries ℤ
variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S]

def layer (x y : IS) (a : Grid d R) : Prop :=
  ∀ n : ℕ, ∑ j : Fin (d+1), ∑ i : Fin (d+1), ((PowerSeries.coeff n (x^i.val*y^j.val):ℤ):R)*a j i = 0

def layers (x y : IS) (a : Grid d R) := layer x y a ∧ layer y x a

theorem layer_equiv (x y : IS) (a : Grid d R) :
    layer x y a ↔ eval₂RingHom
      (eval₂RingHom PowerSeries.C (PowerSeries.map (algebraMap ℤ R) x))
      (PowerSeries.map (algebraMap ℤ R) y) (sheet a) = 0 := by
  rw [assemble, PowerSeries.ext_iff]
  have he (i j : ℕ) : PowerSeries.map (algebraMap ℤ R) x ^ i *
      PowerSeries.map (algebraMap ℤ R) y ^ j =
      PowerSeries.map (algebraMap ℤ R) (x^i*y^j) := by rw [map_mul,map_pow,map_pow]
  simp only [layer,map_sum,he,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,map_zero]
  have hv (z : ℤ) : algebraMap ℤ R z = (z:R) := by simp
  simp only [hv,mul_comm]

theorem morph {x y : IS} {a : Grid d R} (h : layer x y a)
    (f : R →+* S) : layer x y (fun j i => f (a j i)) := by
  intro n
  simpa only [map_sum,map_mul,map_intCast,map_zero] using congrArg f (h n)

theorem linear {x y : IS} {a : Grid d ℂ} (h : layer x y a)
    (f : Module.Dual ℚ ℂ) : layer x y (fun j i => f (a j i)) := by
  intro n
  have he := congrArg f (h n)
  simp only [map_sum,map_zero] at he
  rw [← he]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [←zsmul_eq_mul,←zsmul_eq_mul,map_zsmul]

theorem clear (a : Grid d ℚ) :
    ∃ (b : Grid d ℤ) (t : ℕ), t≠0 ∧ ∀ j i, (b j i:ℚ)=t*a j i := by
  let t := ∏ j, ∏ i, (a j i).den
  have hn : t≠0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (a j i).den_ne_zero
  have hv (j i : Fin (d+1)) : (a j i).den ∣ t :=
    (Finset.dvd_prod_of_mem (fun l => (a j l).den) (Finset.mem_univ i)).trans
      (Finset.dvd_prod_of_mem (fun l => ∏ k, (a l k).den) (Finset.mem_univ j))
  choose c hc using hv
  refine ⟨fun j i => (a j i).num*c j i,t,hn,fun j i => ?_⟩
  rw [hc j i]
  push_cast
  have hu := Rat.num_div_den (a j i)
  have hn' : (↑(a j i).den:ℚ) ≠ 0 := by exact_mod_cast (a j i).den_ne_zero
  rw [(div_eq_iff hn').mp hu]
  ring

theorem clear_layer {x y : IS} {a : Grid d ℚ} (h : layer x y a)
    {b : Grid d ℤ} {t : ℕ} (he : ∀ j i, (b j i:ℚ)=t*a j i) :
    layer x y b := by
  intro n
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←mul_zero (t:ℚ),←h n]
  simp only [Finset.mul_sum,he,mul_left_comm]

theorem halve {x y : IS} {a b : Grid d ℤ} (h : layer x y a) (he : ∀ j i, a j i=2*b j i) :
    layer x y b := by
  intro n
  apply mul_left_cancel₀ (show (2:ℤ)≠0 from by decide)
  rw [mul_zero,←h n]
  simp only [Finset.mul_sum,he,mul_left_comm]

theorem primitive {x y : IS} {a : Grid d ℂ} (h : layers x y a)
    {j i : Fin (d+1)} (hji : a j i ≠ 0) :
    ∃ b : Grid d ℤ, layers x y b ∧ ∃ l k, (b l k:ZMod 2)≠0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hji
  let p : Grid d ℚ := fun l k => f (a l k)
  have hp : layers x y p := ⟨linear h.1 f,linear h.2 f⟩
  obtain ⟨b,t,ht,he⟩ := clear p
  have hb : layers x y b := ⟨clear_layer hp.1 he,clear_layer hp.2 he⟩
  have hb0 : b j i ≠ 0 := by
    intro hz
    have hh := he j i
    rw [hz,Int.cast_zero,show p j i=1 from hf,mul_one] at hh
    exact ht (Nat.cast_eq_zero.mp hh.symm)
  let L (n : ℕ) := ∃ c : Grid d ℤ, layers x y c ∧ c j i≠0 ∧ (c j i).natAbs=n
  have hL : ∃ n, L n := ⟨_,b,hb,hb0,rfl⟩
  obtain ⟨c,hc,hc0,hc'⟩ := Nat.find_spec hL
  refine ⟨c,hc,?_⟩
  by_contra! hv
  have hm (l k : Fin (d+1)) : 2 ∣ c l k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (hv l k)
  choose u hu using hm
  have hn : u j i≠0 := fun h0 => hc0 (by rw [hu,h0,mul_zero])
  have hmin := Nat.find_min' hL (show L (u j i).natAbs from
    ⟨u,⟨halve hc.1 hu,halve hc.2 hu⟩,hn,rfl⟩)
  rw [←hc',hu,Int.natAbs_mul] at hmin
  have hh := Int.natAbs_pos.mpr hn
  norm_num at hmin
  omega

#print axioms layer_equiv
#print axioms primitive
end DotsCurve.Center.Receiver.CM.QSeries.Sheet