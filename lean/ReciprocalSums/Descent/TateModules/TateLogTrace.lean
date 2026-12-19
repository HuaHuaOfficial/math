import ReciprocalSums.Descent.TateModules.TateLog
import ReciprocalSums.Descent.TateModules.TateVerticalUnits

/-! Comparison with the integral definition over ℤ₂ and total mass.
The sum rule has the actual sign and the factor −1/48. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic ReciprocalSums.QuadraticOrders
open Filter Topology
local notation "K₂" => ℂ_[2]

theorem near_one : Near 1 := by unfold Near;norm_num

theorem log_one : log48 1=0 := by
  have h := logmul near_one near_one
  rw [one_mul] at h
  apply add_left_cancel (a := log48 1)
  simpa using h.symm

theorem cancel_log (x y : K₂) (h : x*y=1) : log48 x+log48 y=0 := by
  by_cases hx : Near x
  · have hy : Near y := by
      rw [eq_inv_of_mul_eq_one_right h];exact near_inv hx
    rw [← logmul hx hy,h,log_one]
  have hy : ¬Near y := by
    intro hy
    apply hx
    rw [eq_inv_of_mul_eq_one_left h];exact near_inv hy
  rw [log48,log48,ite_eq_right hx,ite_eq_right hy,add_zero]

theorem log_prod {ι : Type} (s : Finset ι) (g : ι → K₂) (hg : ∀ j, Near (g j)) :
    Near (∏ j ∈ s, g j) ∧ log48 (∏ j ∈ s, g j) = ∑ j ∈ s, log48 (g j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty];exact ⟨near_one,log_one⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact ⟨(hg a).mul ih.1,by rw [logmul (hg a) ih.1,ih.2]⟩

theorem log_comp {x L : ℤ_[2]} (h : Dyadic.Log48 x L) :
    log48 (incl x) = incl L := by
  have hn : Near (incl x) := by
    obtain ⟨u,hu⟩ := h 0
    simp only [pow_zero,pow_one,mul_one,one_mul] at hu
    unfold Near
    rw [hu,map_add,map_one,map_mul,map_ofNat,add_sub_cancel_left,norm_mul,n48,incl_norm]
    exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one _)
  apply tendsto_nhds_unique hn.limit
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num))
  obtain ⟨u,hu⟩ := h n
  have hi : slope (incl x) n-incl L=2^n*incl u := by
    rw [slope,←map_pow,hu]
    simp only [map_add,map_mul,map_pow,map_one,map_ofNat]
    field_simp
    ring
  rw [hi,norm_mul,norm_pow,two_norm,incl_norm]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

def eisLog (σ : ℂ →+* K₂) (x : ℂ) := -log48 (σ x)

theorem eisLog_cancel (σ : ℂ →+* K₂) (x y : ℂ) (h : x*y=1) :
    eisLog σ x+eisLog σ y=0 := by
  rw [eisLog,eisLog,← neg_add,cancel_log _ _ (by rw [←map_mul,h,map_one]),neg_zero]

variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N q : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f)
    {σ : ℂ →+* K₂} (hσ : ∀ a, σ (o.i a) = incl (S.e a))
variable [Ring.HasFiniteQuotients A] [Fact p.Prime]
include hσ

theorem logTrace (hd : 2∣N) (hm : p%8=7) (B : Reps A N q)
    (hu : ∀ x : A, IsUnit x → x=1 ∨ x= -1) :
    (∑ c, eisLog σ (S.eis o ((B.rep c).val * dyadic S.ω))) = -incl S.L := by
  simp only [eisLog,Finset.sum_neg_distrib]
  have h := log_prod Finset.univ (fun c => σ (S.eis o ((B.rep c).val * dyadic S.ω)))
    (fun c => old_close S o hσ hd hm (B.rep c * Dyadic.prime S.ω))
  rw [← h.2,← map_prod,disk_centers S o B hu,hσ,map_pow,log_comp S.log]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
