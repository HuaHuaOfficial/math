import ReciprocalSums.Analysis.BilinearSums.Periodic
import ReciprocalSums.Analysis.BilinearSums.Loss
import ReciprocalSums.AnalyticNumberTheory.Band
open Finset Filter ReciprocalSums.CramerModel ReciprocalSums.FourierEstimates ReciprocalSums.Analysis.InverseTheorem ReciprocalSums.CyclicTransfer ReciprocalSums.Diophantine.Literature ReciprocalSums.MeanValues.Lattice
open scoped Classical
noncomputable section
namespace ReciprocalSums.Analysis.BilinearSums
set_option autoImplicit false
set_option maxHeartbeats 900000

def against {H : ℕ} (g : ZMod (6*H+1) → ℂ) : ℕ → ℂ := fun n => star (g n)

def correction (H q : ℕ) (w : ℕ → ℂ) :=
  ∑ n ∈ Ioc 0 H, w n * (mean H (ReciprocalSums.Analysis.InverseTheorem.F H) (n:ZMod q) : ℂ)

theorem correct :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
    ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
    ‖correction H q w‖ ≤ 14*((H:ℝ)/Real.sqrt (R H)) := by
  filter_upwards [mean_small] with H hm
  intro q hq hq4 w hw
  refine (norm_sum_le _ _).trans ?_
  have ht := Rpos H
  calc
    _ ≤ ∑ _n ∈ Ioc 0 H, 14 / Real.sqrt (R H) := by
      refine sum_le_sum fun n _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw n)).trans (hm q hq hq4 _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero];ring

theorem center_eq (H q : ℕ) (g : ZMod (6*H+1) → ℂ) :
    (∑ n ∈ Icc 1 (H:ℤ), (center H q (ReciprocalSums.Analysis.InverseTheorem.F H) n : ℂ) * star (g n)) =
    pair H (against g) - correction H q (against g) := by
  unfold pair correction
  rw [←sum_sub_distrib]
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro a _ b _ h
    exact_mod_cast h
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Icc.mp hm
    exact ⟨m.toNat,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro n _
    simp only [against,center,ReciprocalSums.Analysis.InverseTheorem.F,signal,Complex.ofReal_sub,Int.cast_natCast]
    ring

def cost (r A C H : ℕ) := (((6*H+1:ℕ):ℝ) * (Real.log H)^10) * Real.exp (-loss r A C H)

theorem room (r A C : ℕ) :
    ∀ᶠ H : ℕ in atTop, 2*(14*((H:ℝ)/Real.sqrt (R H))) ≤ cost r A C H / 2 := by
  filter_upwards [loss_exp r A C,log_eventually 56] with H he hl
  have hpow : 56 ≤ (Real.log H)^10 := hl.trans (le_self_pow₀ (by linarith) (by decide))
  have hn : (H:ℝ) ≤ ((6*H+1:ℕ):ℝ) := by exact_mod_cast (show H ≤ 6*H+1 by omega)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  refine le_trans ?_ (mul_le_mul (mul_le_mul hn hpow (by norm_num) (by positivity)) he
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

/-- The approximation can depend on the individual test. -/
def Residual (r C : ℕ) (T : Family) : Prop :=
  ∀ A : ℕ, ∀ᶠ H : ℕ in atTop, ∀ g ∈ T (6*H+1) (loss r A C H),
    ∃ (J : ℕ) (p : Fin J → Piece H), (∑ j, ((p j).q:ℝ)) ≤ Real.sqrt (R H) ∧
      ‖pair H (against g - approxSum p)‖ < cost r A C H / 2

def Bounded (T : Family) : Prop :=
  ∀ (N : ℕ) [NeZero N] (t : ℝ), ∀ g ∈ T N t, ∀ x, ‖g x‖ ≤ 1

theorem all_moduli {r C : ℕ} {T : Family} (ht : Bounded T) (h : Residual r C T) (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ)^4 ≤ R H →
    ∀ g ∈ T (6*H+1) (loss r A C H),
    ‖∑ n ∈ Icc 1 (H:ℤ), (center H q (ReciprocalSums.Analysis.InverseTheorem.F H) n : ℂ) * star (g n)‖ < cost r A C H := by
  filter_upwards [local_bound,correct,room r A C,h A] with H hl hc hr he
  intro q hq hq4 g hg
  obtain ⟨J,p,hs,hp⟩ := he g hg
  have hb := hl J p hs
  have hm := hc q hq hq4 (against g) (fun n => by simpa [against] using ht _ _ g hg n)
  have hsub : pair H (against g - approxSum p) = pair H (against g) - pair H (approxSum p) := by
    simp only [pair,Pi.sub_apply,sub_mul,sum_sub_distrib]
  rw [hsub] at hp
  rw [center_eq]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith only [hr,hb,hm,hp,norm_le_norm_sub_add (pair H (against g)) (pair H (approxSum p))]

theorem to_band {r C : ℕ} {T : Family} (ht : Bounded T) (h : Residual r C T) : Band r C T := by
  intro A
  filter_upwards [all_moduli ht h A] with H he
  let q := modAll H
  obtain ⟨hq,hq4⟩ := modAll_ok H
  let M := q*(H/q+1)
  have hp : 0 < M := by unfold M q; positivity
  let hm : NeZero M := ⟨hp.ne'⟩
  have hm' : H < M ∧ M ≤ H+q := by
    have h1 := Nat.mod_lt H (show 0 < q from hq)
    have h2 := Nat.mod_add_div H q
    unfold M
    rw [Nat.mul_add,mul_one]
    omega
  refine ⟨M,hm,hm'.1,dvd_mul_right _ _,hm'.2,?_⟩
  intro g hg
  rw [←overlap_band,overlap_eq hq hm'.1,norm_mul,Complex.norm_natCast]
  exact mul_lt_mul_of_pos_left (he _ hq hq4 g hg) (by positivity)

end ReciprocalSums.Analysis.BilinearSums
