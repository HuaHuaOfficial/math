import ReciprocalSums.SelmerCompanions.JSplit
import ReciprocalSums.Diophantine.Odd
import ReciprocalSums.Diophantine.Two

/-!
# Infinitely many points over each local field

At infinity take x = 1/z². The remaining factor tends to 1 and is a
square in a neighborhood of 1 in each of the required local fields.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open Filter WeierstrassCurve
open scoped Topology Classical

variable {k : Type} [NontriviallyNormedField k] [CharZero k] {m D : k}

def xCoord : Points m D → k
  | .zero => 0
  | .some x _ _ => x

theorem infinite_local (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hb : ∀ᶠ z : k in 𝓝 1, IsSquare z) : Infinite (Points m D) := by
  constructor
  intro hfin
  let f (z : k) := 1-2*D*(1+m)*z^2+D^2*(1-m)^2*z^4
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 1) := by
    have h : Continuous f := by unfold f;fun_prop
    simpa [f] using (h.continuousWithinAt (s:={0}ᶜ) (x:=0)).tendsto
  have he (P : Points m D) : ∀ᶠ z : k in 𝓝[≠] 0, xCoord P*z^2≠1 := by
    have h : Continuous (fun z : k => xCoord P*z^2) := by fun_prop
    exact (h.continuousWithinAt (s:={0}ᶜ) (x:=0)).tendsto.eventually
      (eventually_ne_nhds (by simp))
  have hz : ∀ᶠ z : k in 𝓝[≠] 0, z≠0 := self_mem_nhdsWithin
  have he' : ∀ᶠ z : k in 𝓝[≠] 0, ∀ P : Points m D, xCoord P*z^2≠1 :=
    eventually_all.mpr he
  obtain ⟨z,hz,hh,ht⟩ := (hz.and (he'.and (hf.eventually hb))).exists
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp ht
  have hP : (J m D).Nonsingular (1/z^2) (w/z^3) := by
    rw [smooth hm hl hd,div_pow,←hw]
    unfold f
    field_simp
  exact hh (.some _ _ hP) (div_mul_cancel₀ _ (pow_ne_zero 2 hz))

theorem infinite_real {m D : ℝ} (hm : m≠0) (hl : m≠1) (hd : D≠0) :
    Infinite (Points m D) := by
  apply infinite_local hm hl hd
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
  exact (isSquare_iff_exists_sq _).mpr ⟨Real.sqrt x,(Real.sq_sqrt (le_of_lt hx)).symm⟩

theorem infinite_padic {p : ℕ} [Fact p.Prime] {m D : ℚ_[p]}
    (hm : m≠0) (hl : m≠1) (hd : D≠0) : Infinite (Points m D) := by
  apply infinite_local hm hl hd
  rw [Metric.eventually_nhds_iff]
  by_cases hp : p=2
  · subst p
    refine ⟨1/4,by norm_num,fun y hy => ?_⟩
    rw [dist_eq_norm] at hy
    obtain ⟨r,hr⟩ := FiveTermTwo.square_close hy
    exact (isSquare_iff_exists_sq _).mpr ⟨r,hr.symm⟩
  exact ⟨1,zero_lt_one,fun y hy => FiveTermLocal.odd_square_ball hp (by rwa [dist_eq_norm] at hy)⟩

end ReciprocalSums.SelmerCompanions
