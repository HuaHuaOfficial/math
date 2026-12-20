import ReciprocalSums.LevelStructures.CrossKParity
import ReciprocalSums.LevelStructures.CrossKDiff
import ReciprocalSums.ModularForms.CrossHInfinity

/-! Integral parity of the full reciprocal-coordinate germ.
The input consists of the actual two small roots, not their quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open Filter Topology Finset
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (Allow allow_zero deprived)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.DyadicJet
  (Link Whole Through term term_zero term_same term_deriv term_sub term_add term_scale)
open scoped Classical

def Balanced (α β:ℚ) : Prop :=
  ‖(α:ℚ_[2])‖ < 1 ∧ ‖(β:ℚ_[2])‖ < 1

namespace Series
variable {N:ℕ} {b:ℕ→ℤ}

theorem odd_eichler (m : WeierstrassCurve ℚ) (h2 : 2 ∣ N) (t : ℂ) :
    eichlerDisk m N 0 (-t)= -eichlerDisk m N 0 t := by
  unfold eichlerDisk
  rw [←tsum_neg]
  refine tsum_congr fun n => ?_
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨i,rfl⟩ := even_iff_two_dvd.mp h
    simp [coeff,a_bad h2]
  · rw [h.neg_pow,mul_neg]

theorem slope (m : WeierstrassCurve ℚ) (hb : Allow N b) (i : ℕ) :
    Link (term (deriv (eichlerDisk m N b)) i) (a m N b (i+1)) := by
  have h : term (deriv (eichlerDisk m N b)) i=(a m N b (i+1):ℂ) := by
    rw [term_deriv,term,eichler_taylor m hb,coeff]
    have hn : ((i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [Nat.factorial_ne_zero]
  rw [h]
  exact Link.int _

end Series
namespace ComplexFrame
open Series
variable {α β δ:ℚ} (D:ComplexFrame α β) {N:ℕ}

private theorem stepU {F U H : ℂ → ℂ} {n : ℕ} {e : ZMod 2}
    (hf : Through n F) (hu : Through n U) (hh : Through n H)
    (ha:Link α 0) (hb:Link β 0) (hd : Whole δ)
    (hs : deriv U =ᶠ[𝓝 (0:ℂ)] fun t => F t *
      (1+(δ:ℂ)^2*U t^2*(((α:ℂ)+(β:ℂ))-2*(α:ℂ)*β*H t)))
    (he : Link (term F n) e) :
    Link (((n+1:ℕ):ℂ) * term U (n+1)) e := by
  let A := fun t => ((δ:ℂ)*(δ:ℂ))*(F t*(U t*U t))
  have hA : Through n A := (hf.mul (hu.mul hu)).scale (hd.mul hd)
  have h' : deriv U =ᶠ[𝓝 (0:ℂ)] fun t =>
      F t+((α:ℂ)+(β:ℂ))*A t-2*(α:ℂ)*β*(A t*H t) := by
    filter_upwards [hs] with t ht
    rw [ht];unfold A;ring
  have hp : Link ((α:ℂ)+(β:ℂ)) 0 := by simpa only [add_zero] using ha.add hb
  have hq : Link (2*(α:ℂ)*β) 0 := ((Link.two.mul_any ha.whole).mul_any hb.whole)
  have hy := he.add (hp.mul_any (hA.integral n le_rfl))
  have hz := hq.mul_any ((hA.mul hh).integral n le_rfl)
  have h₁ : AnalyticAt ℂ (fun t => ((α:ℂ)+(β:ℂ))*A t) 0 := analyticAt_const.mul hA.ana
  have h₂ : AnalyticAt ℂ (fun t => 2*(α:ℂ)*β*(A t*H t)) 0 :=
    analyticAt_const.mul (hA.ana.mul hh.ana)
  have h₃ : AnalyticAt ℂ (fun t => F t+((α:ℂ)+(β:ℂ))*A t) 0 := hf.ana.add h₁
  rw [←term_deriv, term_same h' n,term_sub h₃ h₂,term_add hf.ana h₁,
    term_scale ((α:ℂ)+(β:ℂ)) A n,term_scale (2*(α:ℂ)*β) (fun t => A t*H t) n]
  simpa only [add_zero,sub_zero] using hy.sub hz

private theorem stepH {U H : ℂ → ℂ} {n : ℕ}
    (hu : Through (n+1) U) (hu₀ : U 0=0) (hh : Through n H)
    (ha:Link α 0) (hb:Link β 0) (hd : Whole δ)
    (hs : H =ᶠ[𝓝 (0:ℂ)] fun t =>
      (δ:ℂ)^2*U t^2*(1-(α:ℂ)*H t)*(1-(β:ℂ)*H t)) : Through (n+1) H := by
  have he : H =ᶠ[𝓝 (0:ℂ)] fun t => ((δ:ℂ)*(δ:ℂ)) *
      ((U t*(1-(α:ℂ)*H t))*(U t*(1-(β:ℂ)*H t))) := by
    filter_upwards [hs] with t ht
    conv => lhs;rw [ht]
    ring
  refine hh.extend ?_
  rw [term_same he (n+1)]
  exact (((hu.mul_drop hu₀ (hh.scale ha.whole).one_sub).mul
    (hu.mul_drop hu₀ (hh.scale hb.whole).one_sub)).scale (hd.mul hd)).integral _ le_rfl

private theorem stages (h2 : 2∣N) (hd : δ≠0)
    (ha:Link α 0) (hb:Link β 0) (hδ : Whole δ) (n : ℕ) :
    Through n (reading D (actual_disk α β (allow_zero N)) δ) ∧ Through n (ground D (actual_disk α β (allow_zero N)) δ) ∧
    Link (term (reading D (actual_disk α β (allow_zero N)) δ) n) (Series.a (E α β) N 0 n) := by
  let U := reading D (actual_disk α β (allow_zero N)) δ
  let H := ground D (actual_disk α β (allow_zero N)) δ
  have hu : AnalyticAt ℂ U 0 := reading_analytic D (actual_disk α β (allow_zero N)) hd
  have hh : AnalyticAt ℂ H 0 := ground_analytic D (actual_disk α β (allow_zero N)) hd
  have hu₀ : U 0=0 := reading_zero D _ _
  have hh₀ : H 0=0 := ground_zero D _ _
  induction n with
  | zero =>
    have hu' : Through 0 U := by
      refine ⟨hu,fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi,term_zero,hu₀]
      exact Link.zero.whole
    have hh' : Through 0 H := by
      refine ⟨hh,fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi,term_zero,hh₀]
      exact Link.zero.whole
    exact ⟨hu',hh',by rw [term_zero,reading_zero,a_zero,Int.cast_zero];exact Link.zero⟩
  | succ n ih =>
    have hf : Through n (deriv (eichlerDisk (E α β) N 0)) :=
      ⟨(disk_analytic (E α β) (allow_zero N) (t:=0) (by simp)).deriv,
        fun i _ => (Series.slope (E α β) (allow_zero N) i).whole⟩
    have hsys := invariant D (actual_disk α β (allow_zero N)) hd
    have hj : Link (term U (n+1)) (Series.a (E α β) N 0 (n+1)) := by
      rcases Nat.even_or_odd (n+1) with h|h
      · have hv : Series.a (E α β) N 0 (n+1)=0 := by
          obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
          rw [hj,a_bad h2]; simp
        rw [hv,Int.cast_zero,term]
        change Link (iteratedDeriv (n+1) (reading D (actual_disk α β (allow_zero N)) δ) _ / _) _
        rw [even_zero D (actual_disk α β (allow_zero N)) (odd_eichler (E α β) h2) hd h,zero_div]
        exact Link.zero
      exact Link.cancel h (stepU hf ih.1 ih.2.1 ha hb hδ
        (hsys.mono fun _ t => t.2) (Series.slope (E α β) (allow_zero N) n))
    have hu' := ih.1.extend hj.whole
    exact ⟨hu',stepH hu' hu₀ ih.2.1 ha hb hδ (hsys.mono fun _ t => t.1),hj⟩


theorem links (h2:2∣N) (hd:δ≠0) (hm:Balanced α β)
    (hδ:‖(δ:ℚ_[2])‖≤1) (n:ℕ) :
    Link (term (reading D (actual_disk α β (allow_zero N)) δ) n) (Series.a (E α β) N 0 n) := by
  let u : ℤ_[2] := ⟨(δ:ℚ_[2]),hδ⟩
  exact (stages D h2 hd (Link.small hm.1) (Link.small hm.2)
    ⟨PadicInt.toZMod u,δ,rfl,u,rfl,rfl⟩ n).2.2

theorem true_shadow (ha:α≠0) (hb:β≠0) (hab:α≠β) (hz:N≠0)
    (hs:Supports (E α β) N) (hd:δ≠0) (hm:Balanced α β) (hδ:‖(δ:ℚ_[2])‖≤1) :
    ∃ (Q : PowerSeries ℚ) (W : PowerSeries ℤ_[2]),
      (∀ n : ℕ, term (reading D (actual_disk α β (allow_zero N)) δ) n = ((PowerSeries.coeff n Q:ℚ):ℂ) ∧
        ‖((PowerSeries.coeff n Q:ℚ):ℚ_[2]) - (Series.a (E α β) N 0 n:ℚ_[2])‖<1) ∧
      PowerSeries.map (algebraMap ℚ ℚ_[2]) Q = PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) W ∧
      PowerSeries.map PadicInt.toZMod W = deprived N := by
  have h := links D hs.1 hd hm hδ
  unfold Link at h
  choose r hr hu using h
  choose u hv hmod using hu
  refine ⟨PowerSeries.mk r,PowerSeries.mk u,?_,?_,?_⟩
  · intro n
    rw [PowerSeries.coeff_mk]
    refine ⟨hr n,?_⟩
    obtain ⟨t,ha,hh⟩ := (links D hs.1 hd hm hδ n).close (Series.a (E α β) N 0 n) rfl
    rw [hr n] at ha
    have hx : r n=t := by exact_mod_cast ha
    rwa [hx]
  · apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk,PadicInt.algebraMap_apply,hv]
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[2]) (r n)
  · apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,hmod,deprived_at ha hb hab hs hz]

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
end
