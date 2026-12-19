import ReciprocalSums.Ramification.Dyadic
import ReciprocalSums.TateModule.TateIsogeny
import ReciprocalSums.TateModule.TateOddDet
import ReciprocalSums.Frobenius.InertiaKernel

/-! The actual geometric determinant on J is unramified at each odd
    rational prime. It therefore vanishes multiplicatively on the
    common limiting subgroup used in the auxiliary-prime sequence. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TateModule
open Matrix ReciprocalSums.EllipticCurves ReciprocalSums.Frobenius Filter
open scoped Classical Topology
variable {K p : ℕ} {m ε : ℚ} {σ : GI} (s : Sample K ε m)

def J_det : GI →* ℤ_[2] := Matrix.detMonoidHom.comp (J_matrix s)

theorem J_det_open (n : ℕ) : ∀ᶠ τ : GI in 𝓝 1, digits n (J_det s τ)=1 := by
  filter_upwards [J_finite_open s n 1] with τ h
  change digits n (J_matrix s τ).det=1
  rw [digit_det,h,map_one,map_one,Matrix.det_one]

theorem J_det_inertia (hp : p.Prime) (ho : ¬p∣2) (hg : AtInertia p σ) :
    J_det s σ=1 :=
  ReciprocalSums.TameRamification.trivial_inertia hp ho hg (J_det s) (J_det_open s)
    (inertia_det_four s ho hg)

def level_det (L : Subgroup GI) (n : ℕ) : L →* (ZMod (2^n))ˣ :=
  (((digits n).toMonoidHom.comp (J_det s)).comp L.subtype).toHomUnits

theorem level_det_cont (L : Subgroup GI) (n : ℕ) :
    Continuous (level_det s L n) := by
  apply continuous_of_continuousAt_one (level_det s L n)
  rw [ContinuousAt,map_one]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=(1 : (ZMod (2^n))ˣ)))
  have ht : Tendsto (fun x : L => x.val) (𝓝 1) (𝓝 (1:GI)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually (J_det_open s n)] with x h
  exact Units.ext h.symm

theorem common_det {L : Subgroup GI} (τ : L)
    (hc : ∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ g : L, g.val ∈ OddInertia L → φ g=1) → φ τ=1) :
    (J_matrix s τ.val).det=1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have h : level_det s L n τ=1 := by
    apply hc _ _ (level_det_cont s L n)
    rintro g ⟨_,p,hp,ho,hg⟩
    apply Units.ext
    change digits n (J_det s g.val)=1
    rw [J_det_inertia s hp ho hg,map_one]
  rw [map_one]
  exact congrArg Units.val h

theorem det_sub_one_eq {A : Mat} (hA : A.det=1) :
    (A-1).det=2-A.trace := by
  norm_num [Matrix.det_fin_two,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
    Matrix.one_apply] at hA ⊢
  linear_combination hA

end ReciprocalSums.TateModule
