import ReciprocalSums.ScalarActions.Every
import ReciprocalSums.QuadraticOrders.OrderCut

/-!
# Dyadic scalar control in the field cut out by −p
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open NumberField ReciprocalSums.Selmer ReciprocalSums.QuadraticOrders
open ReciprocalSums.EllipticCurves.Center (cutField)
open scoped Classical

variable {p : ℕ} {χ : Quad ℚ}

theorem cut_localization (hp : p.Prime) (hm : p%16=7) (hp7 : 7<p) (hχ : Cuts (-(p:ℚ)) χ) :
    letI := cut_number_field hχ
    let K := cutField χ
    Odd (classNumber K) ∧ (∀ x : 𝓞 K, IsUnit x → x=1 ∨ x= -1) ∧
    Nat.card (Dyadic (𝓞 K) K)=8 ∧ Nonempty (K →+* ℚ_[2]) ∧
    ∀ f : K →+* ℚ_[2], Function.Bijective (localize (𝓞 K) f) := by
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨ho,hu⟩ := cut_arithmetic hp (by omega) hχ
  obtain ⟨a,ha⟩ := cut_root hχ
  obtain ⟨r,ω,_,hr,hw⟩ := integral_pair (by omega : p%4=3) ha
  obtain ⟨hc,f,_⟩ := scalar_iso (cutField χ) hp hm hp7 hr hw
  exact ⟨ho,hu,hc,⟨f⟩,any_embedding hp hm hp7 hr hw⟩

end ReciprocalSums.Arithmetic.Scalar
