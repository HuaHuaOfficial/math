import ReciprocalSums.Frobenius.InertiaSequence
import ReciprocalSums.Frobenius.InertiaCast

/-! Cyclotomic congruences at every level and eventual action
    on each prescribed quadratic root. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction ReciprocalSums.EllipticCurves ReciprocalSums.TateModule Filter
open scoped Classical Pointwise Topology
variable {Δ w t : ZI} {τ : GI} {S : Finset ℕ}
  {p : ℕ → ℕ} {u g : ℕ → GI}
  (hp : ∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Signs Δ w t S (u i))
  (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ))
include hp hu hg

theorem cyclo_limit (n : ℕ) : ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)] := by
  have hn : 0<(2:ℕ)^n := by positivity
  obtain ⟨z,hz⟩ := integral_unity hn
  filter_upwards [eventually_ge_atTop (2^n),same_residue hu hg z] with i h hz'
  have e := (hp i).2.2.2.kernel
  exact (hp i).2.2.1.congruent hn
    (fun hd => not_le_of_gt (h.trans_lt (hp i).2.1) (Nat.le_of_dvd hn hd))
    hz (hz'.trans (kernel_unity n hz.pow_eq_one e))

theorem fixed_base : ∀ᶠ i in atTop, g i ∈ base Δ := by
  filter_upwards [same_residue hu hg Δ] with i h
  exact h.trans (kernel_le_base _ (hp i).2.2.2.kernel)

theorem fixed_dyadic_root {v : ZI} {m : ℕ}
    (hv : base Δ ≤ stabilizer GI (v^2)) (hd : v^2∣(2:ZI)^m) :
    ∀ᶠ i in atTop, g i • v = v := by
  filter_upwards [same_residue hu hg v] with i h
  exact h.trans (kernel_square hv hd (hp i).2.2.2.kernel)

theorem flips_rational {q : ℕ} (hq : q ∈ S) (hn : 0<q) :
    ∀ᶠ i in atTop, ¬IsSquare (q : ZMod (p i)) := by
  obtain ⟨v,hv⟩ := ZI_pow (p:=2) (q:ZI)
  filter_upwards [same_residue hu hg v,eventually_ge_atTop q,eventually_ge_atTop 2]
    with i h hq' h2
  have : Fact (p i).Prime := ⟨(hp i).1⟩
  obtain ⟨k,hk,hc,ρ,hρ⟩ := (hp i).2.2.1.field
  have ht : ¬p i∣2 := fun hd => not_le_of_gt
    (h2.trans_lt (hp i).2.1) (Nat.le_of_dvd (by decide) hd)
  refine nonsquare ρ hρ ht (h.trans ((hp i).2.2.2.flips q hq v hv)) ?_ ?_
  · rw [←map_pow,hv,map_natCast,map_natCast]
  exact fun e => not_le_of_gt (hq'.trans_lt (hp i).2.1)
    (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ (p i) _).mp e))

end ReciprocalSums.Frobenius
