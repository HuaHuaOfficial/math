import ReciprocalSums.LevelStructures.CrossKExact
import ReciprocalSums.LevelStructures.CrossKAxes

/-! The all-odd input gives the original primitive, mild at every
cusp and with additive translation. No period is being assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open UpperHalfPlane Filter ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector ModularForm
  CongruenceSubgroup Matrix.SpecialLinearGroup
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom
  ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (qt qt_small)
open scoped Classical MatrixGroups Real Manifold ModularForm

variable {N M : ℕ} {F : ℍ → ℂ} {m : WeierstrassCurve ℚ}
def stream (m : WeierstrassCurve ℚ) (N : ℕ) (b : ℕ → ℤ) (z : ℍ) : ℂ :=
  eichler m N b z

def OddSource (m : WeierstrassCurve ℚ) (N : ℕ) : Prop :=
  let F := stream m N (recorded m)
  F ∈ mild ∧ ∃ M : ℕ, 0<M ∧ AdditiveLaw M F

theorem odd_read {f : ℕ → ℂ} (hf : series f F)
    (ho : ∀ n : ℕ, Odd n → f n = coeff m N (recorded m) n)
    (hd : 2∣N) (z : ℍ) :
    F z-F (halfTurn z)=2*stream m N (recorded m) z := by
  have ht:=absolutely m (allow_recorded m N) (qt_small z.im_pos)
  refine ((hf z).sub (hf (halfTurn z))).unique ?_
  refine (ht.hasSum.mul_left 2).congr_fun ?_
  intro n
  rw [qt_halfTurn]
  rcases Nat.even_or_odd n with h|h
  · rw [h.neg_pow,sub_self]
    obtain ⟨i,rfl⟩:=even_iff_two_dvd.mp h
    rw [coeff,a_bad hd,show recorded m 2=0 by simp [recorded]]
    simp
  rw [h.neg_pow,ho n h]
  ring

theorem primitive_odd (hd : 2∣N) (hM : 0<M) {f : ℕ → ℂ} (hf : series f F)
    (hF : F ∈ mild) (h : AdditiveLaw M F)
    (ho : ∀ n : ℕ, Odd n → f n = coeff m N (recorded m) n) :
    OddSource m N := by
  let H := fun z : ℍ => F z - F (halfTurn z)
  have hH : H ∈ mild := by
    have he : halfTurn = ReciprocalSums.ModularForms.Projector.shift (1 : Fin 2) := by
      funext z
      apply UpperHalfPlane.ext
      simp [halfTurn, ReciprocalSums.ModularForms.Projector.shift]
    exact mild.sub_mem hF (by rw [he]; exact translated hF (by decide : 0 < 2) (1:Fin 2))
  have ha : AdditiveLaw ((2*M)^2) H := by
    intro γ hg
    have hd : (M:ℤ) ∣ (((2*M)^2:ℕ):ℤ) := by
      exact_mod_cast dvd_pow (dvd_mul_left M 2) (by decide : 2 ≠ 0)
    obtain ⟨κ,hκ,eκ⟩ := half_lift (dvd_mul_right 2 M) hg
    obtain ⟨u,hu⟩ := h γ (hd.trans hg)
    obtain ⟨v,hv⟩ := h κ (hd.trans hκ)
    refine ⟨u-v, fun z => ?_⟩
    unfold H
    rw [hu,← eκ,hv]
    ring

  have he : stream m N (recorded m) = fun z => (2:ℂ)⁻¹ * H z := by
    funext z
    dsimp only [H]
    rw [odd_read hf ho hd,inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  unfold OddSource
  rw [he]
  exact ⟨mild_scale hH _,(2*M)^2,by positivity, ha.scaled _⟩

theorem odd_form (hd : 2∣N) (h : OddForm m N) : OddSource m N := by
  obtain ⟨M,g,hM,ht,hg⟩ := h
  haveI : NeZero M := ⟨hM.ne'⟩
  have hi (γ : SL(2,ℤ)) := CuspFormClass.zero_at_infty_slash g γ
  have hh : MDiff (g:ℍ→ℂ) := CuspFormClass.holo g
  have h1 : ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.Chart 1 (g:ℍ→ℂ) := by
    refine ⟨one_pos, hh, SlashInvariantFormClass.periodic_comp_ofComplex g ?_, ?_⟩
    · simp [strictPeriods_Gamma1]
    · simpa using hi 1
  have hF := h1.mild_of_all (fun γ => ⟨M,ht.all_charts (NeZero.pos M) hh hi γ⟩)
  refine primitive_odd (f:=ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.b 1 g)
    hd hM ?_ hF (h1.translation ht) ?_
  · intro z
    simpa only [Function.Periodic.qParam, qt, Complex.ofReal_one, div_one]
      using h1.primitive_sum z
  · intro n hn
    simp only [ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Cusp.b, Complex.ofReal_one, hg n hn, one_mul, coeff]


theorem modular_source [m.IsElliptic]
    (hmod : OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem)
    (h : Supports m N) : OddSource m N :=
  odd_form h.1 (exact_odd hmod h)

end ReciprocalSums.CrossPrime.Triad.Series
