import DotsCmdPrimitive
import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-! Weight-two cuspidality in the sense of Mathlib is enough to
derive simultaneous boundedness of the primitive, including after
modular changes of variable. No primitive period relation is assumed. -/
noncomputable section
namespace DotsCurve.Center.Receiver.Frey.Loom.Cusp
open UpperHalfPlane Filter ModularForm CongruenceSubgroup
  DotsMod.Projector ArithmeticFunction CM.QSeries
open scoped Classical Topology Manifold Real MatrixGroups ModularForm
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 4800

local notation "τ" => (2 * (Real.pi:ℂ) * Complex.I)

variable {w : ℝ} {f : ℍ → ℂ} {M N : ℕ} {m : ℚ}

theorem Chart.half_deriv (h : Chart w f) (z : ℍ) :
    HasDerivAt (fun x : ℂ => primitive w f (ofComplex x)) (τ * f z) z :=
  (h.derivative z).congr_of_eventuallyEq (mem_of_superset
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) (fun x hx => by
      change primitive w f (ofComplex ((⟨x,hx⟩:ℍ):ℂ)) = _
      rw [ofComplex_apply]))

private theorem gl_turn (g : GL (Fin 2) ℝ) (hg : g.val.det = 1) (z : ℍ) :
    HasDerivAt (fun x:ℂ => ((g • ofComplex x:ℍ):ℂ))
      ((denom g z ^ 2)⁻¹) z := by
  have h := (hasStrictDerivAt_smul (g := g)
    (by rw [hg]; exact one_pos) z).hasDerivAt
  rw [hg, Complex.ofReal_one, one_div] at h
  exact h

private theorem gl_plain (G F : ℂ → ℂ) (x y c d : ℂ)
    (hg : HasDerivAt G d x) (hf : HasDerivAt F c y) (hy : y = G x) :
    HasDerivAt (fun t => F (G t)) (c * d) x :=
  hf.comp_of_eq x hg hy

private theorem gl_chain (g : GL (Fin 2) ℝ) (hg : g.val.det = 1) (z : ℍ)
    (F : ℂ → ℂ) (c : ℂ) (hf : HasDerivAt F c (↑(g • z):ℂ)) :
    HasDerivAt (fun x:ℂ => F ((g • ofComplex x:ℍ):ℂ))
      (c * (denom g z ^ 2)⁻¹) z := by
  exact gl_plain (fun x:ℂ => ((g • ofComplex x:ℍ):ℂ)) F (z:ℂ) (↑(g • z):ℂ) c
    ((denom g z ^ 2)⁻¹) (gl_turn g hg z) hf
    (congrArg (fun w:ℍ => (↑(g • w):ℂ)) (ofComplex_apply z).symm)

theorem Chart.moved_deriv (h : Chart w f) (γ : SL(2,ℤ)) (z : ℍ) :
    HasDerivAt (fun x : ℂ => primitive w f (γ • (ofComplex x:ℍ) : ℍ))
      (τ * ((f ∣[(2:ℤ)] γ) z)) z := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  rw [SL_slash_apply, ← mul_assoc, zpow_neg, zpow_ofNat]
  simp_rw [ModularGroup.sl_moeb]
  exact gl_chain _ hdet z _ _ (h.derivative _)

theorem Chart.period (h : Chart w f) (γ : SL(2,ℤ)) {d : ℝ}
    (hγ : Chart d (f ∣[(2:ℤ)] γ)) :
    ∃ t : ℂ, ∀ z:ℍ, primitive w f (γ • z:ℍ) =
      primitive d (f ∣[(2:ℤ)] γ) z + t := by
  let F := fun x : ℂ => primitive w f (γ • (ofComplex x:ℍ) : ℍ) -
    primitive d (f ∣[(2:ℤ)] γ) (ofComplex x)
  have hd (x : ℂ) (hx : x ∈ upperHalfPlaneSet) : HasDerivAt F 0 x := by
    have hx' := (h.moved_deriv γ ⟨x,hx⟩).sub (hγ.half_deriv ⟨x,hx⟩)
    rw [sub_self] at hx'
    exact hx'
  have hc : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_gt Complex.imCLM.isLinear 0).isPreconnected
  refine ⟨F ((UpperHalfPlane.I:ℍ):ℂ), fun z => ?_⟩
  have e := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero hc
    (fun _ hx => (hd _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hd _ hx).deriv) (show (z:ℂ) ∈ upperHalfPlaneSet from z.im_pos)
    (show (UpperHalfPlane.I:ℂ) ∈ upperHalfPlaneSet from UpperHalfPlane.I.im_pos)
  rw [add_comm, ← sub_eq_iff_eq_add]
  simpa [F] using e

theorem Chart.mild_of_all (h : Chart w f)
    (hall : ∀ γ : SL(2,ℤ), ∃ d:ℝ, Chart d (f ∣[(2:ℤ)] γ)) :
    (fun z : ℍ => primitive w f z) ∈ mild := by
  refine ⟨fun z => mdifferentiableAt_iff.mpr (h.half_deriv z).differentiableAt,
    fun γ => ?_⟩
  obtain ⟨d,hd⟩ := hall γ
  obtain ⟨t,ht⟩ := h.period γ hd
  simp_rw [ht]
  exact (hd.tendsto.add_const t).isBigO_one ℝ

def Trivial (M : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2,ℤ), γ ∈ Gamma0 M → f ∣[(2:ℤ)] γ = f

theorem Chart.translation (h : Chart w f) (ht : Trivial M f) :
    AdditiveLaw M (fun z : ℍ => primitive w f z) := by
  intro γ hg
  have he := ht γ (Gamma0_mem.mpr (ZMod.intCast_zmod_eq_zero_iff_dvd _ _ |>.mpr hg))
  have hh : Chart w (f ∣[(2:ℤ)] γ) := by rw [he]; exact h
  simpa only [he] using h.period γ hh

theorem trivial_periodic {n : ℕ} (hn : f ∣[(2:ℤ)] (ModularGroup.T ^ (n:ℤ)) = f) :
    Function.Periodic (f ∘ ofComplex) ((n:ℝ):ℂ) := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro z
  have hh := congrFun hn z
  rw [SL_slash_apply, modular_T_zpow_smul] at hh
  have hu : denom (ModularGroup.T ^ (n:ℤ) : SL(2,ℤ)) z = 1 := by
    change (((ModularGroup.T ^ (n:ℤ) : SL(2,ℤ)).val 1 0 : ℤ) : ℝ) * (z:ℂ) +
      ((((ModularGroup.T ^ (n:ℤ) : SL(2,ℤ)).val 1 1 : ℤ) : ℝ) : ℂ) = 1
    rw [ModularGroup.coe_T_zpow]
    simp
  rw [hu, one_zpow,mul_one] at hh
  simpa only [Int.cast_natCast] using hh

theorem Trivial.all_charts (ht : Trivial M f) (hm : 0 < M)
    (h : MDiff f) (h0 : ∀ γ : SL(2,ℤ), IsZeroAtImInfty (f ∣[(2:ℤ)] γ))
    (γ : SL(2,ℤ)) : Chart M (f ∣[(2:ℤ)] γ) := by
  refine ⟨by exact_mod_cast hm, ?_, trivial_periodic ?_, h0 γ⟩
  · rw [SL_slash]
    exact h.slash _ _
  have hx : ModularGroup.T ^ (M:ℤ) ∈ Gamma M := by
    simpa using ModularGroup_T_pow_mem_Gamma (M:ℤ) M (dvd_refl _)
  have hg := (Gamma_normal M).conj_mem _ hx γ
  have he := ht _ (Gamma0_mem.mpr ((Gamma_mem.mp hg).2.2.1))
  rw [← SlashAction.slash_mul]
  have hb := congrArg (fun F : ℍ → ℂ => F ∣[(2:ℤ)] γ) he
  simpa only [← SlashAction.slash_mul, mul_assoc, inv_mul_cancel, mul_one] using hb

theorem genuine_primitive [NeZero M] (hN : 1 < N) (hd : M ∣ N)
    (g : CuspForm (Gamma1 M) 2)
    (ht : Trivial M g)
    (ha : ∀ n:ℕ, N.Coprime n → (qExpansion 1 (g:ℍ→ℂ)).coeff n = (CM.QSeries.euler m n : ℂ)) :
    let G := fun z : ℍ => eichler m N 0 z
    G ∈ mild ∧ AdditiveLaw (N^2) G := by
  have hi (γ : SL(2,ℤ)) := CuspFormClass.zero_at_infty_slash g γ
  have hh : MDiff (g : ℍ → ℂ) := CuspFormClass.holo g
  have h1 : Chart 1 (g:ℍ→ℂ) := by
    refine ⟨one_pos, hh, SlashInvariantFormClass.periodic_comp_ofComplex g ?_, ?_⟩
    · simp [strictPeriods_Gamma1]
    · simpa using hi 1
  have hF := h1.mild_of_all (fun γ => ⟨M,ht.all_charts (NeZero.pos M) hh hi γ⟩)
  refine primitive_at (b := b 1 g) hN hd hF (h1.translation ht) ?_ ?_
  · intro z
    simpa only [Function.Periodic.qParam, qt, Complex.ofReal_one, div_one] using h1.primitive_sum z
  · intro n hn
    simp only [b,Complex.ofReal_one,ha n hn]

#print axioms Chart.period
#print axioms Chart.mild_of_all
#print axioms Chart.translation
#print axioms Trivial.all_charts
#print axioms genuine_primitive
end DotsCurve.Center.Receiver.Frey.Loom.Cusp
end
