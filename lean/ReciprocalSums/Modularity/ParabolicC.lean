import ReciprocalSums.PrincipalSeries.Fibre

/-! Finite parabolic readings at a fixed lower right entry.
No newform, period lattice or integrality is needed here. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
open UpperHalfPlane Filter ReciprocalSums.ModularForms ReciprocalSums.ModularForms.Projector ReciprocalSums.ModularForms.Cusp
  CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups
variable {N q : ℕ} {F : ℍ → ℂ}

def period (F : ℍ → ℂ) (γ : SL(2,ℤ)) : ℂ := F (γ • Cusp.base) - F Cusp.base

lemma evaluate (h : AdditiveLaw N F) {γ : SL(2,ℤ)} (hg : (N:ℤ) ∣ γ 1 0) (z : ℍ) :
    F (γ • z) - F z = period F γ := by
  obtain ⟨t, ht⟩ := h γ hg
  simp only [period, ht, add_sub_cancel_left]

/-- Additive periods vanish on any conjugate of a horizontal translation.
Boundedness comes from the same cusp, not from lattice discreteness. -/
lemma horizontal (hf : F ∈ mild) (h : AdditiveLaw N F) {γ : SL(2,ℤ)}
    (hg : (N:ℤ) ∣ γ 1 0) (δ : SL(2,ℤ))
    (he : ∀ z : ℍ, ∃ w : ℍ, w.im = z.im ∧ γ • (δ • z) = δ • w) :
    ∀ z : ℍ, F (γ • z) = F z := by
  obtain ⟨c,hc⟩ := h γ hg
  suffices c = 0 by intro z; rw [hc, this, add_zero]
  by_contra hn
  obtain ⟨M,A,hMA⟩ := isBoundedAtImInfty_iff.mp
    (show IsBoundedAtImInfty (fun z : ℍ => F (δ • z)) from hf.2 δ)
  obtain ⟨z,hz⟩ := (show ∀ᶠ z : ℍ in atImInfty, A ≤ z.im from
    (atImInfty_mem _).mpr ⟨A, fun _ hu => hu⟩).exists
  have it (n : ℕ) : ∃ w : ℍ, w.im = z.im ∧
      F (δ • w) = F (δ • z) + (n:ℂ) * c := by
    induction n with
    | zero => exact ⟨z, rfl, by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,hf'⟩ := ih
      obtain ⟨w,hw,hh⟩ := he u
      refine ⟨w, hw.trans hu, ?_⟩
      rw [← hh, hc, hf', Nat.cast_succ]
      ring
  obtain ⟨n,hn'⟩ := exists_nat_gt ((M+M)/‖c‖)
  obtain ⟨w,hw,hh⟩ := it n
  apply (not_le_of_gt ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn'))
  rw [← Complex.norm_natCast, ← norm_mul, ← show
    F (δ • w) - F (δ • z) = (n:ℂ)*c by rw [hh,add_sub_cancel_left]]
  exact (norm_sub_le _ _).trans (add_le_add (hMA w (hz.trans (le_of_eq hw.symm))) (hMA z hz))

def lo (v : ℤ) := Cusp.make 1 0 v 1 (by ring)

lemma lower (hf : F ∈ mild) (h : AdditiveLaw N F) {v : ℤ} (hv : (N:ℤ) ∣ v) :
    ∀ z : ℍ, F (lo v • z) = F z := by
  let S := Cusp.make 0 (-1) 1 0 (by ring)
  let T := Cusp.make 1 (-v) 0 1 (by ring)
  have e : lo v * S = S * T := by
    apply Subtype.ext
    change ( !![1,0;v,1] : Matrix (Fin 2) (Fin 2) ℤ) * !![0,-1;1,0] =
      ( !![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) * !![1,-v;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  apply horizontal hf h (γ:=lo v) hv S
  intro z
  refine ⟨T • z, ?_, by rw [← mul_smul, ← mul_smul, e]⟩
  change ((T • z : ℍ):ℂ).im = z.im
  unfold T
  rw [mob_make]
  simp

lemma same_row (hf : F ∈ mild) (h : AdditiveLaw N F) (γ κ : SL(2,ℤ))
    (hc : γ 1 0 = κ 1 0) (hd : γ 1 1 = κ 1 1) : period F γ = period F κ := by
  have h0 : (γ * κ⁻¹) 1 0 = 0 := by rw [row, hc, hd]; ring
  have h1 : (γ * κ⁻¹) 1 1 = 1 := by
    rw [SL2_inv_expl,coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
    change γ 1 0 * (-κ 0 1) + γ 1 1 * κ 0 0 = 1
    rw [hc,hd]
    linear_combination Cusp.det κ
  have h2 : (γ * κ⁻¹) 0 0 = 1 := by
    simpa only [h0,h1,mul_one,mul_zero,sub_zero] using Cusp.det (γ * κ⁻¹)
  have hfix := horizontal hf h (γ:=γ * κ⁻¹) (by rw [h0]; exact dvd_zero _) 1 (by
    intro z
    refine ⟨(γ * κ⁻¹) • z, ?_, by simp⟩
    change (((γ * κ⁻¹) • z : ℍ):ℂ).im = z.im
    rw [mob,h0,h1,h2]
    simp)
  have he := hfix (κ • Cusp.base)
  rw [mul_smul,inv_smul_smul] at he
  exact congrArg (fun t => t - F Cusp.base) he

lemma roll (hf : F ∈ mild) (h : AdditiveLaw N F) (γ : SL(2,ℤ))
    (hg : (N:ℤ) ∣ γ 1 0) {v : ℤ} (hv : (N:ℤ) ∣ v) :
    period F (γ * lo v) = period F γ := by
  have he := evaluate h hg (lo v • Cusp.base)
  rw [lower hf h hv] at he
  exact (show period F (γ * lo v) = F (γ • (lo v • Cusp.base)) - F Cusp.base by
    simp only [period, mul_smul]).trans he

lemma slide (γ : SL(2,ℤ)) (v : ℤ) :
    (γ * lo v) 1 0 = γ 1 0 + γ 1 1*v ∧ (γ * lo v) 1 1 = γ 1 1 := by
  change (γ.val * !![1,0;v,1]) 1 0 = γ 1 0 + γ 1 1*v ∧
      (γ.val * !![1,0;v,1]) 1 1 = γ 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem fixed_d (hf : F ∈ mild) (h : AdditiveLaw N F) (hN : 0<N)
    {d : ℤ} (hd : d≠0) :
    (Set.range (fun γ : {γ : SL(2,ℤ) // (N:ℤ) ∣ γ 1 0 ∧ γ 1 1 = d} =>
      period F γ.val)).Finite := by
  let X := {γ : SL(2,ℤ) // (N:ℤ) ∣ γ 1 0 ∧ γ 1 1 = d}
  let t := (N:ℤ)*d
  have ht : t ≠ 0 := mul_ne_zero (by positivity) hd
  have : NeZero t.natAbs := ⟨Int.natAbs_ne_zero.mpr ht⟩
  let r : X → ZMod t.natAbs := fun γ => (γ.val 1 0:ℤ)
  let p : X → ℂ := fun γ => period F γ.val
  have hc : Function.FactorsThrough p r := by
    intro γ κ he
    have hv : ((t.natAbs:ℤ)) ∣ γ.val 1 0 - κ.val 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub]
      exact sub_eq_zero.mpr he
    rw [Int.natCast_natAbs,abs_dvd] at hv
    obtain ⟨v,hv⟩ := hv
    refine (same_row hf h γ.val (κ.val * lo (N*v)) ?_ ?_).trans
      (roll hf h κ.val κ.property.1 (dvd_mul_right _ _))
    · rw [(slide _ _).1,κ.property.2]
      dsimp only [t] at hv
      linear_combination hv
    · rw [(slide _ _).2,γ.property.2,κ.property.2]
  refine (Set.finite_range (Function.extend r p (fun _ => 0))).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact ⟨r γ,hc.extend_apply _ γ⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Redeem
