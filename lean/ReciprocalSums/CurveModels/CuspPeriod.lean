import ReciprocalSums.CurveModels.CuspShape

/-! No auxiliary cuspidality assumption: if the assigned Eichler
primitive really has periods in the marked lattice on Gamma0(N), the
parabolic periods vanish. Only one congruent prime and positivity of the
finite point count are used; even Hasse's bound is not required. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.ModularForms.Cusp
open UpperHalfPlane PeriodPair Filter ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Center.Receiver.CM ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing
open scoped MatrixGroups Classical

variable {N q : ℕ} {F : ℍ → ℂ} {L : PeriodPair}

def Periods (N : ℕ) (L : PeriodPair) (F : ℍ → ℂ) : Prop :=
  ∀ g : SL(2,ℤ), (N:ℤ) ∣ g 1 0 → ∀ z : ℍ, F (g • z) - F z ∈ L.lattice

def base : ℍ := ⟨Complex.I,by simp⟩

theorem fixed_difference (hf : Continuous F) (hp : Periods N L F)
    (g : SL(2,ℤ)) (hg : (N:ℤ) ∣ g 1 0) :
    ∃ c : ℂ, ∀ z : ℍ, F (g • z) = F z + c := by
  let ψ (z : ℍ) : L.lattice := ⟨F (g • z) - F z,hp g hg z⟩
  have hc : Continuous (fun z : ℍ => g • z) :=
    continuous_const_smul (g : GL (Fin 2) ℝ)
  have hψ : Continuous ψ :=
    ((hf.comp hc).sub hf).subtype_mk _
  refine ⟨ψ base,fun z => ?_⟩
  have hd : F (g • z) - F z = (ψ base:ℂ) :=
    congrArg Subtype.val (hψ.isConst_of_preconnectedSpace z base)
  exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)

def tau (N : ℕ) := make 1 (N:ℤ) 0 1 (by ring)

theorem tau_action (N : ℕ) (z : ℍ) : tau N • z = shift N z := by
  apply UpperHalfPlane.ext
  rw [tau,mob_make,coe_shift]
  simp

theorem parabolic_level (γ : SL(2,ℤ)) (N : ℕ) :
    (N:ℤ) ∣ ((γ*tau N)*γ⁻¹) 1 0 := by
  rw [row]
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change (N:ℤ) ∣ (γ 1 0 * 1 + γ 1 1 * 0)*γ 1 1 -
    (γ 1 0 * (N:ℤ) + γ 1 1 * 1)*γ 1 0
  exact ⟨-(γ 1 0)^2,by ring⟩

theorem add_period (hf : Continuous F) (hp : Periods N L F) (γ : SL(2,ℤ)) :
    ∃ c : ℂ, ∀ (k : ℕ) (z : ℍ), F (γ • shift (k*N) z) - F (γ • z) = (k:ℂ)*c := by
  obtain ⟨c,hc⟩ := fixed_difference hf hp _ (parabolic_level γ N)
  have h (z : ℍ) : F (γ • shift N z) = F (γ • z) + c := by
    have he := hc (γ • z)
    rw [mul_smul,inv_smul_smul,mul_smul,tau_action] at he
    exact he
  refine ⟨c,fun k z => ?_⟩
  induction k with
  | zero =>
    have e : shift 0 z = z := by apply UpperHalfPlane.ext; simp [coe_shift]
    simp [e]
  | succ k ih =>
    rw [Nat.succ_mul,shift_add,h,Nat.cast_succ]
    linear_combination ih

def step (q : ℕ) [Fact q.Prime] (z : ℍ) (i : Option (Fin q)) : ℍ :=
  ⟨branch q z i,branch_pos z i⟩

theorem branch_difference [Fact q.Prime] (hq : (N:ℤ) ∣ (q:ℤ)-1)
    (hf : Continuous F) (hp : Periods N L F) (γ : SL(2,ℤ)) {c : ℂ}
    (hc : ∀ (k : ℕ) (z : ℍ), F (γ • shift (k*N) z) - F (γ • z) = (k:ℂ)*c)
    (i : Option (Fin q)) (z : ℍ) :
    F (step q (γ • shift (q*N) z) i) - F (step q (γ • z) i) =
      (((mult q γ i)^2:ℕ):ℂ)*c := by
  obtain ⟨κ,J,hκ,he,ht⟩ := shape hq γ i
  obtain ⟨e,he'⟩ := fixed_difference hf hp _ hκ
  have h (w : ℍ) : F (step q (γ • w) i) = F (γ • J w)+e := by
    have hx : step q (γ • w) i = κ • J w := UpperHalfPlane.ext (he w)
    have hy := he' (γ • J w)
    rw [mul_smul,inv_smul_smul] at hy
    rw [hx,hy]
  rw [h,h,add_sub_add_right_eq_sub,ht,hc]

theorem vanishing [Fact q.Prime] (hq : (N:ℤ) ∣ (q:ℤ)-1)
    (hf : Continuous F) (hp : Periods N L F) (a : ℤ) (ha : a < (q:ℤ)+1)
    (hh : ∀ z : ℍ, (∑ i, F (step q z i)) = (a:ℂ)*F z)
    (γ : SL(2,ℤ)) (z : ℍ) : F (γ • shift N z) = F (γ • z) := by
  obtain ⟨c,hc⟩ := add_period hf hp γ
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl
    (fun i _ => branch_difference hq hf hp γ hc i z)
  rw [Finset.sum_sub_distrib,hh,hh,← mul_sub,hc,← Finset.sum_mul,← Nat.cast_sum,← mul_assoc] at h
  have hd : (a:ℂ) * q ≠ ((∑ i, (mult q γ i)^2:ℕ):ℂ) := by
    have hle : (q:ℤ)*q + q ≤ ((∑ i, (mult q γ i)^2:ℕ):ℤ) := by
      exact_mod_cast large_sum q γ
    have hlt : a*q < ((∑ i, (mult q γ i)^2:ℕ):ℤ) := by
      have hpos : (0:ℤ)<q := by exact_mod_cast (Fact.out:q.Prime).pos
      exact lt_of_lt_of_le (by nlinarith) hle
    exact_mod_cast hlt.ne
  have he : c = 0 := by
    by_contra hn
    exact hd (mul_right_cancel₀ hn h)
  apply sub_eq_zero.mp
  simpa [he] using hc 1 z

theorem cusp_period (m : ℚ) {b : ℕ → ℤ} {c : ℂ} (hN : 1<N) (hb : Allow N b)
    (hp : Periods N L (fun z => arg m N b c ↑z)) (γ : SL(2,ℤ)) (z : ℍ) :
    arg m N b c ↑(γ • shift N z) = arg m N b c ↑(γ • z) := by
  obtain ⟨q,hq,hqN,h⟩ := Nat.exists_prime_gt_modEq_one (k:=N) N (show N≠0 by omega)
  let : Fact q.Prime := ⟨hq⟩
  have hd : (N:ℤ) ∣ (q:ℤ)-1 := by simpa using Nat.modEq_iff_dvd.mp h.symm
  have hn : ¬ q∣N := Nat.not_dvd_of_pos_of_lt (by omega) hqN
  have ht : pointTrace m q < (q:ℤ)+1 := by
    unfold pointTrace
    exact sub_lt_self _ (by exact_mod_cast pointCount_pos m q)
  have hf : Continuous (fun z : ℍ => arg m N b c ↑z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (arg_holo m hb c _ z.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
  refine vanishing hd hf hp _ ht ?_ γ z
  intro w
  change (∑ i, c * eichler m N b (branch q ↑w i)) = _ * (c*eichler m N b w)
  rw [← Finset.mul_sum,hecke m hb hn]
  ring

end ReciprocalSums.ModularForms.Cusp
