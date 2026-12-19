import ReciprocalSums.DescentConditions.CrossDOrbit

/-! Uniform control of the dyadic log, with an odd multiplier allowed to
depend on the point.  All comparisons refer to the given doubling limit. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver FiveTermTwo WeierstrassCurve
open ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 420000
local notation "F" => ℚ_[2]
variable {m x y : F}

open Filter
open scoped Topology
local notation "C" => ℂ_[2]
local notation "j₂" => (algebraMap ℚ_[2] ℂ_[2])

theorem Stiff.small_ball (hm : Stiff m) {P:Points m} (hP:Far P) :
    Tube.ball (1/2) (liftC m P) ∧ (qspot P=0 ↔ P=0) := by
  cases P with
  | zero => exact ⟨Tube.zero_in (by norm_num),iff_of_true rfl rfl⟩
  | some x y h =>
    change 4≤‖x-1‖ at hP
    have hX : ‖x‖=‖x-1‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show x-(x-1)=1 by ring,norm_one];linarith
    have hM : ‖x-m‖=‖x-1‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [show x-m-(x-1)=1-m by ring];linarith [hm.small]
    have he := congrArg norm (equation.mp h.1)
    rw [norm_pow,norm_mul,norm_mul,hX,hM] at he
    have hl : 2*‖x-1‖≤‖y‖ := by
      nlinarith only [hP,he,mul_le_mul_of_nonneg_right hP (sq_nonneg ‖x-1‖),norm_nonneg y]
    have hv : ‖y-(x-1)‖=‖y‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [sub_right_comm,sub_self,zero_sub,norm_neg];linarith
    have hx : x-1≠0 := norm_ne_zero_iff.mp (by linarith)
    have ht : y-(x-1)≠0 := norm_ne_zero_iff.mp (by linarith)
    refine ⟨⟨?_,?_⟩,iff_of_false (div_ne_zero (neg_ne_zero.mpr hx) ht) (by intro h;cases h)⟩
    · change (j₂ y-(j₂ x-1)≠0 ∧ ‖(-1:C)/(j₂ y-(j₂ x-1))‖≤1)
      rw [show j₂ y-(j₂ x-1)=j₂ (y-(x-1)) by rw [map_sub,map_sub,map_one],
        norm_div,norm_neg,norm_one,jnorm,hv]
      exact ⟨(map_ne_zero j₂).mpr ht,by rw [div_le_iff₀ (by linarith)];linarith⟩
    rw [←at_spot,jnorm,qspot,norm_div,norm_neg,hv,
      div_le_iff₀ (by linarith)]
    linarith

theorem Stiff.close_C (hm : Stiff m) : ‖1-j₂ m‖≤1/4 := by
  rw [show 1-j₂ m=j₂ (1-m) by simp,jnorm]
  linarith [hm.small]

/-- The same log for all extensions of the actual local limit. -/
def Matches (L : Points m →+ F) : Prop :=
  ∀ G:Points (j₂ m) →+ C, (∀ P, Tube.ball 1 P →
    Tendsto (Tube.sectionAt P) atTop (𝓝 (G P))) →
    ∀ P, j₂ (L P)=G (liftC m P)

theorem Stiff.entry (hm : Stiff m) (P : Points m) :
    ∃ k : ℕ, Odd k ∧ Tube.ball 1 (liftC m (((4:ℕ)*k) • P)) := by
  obtain ⟨k,hk,hf⟩ := hm.far_odd P
  obtain ⟨⟨ha,hb⟩,_⟩ := hm.small_ball hf
  refine ⟨k,hk,?_⟩
  rw [mul_smul]
  exact ⟨ha,hb.trans (by norm_num)⟩

theorem Stiff.exists_log (hm : Stiff m) :
    ∃ L : Points m →+ F, Matches L := by
  have hi : Isometry j₂ := by
    refine isometry_iff_dist_eq.mpr (fun x y=>?_)
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact jnorm (x-y)
  obtain ⟨G,hG⟩ := Tube.extend hm.close_C
  have hq (P:Points m) : ∃ a:F, j₂ a=G (liftC m P) := by
    obtain ⟨k,hk,hb⟩ := hm.entry P
    let j := 4*k
    have hj : j ≠ 0 := mul_ne_zero (by norm_num) (by obtain ⟨v,hv⟩ := hk; omega)
    have hx : G (liftC m (j • P))∈Set.range j₂ := by
      refine hi.isClosedEmbedding.isClosed_range.mem_of_tendsto (hG _ hb).1 ?_
      refine Eventually.of_forall (fun n=>⟨qspot ((2:ℕ)^n • (j • P))/(2:F)^n,?_⟩)
      change j₂ (_/(2:F)^n) = Tube.spot _ / (2:C)^n
      rw [map_div₀,at_spot,map_pow,map_ofNat,map_nsmul]
    obtain ⟨a,ha⟩ := hx
    rw [map_nsmul,map_nsmul,nsmul_eq_mul] at ha
    exact ⟨a/j,by rw [map_div₀,ha,map_natCast,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hj)]⟩
  choose f hf using hq
  let L : Points m →+ F :=
    { toFun := f
      map_zero' := hi.injective (by rw [hf,map_zero,map_zero,map_zero])
      map_add' := fun P Q=>hi.injective (by rw [hf,map_add,map_add,map_add,hf,hf]) }
  refine ⟨L,?_⟩
  intro W hW P
  obtain ⟨k,hk,hb⟩ := hm.entry P
  have he := tendsto_nhds_unique (hG _ hb).1 (hW _ hb)
  have hj : 4*k ≠ 0 := mul_ne_zero (by norm_num) (by obtain ⟨v,hv⟩ := hk; omega)
  rw [map_nsmul,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul] at he
  exact (hf P).trans (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hj) he)

variable {L : Points m →+ F}

theorem Matches.small_norm (hl : Matches L) (hm : Stiff m) {P : Points m}
    (hp : Tube.ball (1/2) (liftC m P)) : ‖L P‖=‖qspot P‖ := by
  obtain ⟨G,hG⟩ := Tube.extend hm.close_C
  have h₀ := (hG _ ⟨hp.1,hp.2.trans (by norm_num)⟩).2
  rw [← hl G (fun Q h => (hG Q h).1),←at_spot,←map_sub,jnorm,jnorm] at h₀
  have hb := hp.2
  rw [←at_spot,jnorm] at hb
  by_cases hz : qspot P=0
  · rw [hz,sub_zero,norm_zero] at h₀
    rw [hz,norm_zero]
    exact le_antisymm (by linarith) (norm_nonneg _)
  apply Padic.norm_eq_of_norm_sub_lt_right
  nlinarith [norm_pos_iff.mpr hz]

theorem Matches.norm (hl : Matches L) (hm : Stiff m) (P : Points m) :
    ‖L P‖≤2 ∧ (L P=0 → ∃ k:ℕ, Odd k ∧ (4:ℕ) • (k • P)=0) := by
  obtain ⟨k,hk,hf⟩ := hm.far_odd P
  obtain ⟨hb,hz⟩ := hm.small_ball hf
  have ha := hl.small_norm hm hb
  have h₁ := hb.2
  rw [←at_spot,jnorm] at h₁
  have hk' : ‖(k:F)‖=1 := Padic.norm_natCast_eq_one_iff.mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h=>Nat.not_even_iff_odd.mpr hk (even_iff_two_dvd.mpr h)))
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,
    norm_mul,norm_mul,hk',norm_four] at ha
  refine ⟨by linarith,fun h=>⟨k,hk,hz.mp ?_⟩⟩
  rw [h,norm_zero] at ha
  exact norm_eq_zero.mp (by linarith)

end ReciprocalSums.CrossDyad
