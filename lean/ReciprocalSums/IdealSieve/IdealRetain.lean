import ReciprocalSums.IdealSieve.IdealTail

/-! At every cutoff, ideals supported on sufficiently large prime norms retain
    a fixed positive proportion of the harmonic mass uniformly in the norm bound. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

def Usable (B : ℕ) (P : Ideals K) : Prop :=
  Prime P ∧ (absNorm P).Prime ∧ B < absNorm P

def Good (B : ℕ) (I : Ideals K) : Prop :=
  I ≠ 0 ∧ ∀ P : Ideals K, Prime P → P ∣ I → Usable B P

def cleanBall (K : Type*) [Field K] [NumberField K] (B : ℕ) (X : ℝ) :
    Finset (Ideals K) := (ball K X).filter (Good B)

theorem below_le {P : Ideals K} (h : Prime P) : below P ≤ absNorm P := by
  have : P.IsPrime := isPrime_of_prime h
  rw [← below_pow h]
  exact le_self_pow₀ (below_prime h).one_lt.le (inertiaDeg_pos P ℤ).ne'

theorem retain_mass (K : Type*) [Field K] [NumberField K] (B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, mass K X ≤ C * total (cleanBall K B X) := by
  let r := Module.finrank ℤ (𝓞 K)
  let M := B + 2*r + 1
  have hM : 0 < M := Nat.succ_pos _
  have hb : B ≤ M := by unfold M; omega
  let L := (M+1) * r
  refine ⟨2 * (2:ℝ)^L, by positivity, ?_⟩
  intro X
  let s := ball K X
  let large := s.filter (fun P ↦ Prime P ∧ M < below P ∧ ¬ (absNorm P).Prime)
  let small := s.filter (fun P ↦ Prime P ∧ below P ≤ M)
  have hs : ClosedUnderDiv s := ball_closed X
  have hl : ∀ P ∈ large, Prime P ∧ M < below P ∧ ¬ (absNorm P).Prime :=
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have ht : ∀ P ∈ small, Prime P ∧ below P ≤ M :=
    fun _ hp ↦ (Finset.mem_filter.mp hp).2
  have htail : total large ≤ 1/2 := by
    refine (large_tail hM hl).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (Nat.cast_pos.mpr hM) (by norm_num), one_mul]
    change (r:ℝ)*2 ≤ M
    exact_mod_cast (show r*2 ≤ M by unfold M; omega)
  have hd : total s ≤ 2 * total (avoid s large) := by
    have h1 := loss_large hs (t := large) (fun P hp ↦ (hl P hp).1)
    have h2 := mul_le_mul_of_nonneg_right htail (total_nonneg s)
    linarith
  have hc : small.card ≤ L := card_small ht
  have hclean : avoid (avoid s large) small ⊆ cleanBall K B X := by
    intro I hi
    obtain ⟨hI, hsm⟩ := mem_avoid.mp hi
    obtain ⟨hsI,hlg⟩ := mem_avoid.mp hI
    refine Finset.mem_filter.mpr ⟨hsI,((mem_ball K).mp hsI).1, ?_⟩
    intro P hp hdvd
    have hPs := hs I hsI P hdvd
    have hpm : M < below P := lt_of_not_ge fun h ↦
      hsm P (Finset.mem_filter.mpr ⟨hPs,hp,h⟩) hdvd
    refine ⟨hp, ?_, (hb.trans_lt hpm).trans_le (below_le hp)⟩
    by_contra h
    exact hlg P (Finset.mem_filter.mpr ⟨hPs,hp,hpm,h⟩) hdvd
  have ht' := loss_small (avoid_closed hs large) (t := small) (fun P hp ↦ (ht P hp).1)
  refine hd.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (ht'.trans ?_) (by norm_num)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc) (total_mono hclean)
    (total_nonneg _) (by positivity)

end ReciprocalSums.Frobenius
