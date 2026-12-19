import ReciprocalSums.IdealSieve.IdealLift
import ReciprocalSums.IdealSieve.IdealHarmonic

/-! Two disjoint lifts preserving prime norms would force quadratic
    growth of the harmonic mass on geometric scales. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField Filter
open scoped Classical
variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
variable {B : ℕ} {ι : 𝓞 F →+* 𝓞 K} {L R : Ideals F → Ideals K}

theorem mass_pairs (hl : ∀ P, Usable B P → IsLift ι P (L P))
    (hr : ∀ P, Usable B P → IsLift ι P (R P))
    (hne : ∀ P, Usable B P → L P ≠ R P) (X : ℝ) :
    total (cleanBall F B X) ^ 2 ≤ mass K (X^2) := by
  let s := cleanBall F B X
  have hgood : ∀ I ∈ s, Good B I := fun _ hi ↦ (Finset.mem_filter.mp hi).2
  have hbound : ∀ I ∈ s, (absNorm I:ℝ) ≤ X :=
    fun _ hi ↦ ((mem_ball F).mp (Finset.mem_filter.mp hi).1).2
  have hrec : ∀ z ∈ s ×ˢ s, decode ι L (encode L R z) = z.1 ∧
      decode ι R (encode L R z) = z.2 := by
    rintro ⟨I,J⟩ hz
    obtain ⟨hI,hJ⟩ := Finset.mem_product.mp hz
    refine ⟨decode_encode hl hr hne (hgood _ hI) (hgood _ hJ), ?_⟩
    have he : encode L R (I,J) = encode R L (J,I) := mul_comm _ _
    rw [he]
    exact decode_encode hr hl (fun P hp ↦ (hne P hp).symm) (hgood _ hJ) (hgood _ hI)
  have hinj : Set.InjOn (encode L R) ↑(s ×ˢ s) := by
    intro x hx y hy he
    exact Prod.ext ((hrec x hx).1.symm.trans
        ((congrArg (decode ι L) he).trans (hrec y hy).1))
      ((hrec x hx).2.symm.trans ((congrArg (decode ι R) he).trans (hrec y hy).2))
  have hsub : (s ×ˢ s).image (encode L R) ⊆ ball K (X^2) := by
    intro Q hQ
    obtain ⟨⟨I,J⟩,hz,rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hI,hJ⟩ := Finset.mem_product.mp hz
    refine (mem_ball K).mpr ⟨mul_ne_zero (lift_ne_zero hl (hgood I hI))
      (lift_ne_zero hr (hgood J hJ)), ?_⟩
    change (absNorm (liftIdeal L I * liftIdeal R J) : ℝ) ≤ _
    rw [map_mul, norm_lift hl (hgood I hI), norm_lift hr (hgood J hJ), Nat.cast_mul, sq]
    exact mul_le_mul (hbound I hI) (hbound J hJ) (by positivity)
      (le_trans (Nat.cast_nonneg _) (hbound I hI))
  refine le_trans ?_ (total_mono hsub)
  change total s ^ 2 ≤ _
  unfold total
  rw [sq, Finset.sum_mul_sum, Finset.sum_image hinj, Finset.sum_product]
  refine le_of_eq (Finset.sum_congr rfl ?_)
  intro I hI
  refine Finset.sum_congr rfl ?_
  intro J hJ
  change weight I * weight J = weight (liftIdeal L I * liftIdeal R J)
  rw [weight_mul]
  unfold weight
  rw [norm_lift hl (hgood I hI), norm_lift hr (hgood J hJ)]

private theorem no_quad {c b m : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (h : ∀ n : ℕ, ((n:ℝ)*c)^2 ≤ (2*(n:ℝ)+1)*b + m) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((3*b+m)/c^2))
  have hn1 := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 := (div_lt_iff₀ (by positivity : 0 < c^2)).mp
    (lt_of_le_of_lt (le_max_right _ _) hn)
  have hx := mul_lt_mul_of_pos_left hn2 (show (0:ℝ) < n by linarith)
  linarith [h n, mul_le_mul_of_nonneg_right hn1.le hb,
    mul_le_mul_of_nonneg_right hn1.le hm]

theorem exists_unsplit (ι : 𝓞 F →+* 𝓞 K) (B : ℕ) :
    ∃ P, Usable B P ∧ ¬ ∃ Q R, IsLift ι P Q ∧ IsLift ι P R ∧ Q ≠ R := by
  by_contra h
  have h' : ∀ P, Usable B P → ∃ Q R, IsLift ι P Q ∧ IsLift ι P R ∧ Q ≠ R :=
    fun P hp ↦ by_contradiction (fun hn ↦ h ⟨P,hp,hn⟩)
  choose! L R hpair using h'
  obtain ⟨C,hC,hret⟩ := retain_mass F B
  obtain ⟨D,⟨hD,a,_,ha,_,hf⟩,_,_,b,_,hb,hk⟩ :=
    ((geometric_bounds F).and (geometric_bounds K)).exists
  apply no_quad (div_pos ha hC) hb.le (mass_nonneg K D)
  intro n
  let X := D^(n+1)
  have hpair' : total (cleanBall F B X) ^ 2 ≤ mass K (X^2) :=
    mass_pairs (L := L) (R := R) (ι := ι) (fun P hp ↦ (hpair P hp).1)
      (fun P hp ↦ (hpair P hp).2.1) (fun P hp ↦ (hpair P hp).2.2) X
  have hlin : (n:ℝ) * (a/C) ≤ total (cleanBall F B X) := by
    rw [← mul_div_assoc, div_le_iff₀ hC, mul_comm _ C]
    exact ((hf n).1).trans (hret X)
  refine (pow_le_pow_left₀ (by positivity) hlin 2).trans (hpair'.trans ?_)
  have hk' := (hk (2*n+1)).2
  have he : X^2 = D^(2*n+1+1) := by
    unfold X
    rw [← pow_mul, show (n+1)*2 = 2*n+1+1 by omega]
  rw [he]
  simpa using hk'

end ReciprocalSums.Frobenius
