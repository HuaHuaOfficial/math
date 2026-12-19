import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation

set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset ReciprocalSums.MeanValues.Cube ReciprocalSums.Diophantine.CubeDensity
open scoped Classical
noncomputable section
namespace ReciprocalSums.FourierEstimates

private theorem verts :
    (univ : Finset (Vertex 2)) =
      {![false,false], ![true,true], ![true,false], ![false,true]} := by
  ext v
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  cases h0 : v 0 <;> cases h1 : v 1
  · left; funext i; fin_cases i <;> simp [h0,h1]
  · right; right; right; funext i; fin_cases i <;> simp [h0,h1]
  · right; right; left; funext i; fin_cases i <;> simp [h0,h1]
  · right; left; funext i; fin_cases i <;> simp [h0,h1]

theorem prod_two (f : ℤ → ℝ) (z : Point 2 ℤ) :
    cubeProd f z = f z.1 * f (z.1+(z.2 0+z.2 1)) * f (z.1+z.2 0) * f (z.1+z.2 1) := by
  rw [cubeProd,verts,prod_insert (by decide),prod_insert (by decide),
    prod_insert (by decide),prod_singleton]
  simp [eval,Fin.sum_univ_two,mul_assoc]

theorem valid_two {H : ℕ} {z : Point 2 ℤ} :
    z ∈ valid 2 H ↔
    (1 ≤ z.1 ∧ z.1 ≤ H) ∧
    (1 ≤ z.1+(z.2 0+z.2 1) ∧ z.1+(z.2 0+z.2 1) ≤ H) ∧
    (1 ≤ z.1+z.2 0 ∧ z.1+z.2 0 ≤ H) ∧
    (1 ≤ z.1+z.2 1 ∧ z.1+z.2 1 ≤ H) := by
  have hall (p : Vertex 2 → Prop) : (∀ v, p v) ↔ (∀ v ∈ univ, p v) := by simp
  rw [mem_valid,between_iff,hall,verts]
  simp [eval,Fin.sum_univ_two]

theorem quad (H : ℕ) (f : ℤ → ℝ) :
    (∑ z ∈ valid 2 H, cubeProd f z) =
      ∑ a ∈ Ioc 0 H, ∑ b ∈ Ioc 0 H, ∑ c ∈ Ioc 0 H, ∑ d ∈ Ioc 0 H,
        if a+b=c+d then f a * f b * f c * f d else 0 := by
  let I := Ioc 0 H
  let W := (I ×ˢ (I ×ˢ (I ×ˢ I))).filter
    (fun p => p.1 + p.2.1 = p.2.2.1 + p.2.2.2)
  let V (z : Point 2 ℤ) :=
    (z.1.toNat,(z.1+(z.2 0+z.2 1)).toNat,(z.1+z.2 0).toNat,(z.1+z.2 1).toNat)
  trans ∑ p ∈ W, f p.1 * f p.2.1 * f p.2.2.1 * f p.2.2.2
  · apply sum_bij (fun z _ => V z)
    · intro z hz
      rw [valid_two] at hz
      simp only [W, V, I, mem_filter,mem_product,mem_Ioc]
      omega
    · intro z hz w hw he
      rw [valid_two] at hz hw
      simp only [V,Prod.mk.injEq] at he
      apply Prod.ext
      · omega
      · funext i
        fin_cases i <;> simp <;> omega
    · rintro ⟨a,b,c,d⟩ hp
      simp only [W,I,mem_filter,mem_product,mem_Ioc] at hp
      refine ⟨((a:ℤ), ![(c:ℤ)-a,(d:ℤ)-a]), ?_, ?_⟩
      · rw [valid_two]
        simp
        omega
      · simp [V]
        omega
    · intro z hz
      rw [valid_two] at hz
      rw [prod_two]
      dsimp [V]
      rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
          Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
  · simp only [W,I,sum_filter,sum_product]

end ReciprocalSums.FourierEstimates
end

-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
