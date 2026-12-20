import ReciprocalSums.PrimeValues.PrimeCount

/-! All sufficiently fresh approximations to this one real
involution satisfy the integer point-trace divisibility. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.TateModule
open scoped Classical
variable {m ε : ℚ} {K p L ℓ n : ℕ} {χ : Quad ℚ}
    {U : Axes (Geom m)} {τ g : Γ ℚ}

structure Counted (U : Axes (Geom m)) (χ : Quad ℚ) (τ : Γ ℚ)
    (p a L ℓ : ℕ) (g : Γ ℚ) : Prop extends Auxiliary U χ τ p a L ℓ g where
  good : letI : Fact ℓ.Prime := ⟨prime⟩; (E (muBar m ℓ)).Δ≠0
  exactOrder : letI : Fact ℓ.Prime := ⟨prime⟩
               ∃ Q : Points (muBar m ℓ), addOrderOf Q=2^a
  size : letI : Fact ℓ.Prime := ⟨prime⟩; 2^a ∣ pointCount m ℓ
  traceDvd : letI : Fact ℓ.Prime := ⟨prime⟩; (2^a:ℤ) ∣ pointTrace m ℓ

theorem RealConj.count_bound (ht : RealConj τ) (s : Sample K ε m) (n L : ℕ) :
    ∃ B : ℕ, ∀ {U : Axes (Geom m)} {χ : Quad ℚ} {p ℓ : ℕ} {g : Γ ℚ},
      Auxiliary U χ τ p (n+1) B ℓ g → Counted U χ τ p (n+1) L ℓ g := by
  obtain ⟨P,hP,hn,hz⟩ := ht.primitive s n
  refine ⟨max L (max (modelBound m) (chainBound n P)),?_⟩
  intro U χ p ℓ g aux
  let _ : Fact ℓ.Prime := ⟨aux.prime⟩
  obtain ⟨hl,hb⟩ := max_lt_iff.mp aux.fresh
  have hf := (close_action aux.close P hz).trans hP
  obtain ⟨hd,Q,hQ⟩ := prime_order s.gates.1.ne' s.gates.2.1.ne aux.frob hf hn hz hb
  obtain ⟨hc,ha⟩ := order_divides hQ (dvd_trans (pow_dvd_pow 2 (Nat.le_succ (n+1))) aux.minus)
  exact ⟨{ aux with fresh:=hl },hd,⟨Q,hQ⟩,hc,ha⟩

end ReciprocalSums.EllipticCurves.TateImage
