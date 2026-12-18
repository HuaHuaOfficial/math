import DotsPrimeOrder

/-! CP218. Genuine finite point counts over the prime field, with
the order of a fixed geometric torsion point detected therein. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer G5.AstraFrob WeierstrassCurve
open scoped Classical
variable {ℓ : ℕ} [Fact ℓ.Prime] {m : ℚ} {σ : Γ ℚ}

theorem prime_points_finite (u : ZMod ℓ) : Finite (Points u) := by
  let f : Points u → Option (ZMod ℓ × ZMod ℓ)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective f
  intro P Q
  cases P <;> cases Q <;> simp [f]

def pointCount (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : ℕ :=
  Nat.card (Points (muBar m ℓ))
def pointTrace (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : ℤ :=
  (ℓ:ℤ)+1-pointCount m ℓ

theorem pointCount_pos (m : ℚ) (ℓ : ℕ) [Fact ℓ.Prime] : 0<pointCount m ℓ := by
  let _ := prime_points_finite (muBar m ℓ)
  exact Nat.card_pos

theorem prime_order (hm : m≠0) (hl : m≠1) (hσ : AbsoluteFrob ℓ σ)
    {P : Geom m} (hf : act m σ P=P) {n : ℕ}
    (hn : (2^n:ℕ) • P≠0) (hz : (2^(n+1):ℕ) • P=0)
    (hb : max (modelBound m) (chainBound n P)<ℓ) :
    (E (muBar m ℓ)).Δ≠0 ∧ ∃ Q : Points (muBar m ℓ), addOrderOf Q=2^(n+1) := by
  obtain ⟨k,hk,hchar,ρ,h⟩ := materialize_place hσ
  obtain ⟨h₀,h₁⟩ := max_lt_iff.mp hb
  obtain ⟨hr,hd⟩ := h.model hm hl h₀
  obtain ⟨Q,hc⟩ := h.carry hr hd hf ((point_le_chain n P).trans_lt h₁)
  exact ⟨hd,Q,hc.order h hr hf h₁ hn hz⟩

theorem order_divides {n : ℕ} {Q : Points (muBar m ℓ)}
    (hq : addOrderOf Q=2^n) (hm : 2^n ∣ ℓ+1) :
    (2^n:ℕ) ∣ pointCount m ℓ ∧ (2^n:ℤ) ∣ pointTrace m ℓ := by
  have hd : (2^n:ℕ) ∣ pointCount m ℓ := hq ▸ addOrderOf_dvd_natCard Q
  exact ⟨hd,dvd_sub (by exact_mod_cast hm) (by exact_mod_cast hd)⟩

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.prime_order
#print axioms DotsCurve.TateImage.order_divides