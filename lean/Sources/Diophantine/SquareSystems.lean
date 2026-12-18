import DotsSwitchHeight
import DotsFiberComparison

/-! CP173. From integral switch systems in each actual height-one
localization to the cofinal arithmetic comparison. Vanishing
measure fibers require no switch system. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries IsLocalRing Switch

variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (maximalIdeal V) V]
    (h₂ : (2:V) ∈ maximalIdeal V) (ι : ℤ_[2] →+* V)

theorem AfterConstants.nonvanishing {n : ℕ} {x : Fiber V n} {B : Sheet V}
    (h : AfterConstants x (sampleAt h₂ n B)) (hb : sampleAt h₂ n B ≠ 0) : x ≠ 0 := by
  rintro rfl
  obtain ⟨W,ww,wn,wa,wf,ε,he⟩ := h
  rw [map_zero,mul_zero] at he
  have hd : bounded _ (0:PowerSeries (RootRing V n)) ∣ sampleAt h₂ n B := by
    apply bounded_reflects_dvd (S:=W)
    rw [map_zero,map_zero,zero_dvd_iff]
    exact he
  exact hb (by rwa [map_zero,zero_dvd_iff] at hd)

def SquareSystems (L : Sheet ℤ_[2]) (B : Sheet V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, sampleAt h₂ n B ≠ 0 →
    ∃ D p₀ : ArithmeticFiber n,
      AllHeights (sampleAt (two_mem two_adic_irreducible) n L) D p₀ ∧
      AfterConstants (arithmeticTo h₂ ι n (D * p₀^2)) (sampleAt h₂ n B)

theorem d2_of_systems {L : Sheet ℤ_[2]} {B : Sheet V}
    (hL : PowerSeries.map (residue ℤ_[2]) (constantCoeff L) ≠ 0)
    (hs : SquareSystems h₂ ι L B) : HorizontalD2 h₂ ι L B := by
  intro N
  obtain ⟨n,hn,h⟩ := hs N
  refine ⟨n,hn,fun hb => ?_⟩
  obtain ⟨D,p₀,hd,he⟩ := h hb
  have hp : D * p₀^2 ≠ 0 := fun hz =>
    AfterConstants.nonvanishing h₂ he hb (by rw [hz,map_zero])
  obtain ⟨hi,_,hu⟩ := fiber_arithmetic two_adic_irreducible n
  exact ⟨D,p₀,hd.d2 (sample_ne two_adic_irreducible n hL) hp,he⟩

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.AfterConstants.nonvanishing
#print axioms DotsCurve.Horizontal.d2_of_systems