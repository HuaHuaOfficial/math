import ReciprocalSums.Frobenius.FrobAbsolute
import ReciprocalSums.Descent.TateModules.TateValuation

/-! Build the residue map for the specified 2-adic embedding.
This is not an arbitrary choice of a place over two. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open ReciprocalSums.Frobenius IsLocalRing Tate
open scoped NNReal

theorem integral_two (e:AA→+*ℂ_[2]) (a:ZI) :
    ‖e (algebraMap ZI AA a)‖ ≤ 1 := by
  let v : Valuation ℂ_[2] ℝ≥0 := NormedField.valuation
  have ht : IsIntegral ℤ (algebraMap ZI AA a) := a.property
  change v (e (algebraMap ZI AA a)) ≤ 1
  exact (Valuation.integer.integers v).isIntegral_iff_v_le_one.mp
    (IsIntegral.map_of_comp_eq (algebraMap ℤ v.integer) e (Subsingleton.elim _ _) ht)

theorem residue_two (σ:ℂ→+*ℂ_[2]) (ιc:AA→+*ℂ) :
    ∃ (K:Type) (_:Field K) (_:CharP K 2) (ρ:ZI→+*K),
    ∀a:ZI,ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1 := by
  let v : Valuation ℂ_[2] ℝ≥0 := NormedField.valuation
  let V := v.valuationSubring
  let e := (σ.comp ιc).comp (algebraMap ZI AA)
  let t : ZI→+*V := {
    toFun a := ⟨e a,integral_two (σ.comp ιc) a⟩
    map_zero' := Subtype.ext (map_zero e)
    map_one' := Subtype.ext (map_one e)
    map_add' a b := Subtype.ext (map_add e a b)
    map_mul' a b := Subtype.ext (map_mul e a b) }
  let K := ResidueField V
  let ρ := (residue V).comp t
  have he (a:ZI) : ρ a=0 ↔ ‖σ (ιc (algebraMap ZI AA a))‖<1 := by
    change residue V (t a)=0 ↔ _
    rw [residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (v:=v)
  have h₂ : ρ 2=0 := by
    apply (he _).mpr
    rw [map_ofNat,map_ofNat,map_ofNat,two_norm]
    norm_num
  have hc : CharP K 2 := by
    apply (CharP.charP_iff_prime_eq_zero (R:=K) Nat.prime_two).mpr
    simpa only [map_ofNat,Nat.cast_ofNat] using h₂
  exact ⟨K,inferInstance,hc,ρ,he⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
