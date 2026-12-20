import ReciprocalSums.ComplexMultiplication.CMAgrees
import ReciprocalSums.Descent.Euler

/-! The residual depletion has the same exact order as the product
constructed from actual Galois Frobenius exponents. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CMCharacters
open NumberField Ideal ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups ReciprocalSums.TateModule ReciprocalSums.OnePlace ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (WithEis tame tame_odd depleteBoth)
open ReciprocalSums.EllipticCurves.Horizontal PowerSeries
open scoped Classical

variable {L : Type} [Field L] [NumberField L] [Algebra.IsQuadraticExtension ℤ (𝓞 L)]
  {d N q : ℕ} [hd : Fact d.Prime] [hq : Fact q.Prime] {χ : Quad ℚ}
  {X : WithEis L d N q} {b : ℕ → ℤ_[2]} {φ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
  {k : Type} [Field k] [CharP k 2] (ρ : ℤ_[2] →+* k)

theorem marked_agrees (hχ : Cuts (-(d:ℚ)) χ)
    (hm : d%16=7) (hsel : Selected d (tame N))
    (hu : ∀ y : 𝓞 L, IsUnit y → y=1 ∨ y= -1) (hb : X.Marked b)
    (hv : Visible (cutGroup χ) (tame N) φ)
    {r : ℕ} (hr : r∈tame N) {g : cutGroup χ} (hg : AbsoluteFrob r g.val) :
    Agrees (b r) (φ g).toAdd := by
  have : Fact r.Prime := ⟨(Nat.mem_primeFactors.mp (Finset.mem_erase.mp hr).2).1⟩
  obtain ⟨_,P,_,ht,_⟩ := hb r hr
  exact parameter_agrees P hχ hd.out hm hsel hr X.odd hu ht hv hg

theorem marked_order (hχ : Cuts (-(d:ℚ)) χ)
    (hm : d%16=7) (hsel : Selected d (tame N))
    (hu : ∀ y : 𝓞 L, IsUnit y → y=1 ∨ y= -1) (hb : X.Marked b)
    (hv : Visible (cutGroup χ) (tame N) φ)
    {f : ℕ → cutGroup χ} (hf : ∀ r ∈ tame N, AbsoluteFrob r (f r).val)
    {F G : PowerSeries k} (hF : constantCoeff F=ρ (-X.S.L))
    (hG : constantCoeff G=ρ (-X.S.L)) :
    order (depleteBoth ρ N b F G) =
      order (arithmetic ρ (tame N) (fun r => (φ (f r)).toAdd)) := by
  have ht (r : ℕ) (hr : r∈tame N) :=
    marked_agrees hχ hm hsel hu hb hv hr (hf r hr)
  have hn (r : ℕ) (hr : r∈tame N) : (φ (f r)).toAdd≠0 := (ht r hr).2.1
  rw [WithEis.order_deplete ρ hb hF hG,arithmetic_order ρ hn]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic.index_exact (ht r hr).1,
    (ht r hr).2.2.2.1]

omit [CharP k 2] in
theorem same_factor {F G : PowerSeries k} (he : order F=order G) :
    ∃ u : (PowerSeries k)ˣ, F=G*u.val := by
  by_cases hg : G=0
  · rw [hg,order_zero] at he
    exact ⟨1,by rw [hg,order_eq_top.mp he,zero_mul]⟩
  have hf : F≠0 := by
    intro e
    rw [e,order_zero] at he
    exact hg (order_eq_top.mp he.symm)
  obtain ⟨a,ha⟩ := isUnit_divided_by_X_pow_order hf
  obtain ⟨b,hb⟩ := isUnit_divided_by_X_pow_order hg
  have hF : PowerSeries.X^F.order.toNat * a.val=F := by
    rw [ha,X_pow_order_mul_divXPowOrder]
  have hG : PowerSeries.X^G.order.toNat * b.val=G := by
    rw [hb,X_pow_order_mul_divXPowOrder]
  exact ⟨b⁻¹*a,by rw [←hG,Units.val_mul,←mul_assoc,mul_assoc _ b.val,Units.mul_inv,
    mul_one,←he,hF]⟩

end ReciprocalSums.CMCharacters
