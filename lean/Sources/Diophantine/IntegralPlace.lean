import DotsRed

/-! CP213. Simultaneous reduction of arbitrary Frobenius-fixed
algebraic coordinates, with forbidden rational primes explicitly
bounded before choosing Frobenius. -/
noncomputable section
namespace DotsCurve.TateImage
open AstraSelmer G5.AstraFrob NumberField
open scoped Classical

theorem denominator_exists (x : AA) : ∃ d : ℤ, d≠0 ∧ IsIntegral ℤ ((d:AA)*x) := by
  have h : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AA).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  simpa only [zsmul_eq_mul] using h.exists_integral_multiple

def denBound (x : AA) : ℕ := (denominator_exists x).choose.natAbs

variable {k : Type} [Field k] {ℓ : ℕ} [CharP k ℓ] {ρ : ZI →+* k}
    {σ : Γ ℚ} {x : AA} {u : ZMod ℓ}

def Residual (ℓ : ℕ) (σ : Γ ℚ) (ρ : ZI →+* k) : Prop :=
  ∀ a : ZI, ρ (σ • a)=(ρ a)^ℓ

theorem int_cast_large {d : ℤ} (hd : d≠0) (hb : d.natAbs < ℓ) : (d:k)≠0 := by
  intro hh
  have h := Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff k ℓ d).mp hh)
  rw [Int.natAbs_natCast] at h
  exact hb.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd)) h)

variable [Fact ℓ.Prime]

theorem Residual.specialize (h : Residual ℓ σ ρ) (hx : σ x=x) (hb : denBound x<ℓ) :
    ∃ u : ZMod ℓ, Red ρ x u := by
  let d := (denominator_exists x).choose
  obtain ⟨hd,hi⟩ := (denominator_exists x).choose_spec
  let a : ZI := ⟨(d:AA)*x,hi⟩
  have hf : σ • a=a := by
    apply RingOfIntegers.ext
    change σ ((d:AA)*x)=(d:AA)*x
    rw [map_mul,map_intCast,hx]
  have hf' : (ρ a)^ℓ=ρ a := by rw [←h a,hf]
  have hd' : (d:k)≠0 := int_cast_large hd hb
  have hp : ((d:k))^ℓ=(d:k) := map_intCast (frobenius k ℓ) d
  obtain ⟨u,hu⟩ := fixed_of_frobenius (p:=ℓ) (x:=ρ a/(d:k)) (by rw [div_pow,hf',hp])
  exact ⟨u,d,a,hd',rfl,by rw [hu,mul_div_cancel₀ _ hd']⟩

theorem Residual.inv (h : Residual ℓ σ ρ) (hx : σ x=x)
    (hb : denBound x⁻¹<ℓ) (hn : x≠0) (hr : Red ρ x u) :
    u≠0 ∧ Red ρ x⁻¹ u⁻¹ := by
  obtain ⟨_,hi⟩ := h.specialize (by rw [map_inv₀,hx]) hb
  exact hr.inv_of_ne hi hn

theorem materialize_place (hσ : AbsoluteFrob ℓ σ) :
    ∃ (K : Type) (_hK : Field K), CharP K ℓ ∧ ∃ ρ : ZI →+* K, Residual ℓ σ ρ := by
  obtain ⟨Q,hQ,hchar,hQσ⟩ := hσ
  let _ : Q.IsPrime := hQ
  let _ : CharP (ZI ⧸ Q) ℓ := hchar
  let e := algebraMap (ZI ⧸ Q) (FractionRing (ZI ⧸ Q))
  refine ⟨FractionRing (ZI ⧸ Q),inferInstance,
    CharP.of_ringHom_of_ne_zero e ℓ (Fact.out : ℓ.Prime).ne_zero,
    e.comp (Ideal.Quotient.mk Q),?_⟩
  intro a
  rw [RingHom.comp_apply,RingHom.comp_apply,hQσ,map_pow]

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.Residual.specialize
#print axioms DotsCurve.TateImage.materialize_place