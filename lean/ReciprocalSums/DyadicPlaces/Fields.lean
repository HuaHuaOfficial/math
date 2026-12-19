import ReciprocalSums.Diophantine.CommonDyadic

/-! The actual finite dyadic field quotients, with sections,
open kernels, contragredient complex conjugation, odd inertia
triviality, and a character compatible at every precision. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Horizontal TateImage
open ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic} {a : ℕ}

def project (θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic) (a : ℕ) :
    cutGroup χ →* Cyc a where
  toFun x := Multiplicative.ofAdd (ReciprocalSums.TateModule.digits a (θ x).toAdd)
  map_one' := by rw [map_one];simp
  map_mul' x y := by rw [map_mul];simp

theorem project_onto (h : Function.Surjective θ) (a : ℕ) :
    Function.Surjective (project θ a) := by
  intro z
  obtain ⟨x,hx⟩ := h (Multiplicative.ofAdd (z.toAdd.val:ℤ_[2]))
  refine ⟨x,?_⟩
  change Multiplicative.ofAdd (ReciprocalSums.TateModule.digits a (θ x).toAdd)=z
  rw [hx]
  change Multiplicative.ofAdd (ReciprocalSums.TateModule.digits a (z.toAdd.val : ℤ_[2]))=z
  rw [map_natCast,ZMod.natCast_zmod_val]
  rfl

theorem project_open (h : Continuous θ) (a : ℕ) :
    IsOpen ((project θ a).ker : Set (cutGroup χ)) := by
  apply Subgroup.isOpen_of_mem_nhds (g:=1)
  have ht : Tendsto (fun x => (θ x).toAdd) (𝓝 1) (𝓝 (0:ℤ_[2])) := by
    have hc : Continuous (fun x => (θ x).toAdd) := h
    have hh := hc.tendsto 1
    rw [map_one] at hh
    exact hh
  filter_upwards [Metric.tendsto_nhds.mp ht (((2:ℕ):ℝ)^(-(a:ℤ))) (by positivity)] with x hx
  have hu := hx.le
  rw [dist_zero_right,PadicInt.norm_le_pow_iff_mem_span_pow (p:=2) (n:=a),
    ←PadicInt.ker_toZModPow,RingHom.mem_ker] at hu
  change Multiplicative.ofAdd (PadicInt.toZModPow (p:=2) a (θ x).toAdd)=1
  rw [hu]
  rfl

def fields (h : Continuous θ) (hs : Function.Surjective θ) (a : ℕ) :
    Distribution χ (Cyc a) where
  π := project θ a
  lift z := (project_onto hs a z).choose
  section_eq z := (project_onto hs a z).choose_spec
  openKer := project_open h a

theorem fields_anti {τ : Γ ℚ} (h : Continuous θ) (hs : Function.Surjective θ)
    (hθ : ∀ x, θ (reflect χ τ x)=(θ x)⁻¹) (x : cutGroup χ) :
    (fields h hs a).π x * (fields h hs a).π (reflect χ τ x) = 1 := by
  rw [←map_mul]
  change Multiplicative.ofAdd
    (ReciprocalSums.TateModule.digits a (θ (x * reflect χ τ x)).toAdd)=1
  rw [map_mul,hθ,mul_inv_cancel]
  simp

theorem fields_odd (h : Continuous θ) (hs : Function.Surjective θ)
    (hθ : ∀ x : cutGroup χ, x.val ∈ OddInertia (cutGroup χ) → θ x=1)
    (x : cutGroup χ) (hx : x.val ∈ OddInertia (cutGroup χ)) :
    x∈(fields h hs a).π.ker := by
  change Multiplicative.ofAdd (ReciprocalSums.TateModule.digits a (θ x).toAdd)=1
  rw [hθ x hx]
  simp

end ReciprocalSums.EllipticCurves.Derivative.Distribution

/-! The pure dyadic branch has an attained primitive
height character. The tame coordinate may be added only when
one also knows the required joint quotient. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution
open Evaluation Center ReciprocalSums.Selmer ReciprocalSums.TateModule Filter Horizontal TateImage
open scoped Classical Topology PowerSeries.WithPiTopology

variable {χ : Quad ℚ} {θ : cutGroup χ →* ReciprocalSums.OnePlace.Dyadic}
    {I : Type*} {u : Ultrafilter I} {a : I → ℕ} {k : Type*} [Field k] {n : ℕ}

def pureWeight (a : I → ℕ) : ∀ i, Cyc (a i) → S :=
  rectangle (a:=a) (b:=a) (fun _ => MonoidHom.id _) (fun _ => 1)

theorem pureCompatible (ha : Tendsto a (u:Filter I) atTop) :
    Compatible u (pureWeight a) :=
  rectangle_compatible ha ha _ _

theorem pure_witness (h : Continuous θ) (hs : Function.Surjective θ)
    (ha : Tendsto a (u:Filter I) atTop) (π : ArithmeticFiber n →+* k) :
    ∃ x, TateImage.weight (diagonal (fun i => fields h hs (a i)))
      ((pureCompatible ha).evaluation (atHeight π)) x=ζAt π ^ (2^0:ℕ) := by
  apply rectangle_witness (α:=fun i => MonoidHom.id (Cyc (a i)))
    (β:=fun i => (1 : Cyc (a i) →* Cyc (a i))) _ _ π
  filter_upwards [ha.eventually (eventually_ge_atTop 1)] with i hi
  refine ⟨Multiplicative.ofAdd (1:ZMod (2^a i)),?_,rfl⟩
  change (1:ZMod (2^a i)).val=2^0
  have h₁ : (1:ℕ)<2^a i := one_lt_pow₀ (by decide) (by omega)
  rw [pow_zero,←Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt h₁]

end ReciprocalSums.EllipticCurves.Derivative.Distribution
