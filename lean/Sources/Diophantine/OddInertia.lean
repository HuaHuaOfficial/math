import DotsFoundPrime

/-! CP261a. The Frobenius lift and every inertia element used to
test the old and new classes belong to the correct relative
Galois group. This uses the residual map of the *same* prime. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open G5.AstraFrob G5.AstraTate AstraSelmer Center NumberField TateImage Inert Good
open scoped Classical

variable {χ : Quad ℚ} {m : ℚ} {U : Axes (Geom m)} {τ γ σ : Γ ℚ}
    {p b a ℓ : ℕ} {k : Type} [Field k] [CharP k ℓ] {ρ : ZI →+* k}

theorem in_cut (hp : 0<p) (hl : 2<ℓ) (hb : p<ℓ)
    (hχ : Cuts (-(p:ℚ)) χ) (hiσ : Inertia ρ σ) :
    σ ∈ cutGroup χ := by
  change χ σ=1
  apply (Int.units_eq_one_or (χ σ)).resolve_right
  intro hs
  obtain ⟨r,_,hr,ha⟩ := hχ
  have hr' : r^2 = -(p:Ω ℚ) := by simpa using hr
  have hi : IsIntegral ℤ r := IsIntegral.of_pow (by decide : 0<2)
    (by rw [hr']; exact (isIntegral_natCast (R:=ℤ) p).neg)
  let x : ZI := ⟨r,hi⟩
  have hx : x^2 = -(p:ZI) := by
    apply RingOfIntegers.ext
    change (algebraMap ZI AA) (x^2) = (algebraMap ZI AA) (-(p:ZI))
    rw [map_pow,map_neg,map_natCast]
    exact hr'
  have he : σ • x = -x := by
    apply RingOfIntegers.ext
    change σ r = -r
    rw [ha,hs,AstraSelmer.sign_neg_one,neg_one_mul]
  have hx' : (ρ x)^2 = -(p : k) := by rw [←map_pow,hx,map_neg,map_natCast]
  have hn : ρ x ≠ 0 := by
    intro h
    have h0 : (p:k)=0 := by simpa [h] using hx'.symm
    exact hb.not_ge (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff _ ℓ p).mp h0))
  apply minus_ne_one (A:=k) hl
  apply mul_right_cancel₀ hn
  rw [neg_one_mul,one_mul,←map_neg,←he,hiσ]

theorem to_atInertia (hiσ : Inertia ρ σ) : AtInertia ℓ σ := by
  refine ⟨RingHom.ker ρ,RingHom.ker_isPrime ρ,⟨fun v => ?_⟩,fun x => ?_⟩
  · rw [←map_natCast (Ideal.Quotient.mk (RingHom.ker ρ)),Ideal.Quotient.eq_zero_iff_mem,
      RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff _ ℓ]
  · rw [←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,RingHom.mem_ker,map_sub,hiσ,
      sub_self]

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.in_cut

/-! CP261b. For any old quotient unramified here, every inertia
lift and the selected inert Frobenius square lie in its kernel.
The original reduction, rather than a residual abstract order,
is produced by this same auxiliary-prime certificate. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open G5.AstraFrob G5.AstraTate AstraSelmer Center NumberField TateImage Inert Good
open scoped Classical

variable {χ : Quad ℚ} {m ε : ℚ} {U : Axes (Geom m)} {τ γ σ : Γ ℚ}
    {K p b a ℓ : ℕ}

theorem residual_choice (s : Sample K ε m)
    (w : Counted U χ τ p a b ℓ γ) (hb : m.den≤b) :
    let _ : Fact ℓ.Prime := ⟨w.prime⟩
    ∃ (k : Type) (_h : Field k) (_ : CharP k ℓ) (_ : IsAlgClosed k),
      ∃ (ρ : ZI →+* k) (f : Geom m →+ fiber m ℓ k), Reduction m ℓ ρ γ f := by
  let : Fact ℓ.Prime := ⟨w.prime⟩
  obtain ⟨k,hk,hℓ,hc,ρ,hρ⟩ := choose_place w.frob
  obtain ⟨f,hf⟩ := reduce s (hb.trans_lt w.fresh) w.good hρ
  exact ⟨k,hk,hℓ,hc,ρ,f,hf⟩

variable {J : Type*} [CommGroup J] {D : Distribution χ J}
    {k : Type} [Field k] [CharP k ℓ] {ρ : ZI →+* k}

def Quiet (D : Distribution χ J) (ℓ : ℕ) :=
  ∀ t : cutGroup χ, AtInertia ℓ t.val → D.π t=1

theorem quiet_fields {θ : cutGroup χ →* G5.AstraOnePlace.Dyadic}
    (h : Continuous θ) (hs : Function.Surjective θ)
    (ho : ∀ x : cutGroup χ, x.val ∈ OddInertia (cutGroup χ) → θ x=1)
    (hp : ℓ.Prime) (hl : 2<ℓ) (n : ℕ) : Quiet (fields h hs n) ℓ := by
  intro t ht
  exact fields_odd h hs ho t ⟨t.property,ℓ,hp,fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd),ht⟩

theorem relative_prime (d : RealBase m U χ τ) (aux : Counted U χ τ p a b ℓ γ)
    (ha : ∀ x, D.π x*D.π (reflect χ τ x)=1) (ho : Quiet D ℓ)
    (hp : 0<p) (hχ : Cuts (-(p:ℚ)) χ) (hiσ : Inertia ρ σ) :
    squareAt χ γ ∈ D.π.ker ∧ ∃ x : D.π.ker, x.val.val=σ := by
  have hσ := in_cut hp aux.odd aux.past hχ hiσ
  refine ⟨d.scalar_square ha γ aux.sign,⟨⟨σ,hσ⟩,?_⟩,rfl⟩
  apply ho
  exact to_atInertia hiσ

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.residual_choice
#print axioms DotsCurve.Derivative.Distribution.relative_prime