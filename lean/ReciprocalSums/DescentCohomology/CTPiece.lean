import ReciprocalSums.DescentCohomology.CTMatrix
import ReciprocalSums.DescentCohomology.CTInertia

/-!
# A uniform square pencil on the actual family of strict primes

There is a common finite set of labels (depending on the fixed field and
the fixed finite support, not the moving prime). At each moving prime,
on every actual local embedding, the precision-nine kernel of the pencil
in the statement is the labelled strict cochain space, by pack_kernel,
kernel_iff and normalization. An integer determinant bearing that
precision-nine presentation has a nonzero transverse coefficient.

This is a residual presentation. No identification of the integer
determinant of a perfect global complex with a chosen lift is made here.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal ReciprocalSums.DescentCohomology.Nine
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders
open scoped Classical Topology

variable {k d : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

/-- No choice of a matrix is required as an input. Its size is bounded
before choosing the moving prime and before choosing D or F. -/
def Realized (K : IntermediateField ℚ AA) [NumberField K] (M : ℕ)
    (m : ℚ) (r : ℕ) (S : Finset ℕ) (ρ : Γ K →* K.fixingSubgroup)
    (ψ : K.fixingSubgroup →* Digit (height r)) : Prop :=
  let P := series (ψ.comp ρ)
  let I := outside ρ r S
  ∀ D : K, D ≠ 0 → ∀ F : K →+* ℚ_[2],
    ∃ n : ℕ, n ≤ M ∧ ∃ e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] Jet (m:K) D P I F 8,
      Nonempty (Jet (m:K) D P I F 8 ≃+ StrictH1 (m:K) D P I F 8) ∧
      Reads (m:K) D P I F (pencil e) ∧ Test (pencil e) ∧
      (∀ v : Jet (m:K) D P I F 8,
        (∀ i, X^9 ∣ (pencil e *ᵥ pack e v) i) ∧ track e (pack e v) 8=v) ∧
      (∀ L : Matrix (Fin n) (Fin n) Nine.Sheet, Agree (pencil e) (L.map Nine.residual) →
        (L.map Nine.residual).det ∣ X^(8*n) ∧
        (∃ j ≤ 8*n, coeff j
          (PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff L.det)) ≠ 0) ∧
        PowerSeries.map (IsLocalRing.residue ℤ_[2]) (constantCoeff L.det) ≠ 0)

section Stage
variable {K : IntermediateField ℚ AA} [NumberField K]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)] {r : ℕ} [Fact r.Prime]
    {ρ : Γ K →* K.fixingSubgroup} {i : AA ≃ₐ[K] Ω K}
    {f : 𝓞 K →+* ZMod r} {δ ω α x : 𝓞 K} {h : ℕ} {g : GI}
    {ψ : K.fixingSubgroup →* Digit (height r)}

set_option maxHeartbeats 900000 in
theorem realize (hm : 0 < m) (hl : m < 1) (hd : d.Prime) (hmod : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ))
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hx : PrimeAt (algebraMap (𝓞 K) ZI) δ α h S g f x)
    (hr : 8 < 2^height r) (hc : StrictControl m ρ r S (ψ.comp ρ)) :
    Realized K (18*Nat.card (Tag K (allowance d S))) m r S ρ ψ := by
  intro D hD F
  obtain ⟨a,ha⟩ := outside_probe hd hmod h7 hS hδ hw hb he hρ F hx
  let P := series (ψ.comp ρ)
  let I := outside ρ r S
  have h₀ (σ : Γ K) : coeff 0 (P σ)=1 := twist_zero _
  have hm' : (m:K)≠0 := by exact_mod_cast hm.ne'
  have hl' : (m:K)≠1 := by exact_mod_cast hl.ne
  let : Finite (Tag K (allowance d S)) := finite_tag K (allowance_ne hd hS)
  let := ha.finite hm' hl' hD h₀ 8
  let n := Module.finrank (ZMod 2) (Jet (m:K) D P I F 8)
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] Jet (m:K) D P I F 8 :=
    (Module.finBasis (ZMod 2) (Jet (m:K) D P I F 8)).equivFun.symm
  obtain ⟨hi,ht⟩ := hc D hD F 8 hr
  refine ⟨n,ha.rank hm' hl' hD h₀ 8,e,⟨normalization hi⟩,reads e,
    (reads e).test (ht 0 (by decide)),pack_kernel e,?_⟩
  exact fun L hL => extract hr hc D hD F n (pencil e) L (reads e) hL

end Stage

def Models (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let A := 𝓞 K
  let h := Fintype.card (ClassGroup A)
  ∃ (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic)
    (u : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup)
    (δ ω α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : GI),
    Visible K.fixingSubgroup S θ ∧ Intertwines u ρ ∧ Continuous ρ ∧ Function.Bijective ρ ∧
    δ^2= -(d:A) ∧ 2*ω=1+δ ∧ dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto g atTop (𝓝 τ) ∧ Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
    (J_matrix s τ - 1).det ≠ 0 ∧
    ∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A)
        (a : K.fixingSubgroup) (ψ : K.fixingSubgroup →* Digit (height (p i))),
      PrimeAt (algebraMap A ZI) δ α h S (g i) f x ∧ ExactTame K.fixingSubgroup (p i) a ∧
      Signed (p i) a ψ ∧ Largest (p i) ψ ∧ Function.Surjective (fun σ => (θ σ,ψ σ)) ∧
      StrictControl m ρ (p i) S (ψ.comp ρ) ∧
      Realized K (18*Nat.card (Tag K (allowance d S))) m (p i) S ρ ψ

set_option maxHeartbeats 1200000 in
theorem models (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬q∣2) :
    let B := S ∪ divisors (m.den*m.num.natAbs)
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7 < d ∧ (∀ q ∈ B, q < d ∧ q ∣ d+1) ∧
      CutMatrix s hχ B ∧ StrictFamily m hχ B ∧ Models s hχ B := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,hf⟩ := Nine.sample s T hS
  obtain ⟨hm,hl,_⟩ := s.gates
  refine ⟨d,hd,χ,hc,hχ,h7,hb,hM,ht,?_⟩
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  let K := cutField χ
  let B := S ∪ divisors (m.den*m.num.natAbs)
  have hB : ∀ p∈B, p.Prime ∧ ¬p∣2 := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (hS p) (divisors_spec p)
  obtain ⟨θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hp,hn,ha,hg,hJ,hdet,hstage⟩ := hf
  have heq : K.fixingSubgroup=ReciprocalSums.Frobenius.base (algebraMap (𝓞 K) ZI δ) := by
    have hz : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
    exact (ReciprocalSums.EllipticCurves.Center.cut_fixing χ).trans (cut_base hχ hz).symm
  refine ⟨θ,u,ρ,δ,ω,α,p,g,τ,hθ,he,hρ,hbij,hδ,hw,hα,hN,hp,hn,ha,hg,hJ,hdet,?_⟩
  filter_upwards [hstage,hn 4] with j hj hprec
  obtain ⟨hr,f,x,a,ψ,hx,htame,hψ,hmax,hpair,hctl,_⟩ := hj
  exact ⟨hr,f,x,a,ψ,hx,htame,hψ,hmax,hpair,hctl,
    realize hm hl hd.out hc.2.1 h7 hB hδ hw heq he hρ hx (precision hr.out hprec) hctl⟩

end ReciprocalSums.DescentCohomology.Wires
