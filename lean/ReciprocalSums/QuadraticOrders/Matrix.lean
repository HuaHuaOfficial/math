import ReciprocalSums.TateModule.TateUnramified
import ReciprocalSums.QuadraticOrders.Sample

/-! Same companion, same residue map, same Frobenius limit.
    The two local determinant factors specialize to (2-a*)². -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Primary
open Ideal ReciprocalSums.QuadraticOrders Filter ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves ReciprocalSums.TateModule
open NumberField ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open scoped Classical Pointwise Topology
variable {d k : ℕ} {ε m : ℚ} {χ : Quad ℚ} {S : Finset ℕ}

theorem specialize_local (s : Sample k ε m) (L : Subgroup GI) (τ : L)
    (h : (J_matrix s τ.val-1).det≠0)
    (hc : ∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ g : L, g.val ∈ OddInertia L → φ g=1) → φ τ=1)
    {g : ℕ → GI}
    (hg : Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val))) :
    let A := J_matrix s τ.val
    A.det=1 ∧ A.trace≠2 ∧ (A-1).det=2-A.trace ∧
      (2-A.trace)^2≠0 ∧
      Tendsto (fun i => (J_matrix s (g i)-1).det^2) atTop (𝓝 ((2-A.trace)^2)) := by
  have hdet := common_det s τ hc
  have he := det_sub_one_eq hdet
  rw [he] at h
  refine ⟨hdet,(sub_ne_zero.mp h).symm,he,pow_ne_zero _ h,?_⟩
  rw [←he]
  have hm : Continuous (fun M : Mat => M-1) := continuous_id.sub continuous_const
  exact ((hm.matrix_det.pow 2).tendsto _).comp hg

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)] {δ ω : A}

def MatrixFamily (s : Sample k ε m) (e : A →+* ZI) (δ ω : A) (S : Finset ℕ) : Prop :=
  let h := Fintype.card (ClassGroup A)
  let L := base (e δ)
  ∃ (α : A) (p : ℕ → ℕ) (g : ℕ → GI) (τ : L) (v : ℕ → L),
    dyadic ω^h=span {α} ∧ Algebra.norm ℤ α=2^h ∧
    (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i)) ∧
    Tendsto p atTop atTop ∧ (∀ n : ℕ, ∀ᶠ i in atTop, p i ≡ 1 [MOD (2^n)]) ∧
    (∀ᶠ i in atTop, ∃ (_ : Fact (p i).Prime) (f : A →+* ZMod (p i)) (x : A),
      PrimeAt e δ α h S (g i) f x) ∧
    Tendsto g atTop (𝓝 τ.val) ∧
    Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ.val)) ∧
    (∀ᶠ i in atTop, (v i).val=g i) ∧ Tendsto v atTop (𝓝 τ) ∧
    (∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ σ : L, σ.val ∈ OddInertia L → φ σ=1) →
        φ τ=1 ∧ Tendsto (fun i => φ (v i)) atTop (𝓝 1)) ∧
    let M := J_matrix s τ.val
    M.det=1 ∧ M.trace≠2 ∧ (M-1).det=2-M.trace ∧
      (2-M.trace)^2≠0 ∧
      Tendsto (fun i => (J_matrix s (g i)-1).det^2) atTop (𝓝 ((2-M.trace)^2))

omit [CharZero A] [Module.Finite ℤ A] in
theorem Auxiliary.matrix {s : Sample k ε m} {e : A →+* ZI}
    (h : Auxiliary s e δ ω S) : MatrixFamily s e δ ω S := by
  obtain ⟨α,p,g,τ,v,hα,hN,hp,hp',hn,hf,hg,hJ,hd,hv,hv',hc⟩ := h
  refine ⟨α,p,g,τ,v,hα,hN,hp,hp',hn,hf,hg,hJ,hv,hv',hc,
    specialize_local s _ τ hd ?_ hJ⟩
  intro B _ _ _ φ hφ hI
  exact (hc B φ hφ hI).1

def CutMatrix (s : Sample k ε m) (hχ : Cuts (-(d:ℚ)) χ) (S : Finset ℕ) : Prop :=
  letI := cut_number_field hχ
  letI := quadratic_order (cut_degree hχ)
  let R := 𝓞 (cutField χ)
  ∃ δ ω : R, δ^2= -(d:R) ∧ 2*ω=1+δ ∧
    base (algebraMap R ZI δ)=cutGroup χ ∧ MatrixFamily s (algebraMap R ZI) δ ω S

theorem sample_matrix (s : Sample k ε m) (T : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q∣2) :
    ∃ (d : ℕ) (_ : Fact d.Prime) (χ : Quad ℚ) (_ : CompanionData T m d χ)
      (hχ : Cuts (-(d:ℚ)) χ), 7<d ∧ CutMatrix s hχ S := by
  obtain ⟨d,hd,χ,hc,hχ,h7,hA⟩ := sample_auxiliary s T hS
  let := cut_number_field hχ
  let := quadratic_order (cut_degree hχ)
  obtain ⟨δ,ω,hδ,hω,hb,h⟩ := hA
  exact ⟨d,hd,χ,hc,hχ,h7,δ,ω,hδ,hω,hb,h.matrix⟩

end ReciprocalSums.Primary
