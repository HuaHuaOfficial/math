import ReciprocalSums.Diophantine.ProductKernel
import ReciprocalSums.Diophantine.TwistedOrbits

/-! The scalar needed for the crossed-class test can be
manufactured without exhibiting an integral scalar in the elliptic
image. Correct the Tate matrix in every coordinate by a commutator
limit, preserving ALL abelian ring-class coordinates. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open Evaluation
variable {I G B k : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommMonoid B] [TopologicalSpace B] [T1Space B] [Field k]
    {ρ : G →* T} {χ : G →* B} {σ : G ≃* G}
    {ψ : (I → G) →* k} {x : I → G}

theorem corrected (h : ModFour ρ) (hf : Full ρ) (hc : Continuous χ)
    (hd : ∀ g, (ρ g).det=(ρ (σ g)).det) (g : G) :
    ∃ r : G, ρ r = 1 ∧ χ r = χ (g^2*(σ g^2)⁻¹) := by
  let v := g^2*(σ g^2)⁻¹
  have hn (a : G) : Near 2 (ρ (a^2)) := by
    rw [map_pow];exact (near_of_red (h.trivial a)).sq
  have hv : Near 2 (ρ v) := by
    rw [show v=g^2*(σ g^2)⁻¹ from rfl,map_mul]
    exact (hn g).mul (hn (σ g)).inv
  have he : (ρ v).det=1 := by
    calc
      _ = (ρ (σ g^2*(σ g^2)⁻¹)).det := by
        rw [show v=g^2*(σ g^2)⁻¹ from rfl,map_mul,map_mul,Matrix.det_mul,Matrix.det_mul,
          map_pow,map_pow,Matrix.det_pow,Matrix.det_pow,hd]
      _ = 1 := by rw [mul_inv_cancel,map_one,Matrix.det_one]
  obtain ⟨d,hd',he'⟩ := hf _ hv he
  have hk : (commutator G).topologicalClosure ≤ χ.ker :=
    (commutator G).topologicalClosure_minimal (comm_trivial χ)
      (isClosed_singleton.preimage hc)
  have hd1 : χ d⁻¹=1 := χ.ker.inv_mem (hk hd')
  refine ⟨v*d⁻¹,?_,?_⟩
  · rw [map_mul,←he',←map_mul,mul_inv_cancel,map_one]
  · rw [map_mul,hd1,mul_one]

theorem scalar (h : ModFour ρ) (hf : Full ρ) (hc : Continuous χ)
    (hd : ∀ g, (ρ g).det=(ρ (σ g)).det)
    (hψ : ∀ g, (∀ i, χ (g i)=1) → ψ g=1)
    (ha : ψ x*ψ (flip I σ x)=1) :
    ∃ r : I → G, (∀ i, ρ (r i)=1) ∧ ψ r=ψ x^4 := by
  choose r hr hr' using fun i => corrected h hf hc hd (x i)
  let z := flip I σ x
  let v := x^2 * (z^2)⁻¹
  have hv : ψ (r*v⁻¹)=1 := by
    apply hψ
    intro i
    have he : χ (r i) = χ (v i) := hr' i
    change χ (r i * (v i)⁻¹)=1
    rw [map_mul,he,←map_mul,mul_inv_cancel,map_one]
  refine ⟨r,hr,?_⟩
  have he : ψ r=ψ v := by rw [←one_mul (ψ v),←hv,←map_mul,inv_mul_cancel_right]
  rw [he]
  apply mul_right_cancel₀ (nonzero ψ (z^2))
  rw [←map_mul,show v*z^2=x^2 by unfold v;group,map_pow,map_pow]
  have ht : ψ x*ψ z=1 := ha
  calc
    _ = ψ x^2 * (ψ x * ψ z)^2 := by rw [ht,one_pow,mul_one]
    _ = _ := by ring

theorem product_sah (u : Ultrafilter I) (ι : ℤ_[2] →+* k)
    (h : ModFour ρ) (hf : Full ρ) (hc : Continuous χ)
    (hd : ∀ g, (ρ g).det=(ρ (σ g)).det)
    (hψ : ∀ g, (∀ i, χ (g i)=1) → ψ g=1)
    (ha : ψ x*ψ (flip I σ x)=1) (hx : ψ x^4≠1) :
    Sah (twist ψ ι (limit u ρ)) (joint I ρ χ) := by
  obtain ⟨r,hr,he⟩ := scalar h hf hc hd hψ ha
  refine ⟨r,ψ x^4,hx,by rw [twist_apply,he,limit_one u hr,map_one],?_⟩
  exact fun g => ⟨word r g,comm_joint hr g,by rw [word,inv_mul_cancel_right]⟩

end ReciprocalSums.EllipticCurves.TateImage
