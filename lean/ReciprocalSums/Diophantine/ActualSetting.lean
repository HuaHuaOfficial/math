import ReciprocalSums.Diophantine.Correction
import ReciprocalSums.TateRepresentations.TateReflect

/-! The arithmetic setting for the two-class evaluation.
The abelian action and its coefficient character are variables.
The fullness used here is proved for the selected sample by the selected-sample argument. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center Evaluation ReciprocalSums.TateModule
open scoped Classical

variable {I G B k : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommMonoid B] [TopologicalSpace B] [T1Space B] [Field k] [CharZero k]

def weight (θ : G →* B) (φ : (I → B) →* k) : (I → G) →* k := φ.comp (each θ)

theorem setting (u : Ultrafilter I) (ι : ℤ_[2] →+* k)
    {ρ : G →* T} {θ : G →* B} {σ : G ≃* G} (φ : (I → B) →* k)
    (h : ModFour ρ) (hf : Full ρ) (hc : Continuous θ)
    (hd : ∀ g, (ρ g).det=(ρ (σ g)).det)
    (hk : ∀ g, ρ g=1 → ρ (σ g)=1) (hs : Function.Involutive σ)
    (ha : ∀ g, θ g*θ (σ g)=1) (hp : ∃ x, weight θ φ x ^ 4 ≠ 1) :
    Setting (twist (weight θ φ) ι (limit u ρ)) (joint I ρ θ) (flip I σ) := by
  have hψ (g : I → G) (hg : ∀ i, θ (g i)=1) : weight θ φ g=1 := by
    have he : each θ g=1 := funext hg
    rw [weight,MonoidHom.comp_apply,he,map_one]
  obtain ⟨x,hx⟩ := hp
  have he : weight θ φ x*weight θ φ (flip I σ x)=1 := by
    rw [weight,MonoidHom.comp_apply,MonoidHom.comp_apply,←map_mul,
      show each θ x * each θ (flip I σ x) = 1 from funext fun i => ha (x i),map_one]
  refine ⟨?_,MonoidHom.normal_ker _,?_,product_sah u ι h hf hc hd hψ he hx,?_,
    flip_involutive I hs,⟨x,twist_distinct _ _ _ (limit_det u hd x) he hx⟩⟩
  · intro g hg
    have hg' := joint_iff.mp hg
    rw [twist_apply,limit_one u (fun i => (hg' i).1),hψ g (fun i => (hg' i).2),
      map_one,one_smul]
  · intro g hg
    apply joint_iff.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := joint_iff.mp hg i
    exact ⟨hk _ h₁,by simpa only [flip_app,h₂,one_mul] using ha (g i)⟩
  · obtain ⟨a,_,ha'⟩ := hf _ upper_test.1 upper_test.2
    obtain ⟨b,_,hb'⟩ := hf _ lower_test.1 lower_test.2
    exact twist_orbits _ _ _ ⟨fun _ => a,(limit_const u ρ a).trans ha'⟩
      ⟨fun _ => b,(limit_const u ρ b).trans hb'⟩

variable {K : ℕ} {ε m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ}

structure Base (m : ℚ) (U : Axes (Geom m)) (χ : Quad ℚ) (τ : Γ ℚ) : Prop where
  order : τ^2=1
  outside : χ τ = -1
  layer : ModFour (overCut U χ)
  full : Full (overCut U χ)

theorem base_exists (s : Sample K ε m) (B₀ : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ),
      CompanionData B₀ m p χ ∧ Base m U χ τ := by
  obtain ⟨U,p,hp,χ,hχ,_,hl,hf⟩ := choose_full s B₀
  obtain ⟨τ,hτ,he⟩ := reflect_exists hp.out.pos hχ.2.2.2.2.1
  exact ⟨p,hp,χ,U,τ,hχ,hτ,he,hl,hf⟩

theorem Base.setting {U : Axes (Geom m)} (d : Base m U χ τ)
    (u : Ultrafilter I) (ι : ℤ_[2] →+* k) {θ : cutGroup χ →* B}
    (φ : (I → B) →* k) (hc : Continuous θ)
    (ha : ∀ g, θ g*θ (reflect χ τ g)=1) (hp : ∃ x, weight θ φ x ^ 4 ≠ 1) :
    Setting (twist (weight θ φ) ι (limit u (overCut U χ)))
      (joint I (overCut U χ) θ) (flip I (reflect χ τ)) :=
  TateImage.setting u ι φ d.layer d.full hc (reflect_det U τ)
    (reflect_one U τ) (reflect_twice d.order χ) ha hp

end ReciprocalSums.EllipticCurves.TateImage
