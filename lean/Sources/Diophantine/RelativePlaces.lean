import DotsNormSplit
import DotsSplitNorm

/-! The local coordinates of the same quadratic norm equation are
obtained from the chosen algebraic closure map preceded by a⁻¹.
This agrees with the conjugated decomposition homomorphism used
in the cochain test, including at real places. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {H : Subgroup G} {q r : G → Scalar} {x y : Ω ℚ}

def decomp (H : Subgroup G) (v : Site) (a : G) : Subgroup (Γ (atSite v)) :=
  H.comap (twistedRes v a).toMonoidHom

def atRoot (v : Site) (a : G) (x : Ω ℚ) : Ω (atSite v) :=
  closureMap (placeMap v) (a⁻¹ x)

theorem decomp_open (ho : IsOpen (H : Set G)) (v : Site) (a : G) :
    IsOpen (decomp H v a : Set (Γ (atSite v))) :=
  ho.preimage (twistedRes v a).continuous

theorem char_at (hq : CharOn H q) (v : Site) (a : G) :
    CharOn (decomp H v a) (fun σ => q (twistedRes v a σ)) := by
  refine ⟨hq.1.pre (twistedRes v a).continuous,?_⟩
  intro σ hσ τ hτ
  dsimp only
  rw [map_mul]
  exact hq.2 _ hσ _ hτ

theorem atRoot_action (v : Site) (a : G) (σ : Γ (atSite v)) (x : Ω ℚ) :
    σ (atRoot v a x)=atRoot v a (twistedRes v a σ x) := by
  unfold atRoot
  rw [←over_act]
  change closureMap _ ((resGal (placeMap v) σ) (a⁻¹ x))=
    closureMap _ (a⁻¹ ((a*resGal (placeMap v) σ*a⁻¹) x))
  rw [←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,show a⁻¹*(a*resGal (placeMap v) σ*a⁻¹)=
    resGal (placeMap v) σ*a⁻¹ by group]

theorem root_at (hx : Eigen H q x) (v : Site) (a : G) :
    Eigen (decomp H v a) (fun σ => q (twistedRes v a σ)) (atRoot v a x) := by
  constructor
  · unfold atRoot
    exact (map_ne_zero_iff _ (closureMap (placeMap v)).injective).mpr
      ((map_ne_zero_iff _ a⁻¹.injective).mpr hx.1)
  intro σ hσ
  rw [atRoot_action,hx.2 (twistedRes v a σ) hσ]
  unfold atRoot
  rw [map_mul,map_mul,sgnB_map]
  unfold sgnB
  split <;> simp

def LocalNorm (H : Subgroup G) (x y : Ω ℚ) : Prop :=
  ∀ v a, NormPoint (decomp H v a) (atRoot v a x) (atRoot v a y)

theorem cup_norm_iff (ho : IsOpen (H : Set G)) (hq : IsBit H q) (hr : IsBit H r)
    (hx : Eigen H q x) (hy : Eigen H r y) :
    SplitOn H (Cup q r) ↔ NormPoint H x y :=
  ⟨norm_of_split ho hq hr hx hy,split_of_norm hq hr hx hy⟩

theorem all_places_norm_iff (ho : IsOpen (H : Set G)) (hq : IsBit H q) (hr : IsBit H r)
    (hx : Eigen H q x) (hy : Eigen H r y) :
    AllLocal H (Cup q r) ↔ LocalNorm H x y := by
  constructor
  · intro h v a
    exact norm_of_split (decomp_open ho v a) (char_at hq v a) (char_at hr v a)
      (root_at hx v a) (root_at hy v a) (h v a)
  intro h v a
  exact split_of_norm (char_at hq v a) (char_at hr v a) (root_at hx v a) (root_at hy v a) (h v a)

end DotsCurve.Tower
#print axioms DotsCurve.Tower.root_at
#print axioms DotsCurve.Tower.cup_norm_iff
#print axioms DotsCurve.Tower.all_places_norm_iff
