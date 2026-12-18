import DotsCrossKSign
import DotsCTCycle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace DotsLift.CrossPrime.Triad.CTSplit
open DotsCurve AstraSelmer PowerSeries AstraTame AstraRay DotsCurve.Tower Filter
open DotsCT.Relative DotsCT.First G5.AstraOnePlace G5.AstraFrob
open scoped Classical Pointwise Topology

variable {k : Type} [Field k] [CharZero k] {m u : k} (hm : m≠0) (hu : u≠0) (hl : m≠u)
open DotsCT.Split (unit unit_add unit_onto)
abbrev GeomTwo (m u:k) := ↥(DotsCurve.byTwo (Geom m u)).ker
def point : (Bool → ZMod 2) →+ GeomTwo m u where
  toFun v := ⟨geomTor hm hu hl (unit (v false)) (unit (v true)),by
    change (2:ℕ) • geomTor hm hu hl _ _=0
    rw [two_smul,geomTor_double]⟩
  map_zero' := by
    apply Subtype.ext
    change geomTor hm hu hl (unit 0) (unit 0) = 0
    rw [show unit 0 = 1 by decide,geomTor,torsion_eq_zero];exact ⟨rfl,rfl⟩
  map_add' v w := by
    apply Subtype.ext
    change geomTor hm hu hl (unit (v false+w false)) (unit (v true+w true))=_
    rw [unit_add,unit_add]
    exact torsion_mul (emb_zero hm) (emb_zero hu) ((ι k).injective.ne hl) _ _ _ _

def signs : GeomTwo m u ≃+ (Bool → ZMod 2) :=
  (AddEquiv.ofBijective (point hm hu hl) (by
    constructor
    · intro v w hv
      have hinj : ∀ x y, unit x=unit y → x=y := by decide
      have he := torsion_injective (emb_zero hm) (emb_zero hu) ((ι k).injective.ne hl)
        (show torsion (emb_zero hm) (emb_zero hu) ((ι k).injective.ne hl) (unit (v false)) (unit (v true))=
          torsion (emb_zero hm) (emb_zero hu) ((ι k).injective.ne hl) (unit (w false)) (unit (w true))
          from congrArg Subtype.val hv)
      funext t
      cases t
      · exact hinj _ _ he.1
      exact hinj _ _ he.2
    intro P
    obtain ⟨u,v,h⟩ := torsion_surjective (emb_zero hm) (emb_zero hu) ((ι k).injective.ne hl) P.val
      (by rw [←two_smul ℕ];exact P.property)
    obtain ⟨a,rfl⟩ := unit_onto u
    obtain ⟨b,rfl⟩ := unit_onto v
    exact ⟨fun t => if t then b else a,Subtype.ext h⟩)).symm
end DotsLift.CrossPrime.Triad.CTSplit

#print axioms DotsLift.CrossPrime.Triad.CTSplit.point
#print axioms DotsLift.CrossPrime.Triad.CTSplit.signs
