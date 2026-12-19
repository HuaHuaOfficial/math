import ReciprocalSums.Arithmetic.IsoGeom
import ReciprocalSums.Diophantine.NonsplitSystem
import ReciprocalSums.Diophantine.OrdinarySystem
import ReciprocalSums.Characters.Systems

/-! Both global and all local coefficient homomorphisms, on both
    untwisted and sign-twisted systems. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer
open scoped Classical

def twistMap {A B : ReciprocalSums.EllipticCurves.Center.System} (χ : Quad ℚ) (f : A.Map B) :
    (A.twist χ).Map (B.twist χ) where
  f := f.f
  g := f.g
  eq σ := ReciprocalSums.EllipticCurves.Center.System.twisted_map (χ σ) f.f (f.eq σ)
  eqv v σ := ReciprocalSums.EllipticCurves.Center.System.twisted_map (χ (resGal (placeMap v) σ)) (f.g v) (f.eqv v σ)
  map := f.map

variable {m : ℚ} (hm : m≠0) (hl : m≠1)

def systemF : (ordinary m).Map (nonsplit m (-1)) where
  f := geo hm hl rfl
  g v := geo (nonzero hm (placeMap v)) (notone hl (placeMap v))
    (sign (rfl : (-1:ℚ) = -1) (placeMap v))
  eq := geo_action hm hl rfl
  eqv v := geo_action (nonzero hm (placeMap v)) (notone hl (placeMap v))
    (sign (rfl : (-1:ℚ) = -1) (placeMap v))
  map v := geo_local hm hl rfl (placeMap v)

def systemG : (nonsplit m (-1)).Map (ordinary m) where
  f := dual hm hl rfl
  g v := dual (nonzero hm (placeMap v)) (notone hl (placeMap v))
    (sign (rfl : (-1:ℚ) = -1) (placeMap v))
  eq := dual_action hm hl rfl
  eqv v := dual_action (nonzero hm (placeMap v)) (notone hl (placeMap v))
    (sign (rfl : (-1:ℚ) = -1) (placeMap v))
  map v := dual_local hm hl rfl (placeMap v)

def pairMap {A B : ReciprocalSums.EllipticCurves.Center.System} (χ : Quad ℚ) (f : A.Map B) :
    (A.paired χ).Map (B.paired χ) where
  f := f.f.prodMap f.f
  g v := (f.g v).prodMap (f.g v)
  eq σ := ReciprocalSums.EllipticCurves.Center.System.paired_map (χ σ) f.f (f.eq σ)
  eqv v σ := ReciprocalSums.EllipticCurves.Center.System.paired_map (χ (resGal (placeMap v) σ)) (f.g v) (f.eqv v σ)
  map v P := Prod.ext (f.map v P.1) (f.map v P.2)

theorem paired_composite (χ : Quad ℚ) :
    ∀ P : ((ordinary m).paired χ).A, (pairMap χ (systemG hm hl)).f
      ((pairMap χ (systemF hm hl)).f P) = (2:ℕ) • P := by
  intro P
  rw [two_smul]
  exact Prod.ext (dual_geo hm hl rfl P.1) (dual_geo hm hl rfl P.2)

theorem paired_reverse (χ : Quad ℚ) :
    ∀ P : ((nonsplit m (-1)).paired χ).A, (pairMap χ (systemF hm hl)).f
      ((pairMap χ (systemG hm hl)).f P) = (2:ℕ) • P := by
  intro P
  rw [two_smul]
  exact Prod.ext (geo_dual hm hl rfl P.1) (geo_dual hm hl rfl P.2)

theorem twisted_reverse (χ : Quad ℚ) :
    ∀ P : ((nonsplit m (-1)).twist χ).A, (twistMap χ (systemF hm hl)).f
      ((twistMap χ (systemG hm hl)).f P) = (2:ℕ) • P := by
  intro P
  rw [two_smul]
  exact geo_dual hm hl rfl P

theorem twisted_composite (χ : Quad ℚ) :
    ∀ P : ((ordinary m).twist χ).A, (twistMap χ (systemG hm hl)).f
      ((twistMap χ (systemF hm hl)).f P) = (2:ℕ) • P := by
  intro P
  rw [two_smul]
  exact dual_geo hm hl rfl P

include hm hl in
theorem twisted_selmer (χ : Quad ℚ)
    (ht : Subsingleton ((nonsplit m (-1)).twist χ).Sel)
    (x : ((ordinary m).twist χ).Sel) : (2:ℕ) • x=0 := by
  let F := twistMap χ (systemF hm hl)
  let G := twistMap χ (systemG hm hl)
  rw [← ReciprocalSums.EllipticCurves.Center.System.Map.multiple (F.comp G) (twisted_composite hm hl χ) x,
      ReciprocalSums.EllipticCurves.Center.System.Map.onSel_comp,ht.elim (F.onSel x) 0,map_zero]

end ReciprocalSums.IsogenyArithmetic
