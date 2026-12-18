import AstraIsoNatural
import AstraJHRes
import AstraHRes

/-! The exact Galois actions and embeddings used by the two H¹ models. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraIso
open AstraSelmer
open scoped Classical
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
  {m D : k} (hm : m≠0) (hl : m≠1) (hd : D= -1)

theorem nonzero {x : k} (h : x≠0) (f : k →+* L) : f x≠0 :=
  fun e => h (f.injective (e.trans (map_zero f).symm))

theorem notone {x : k} (h : x≠1) (f : k →+* L) : f x≠1 :=
  fun e => h (f.injective (e.trans (map_one f).symm))

theorem sign {x : k} (h : x= -1) (f : k →+* L) : f x= -1 := by rw [h,map_neg,map_one]

def geo : Geom m →+ AstraJ.Geom m D :=
  forward (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))

def dual : AstraJ.Geom m D →+ Geom m :=
  reverse (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))

theorem dual_geo (P : Geom m) : dual hm hl hd (geo hm hl hd P)=P+P :=
  reverse_forward (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k)) P

theorem geo_dual (P : AstraJ.Geom m D) : geo hm hl hd (dual hm hl hd P)=P+P :=
  forward_reverse (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k)) P

theorem geo_action (σ : Γ k) (P : Geom m) :
    geo hm hl hd (actHom m σ P)=AstraJ.actHom m D σ (geo hm hl hd P) :=
  (forward_map (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    σ.toRingHom (σ.commutes m) (σ.commutes D) P).symm

theorem dual_action (σ : Γ k) (P : AstraJ.Geom m D) :
    dual hm hl hd (AstraJ.actHom m D σ P)=actHom m σ (dual hm hl hd P) :=
  (reverse_map (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    σ.toRingHom (σ.commutes m) (σ.commutes D) P).symm

theorem geo_local (f : k →+* L) (P : Geom m) :
    AstraJ.mapGeom f m D (geo hm hl hd P) =
      geo (nonzero hm f) (notone hl f) (sign hd f) (mapGeom f m P) :=
  forward_map (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    (nonzero (nonzero hm f) (ι L)) (notone (notone hl f) (ι L)) (sign (sign hd f) (ι L))
    (closureMap f) (over_base f m) (over_base f D) P

theorem dual_local (f : k →+* L) (P : AstraJ.Geom m D) :
    mapGeom f m (dual hm hl hd P) =
      dual (nonzero hm f) (notone hl f) (sign hd f) (AstraJ.mapGeom f m D P) :=
  reverse_map (nonzero hm (ι k)) (notone hl (ι k)) (sign hd (ι k))
    (nonzero (nonzero hm f) (ι L)) (notone (notone hl f) (ι L)) (sign (sign hd f) (ι L))
    (closureMap f) (over_base f m) (over_base f D) P

end G5.AstraIso
#print axioms G5.AstraIso.geo_action
#print axioms G5.AstraIso.dual_local

