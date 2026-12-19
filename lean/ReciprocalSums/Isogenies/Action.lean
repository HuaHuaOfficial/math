import ReciprocalSums.Isogenies.Map
import ReciprocalSums.SelmerCompanions.JGeom
import ReciprocalSums.Arithmetic.Geometric
import ReciprocalSums.Characters.Systems

/-! Every closure embedding transports the quotient map when
the scale is transported with it. The sign of the scale is precisely
the quadratic twist needed in the source, not a twist in the target. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Isog
open WeierstrassCurve ReciprocalSums.Selmer
open scoped Classical
section
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
  [DecidableEq k] [DecidableEq L] {m D r : k} {n B t : L}

theorem map_compat
    {hm : m≠0} {hl : m≠1} {hd : D≠0} {hr : r^2 = -D}
    {hn : n≠0} {hn' : n≠1} {hb : B≠0} {ht : t^2 = -B}
    (e : k →+* L) (h : e m = n) (g : e D = B) (a : e r = t) (P : Points m) :
    ReciprocalSums.SelmerCompanions.onPoints e h g (mapPoint hm hl hd hr P) =
      mapPoint hn hn' hb ht (onPoints e h P) := by
  cases P with
  | zero => rfl
  | some x y hx =>
    rw [onPoints_some]
    by_cases hh : x=0
    · subst x
      rw [map_zeroX,ReciprocalSums.SelmerCompanions.onPoints_zero,mapPoint,dite_eq_left (map_zero _)]
      rfl
    have he := (map_ne_zero_iff e e.injective).mpr hh
    rw [map_some _ _ _ _ _ hh,map_some _ _ _ _ _ he,ReciprocalSums.SelmerCompanions.onPoints_some,
      Affine.Point.some.injEq]
    simp [U,V,map_div₀,h,a]

theorem map_signChange
    {hm : m≠0} {hl : m≠1} {hd : D≠0} {hr : r^2 = -D}
    {t : k} {ht : t^2 = -D} (e : t = -r) (P : Points m) :
    mapPoint hm hl hd ht P = -(mapPoint hm hl hd hr P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hx : x=0
    · subst x
      rw [map_zeroX,map_zeroX,neg_zero]
    rw [map_some _ _ _ _ _ hx,map_some _ _ _ _ _ hx,Affine.Point.neg_some,
      Affine.Point.some.injEq,ReciprocalSums.SelmerCompanions.neg_y]
    constructor
    · rw [U,U,e,neg_sq]
    · rw [V,V,e];ring

end
variable {k : Type} [Field k] [CharZero k] {m D : k} {r : Ω k} {χ : Quad k}

theorem galois_compat {hm : ι k m≠0} {hl : ι k m≠1} {hd : ι k D≠0}
    {hr : r^2 = -(ι k D)} (hχ : Cuts (-D) χ) (σ : Γ k) (P : Geom m) :
    mapPoint hm hl hd hr (Center.System.twistOp (χ σ) (actHom m σ) P) =
      ReciprocalSums.SelmerCompanions.act m D σ (mapPoint hm hl hd hr P) := by
  have h := hχ.action (show r^2 = ι k (-D) by rw [_root_.map_neg,hr]) σ
  have ht : (σ r)^2 = -(ι k D) := by rw [←map_pow,hr,_root_.map_neg,σ.commutes]
  have hh := map_compat (hm:=hm) (hl:=hl) (hd:=hd) (hr:=hr) (hn:=hm) (hn':=hl)
    (hb:=hd) (ht:=ht) σ.toRingHom (σ.commutes m) (σ.commutes D) rfl P
  change _ = ReciprocalSums.SelmerCompanions.onPoints σ.toRingHom (σ.commutes m) (σ.commutes D) _
  rw [hh]
  by_cases he : χ σ = 1
  · rw [Center.System.twistOp,ite_eq_left he]
    have e : σ r = r := by rw [h,he,sign_one,one_mul]
    exact (congrArg (fun w : {u : Ω k // u^2 = -(ι k D)} =>
      mapPoint hm hl hd w.property (act m σ P)) (show (⟨σ r,ht⟩ : {u : Ω k // u^2 = -(ι k D)}) = ⟨r,hr⟩ from Subtype.ext e)).symm
  rw [Center.System.twistOp,ite_eq_right he,AddMonoidHom.neg_apply,map_neg]
  have e : σ r = -r := by
    rw [h,(Int.units_eq_one_or (χ σ)).resolve_left he,sign_neg_one,neg_one_mul]
  exact (map_signChange e (act m σ P)).symm

end ReciprocalSums.EllipticCurves.Isog
