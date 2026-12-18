import DotsGeometricIsogeny
import DotsIsogenyAction
import DotsNonsplitSystem
import DotsOneWayTransfer
import DotsTraceKummer

/-! CP137. The actual system morphism including all completions. The
same square root maps through the same embedding used for restriction.
Surjectivity is used only on geometric points. -/
noncomputable section
namespace DotsCurve.Center
open AstraSelmer
open scoped Classical DotsCurve.Center.System

section
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
  {m D : k} {r : Ω k} {χ : Quad k}

def quotientHom (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι k D)) :
    Geom m →+ AstraJ.Geom m D :=
  Isog.geometric (AstraJ.emb_zero hm) (AstraJ.emb_one hl) (AstraJ.emb_zero hd) hr

theorem quotient_action (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι k D))
    (hχ : Cuts (-D) χ) (σ : Γ k) (P : Geom m) :
    quotientHom hm hl hd hr (System.twistOp (χ σ) (actHom m σ) P) =
      AstraJ.act m D σ (quotientHom hm hl hd hr P) :=
  Isog.galois_compat (hm:=AstraJ.emb_zero hm) (hl:=AstraJ.emb_one hl)
    (hd:=AstraJ.emb_zero hd) (hr:=hr) hχ σ P

omit [CharZero k] [CharZero L] in
theorem local_scale (e : k →+* L) (hr : r^2 = -(ι k D)) :
    (closureMap e r)^2 = -(ι L (e D)) := by
  rw [←map_pow,hr,map_neg,over_base]

omit [CharZero k] [CharZero L] in
theorem local_sign (e : k →+* L) (hχ : Cuts (-D) χ) :
    Cuts (-(e D)) (AstraSelmer.restrict e χ) := by
  rw [←map_neg]
  exact hχ.restrict e

theorem quotient_local (e : k →+* L) (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hr : r^2 = -(ι k D)) (P : Geom m) :
    AstraJ.mapGeom e m D (quotientHom hm hl hd hr P) =
    quotientHom ((map_ne_zero_iff e e.injective).mpr hm) ((map_ne_one_iff e e.injective).mpr hl)
      ((map_ne_zero_iff e e.injective).mpr hd) (local_scale e hr) (mapGeom e m P) :=
  Isog.map_compat (hm:=AstraJ.emb_zero hm) (hl:=AstraJ.emb_one hl)
    (hd:=AstraJ.emb_zero hd) (hr:=hr)
    (hn:=AstraJ.emb_zero ((map_ne_zero_iff e e.injective).mpr hm))
    (hn':=AstraJ.emb_one ((map_ne_one_iff e e.injective).mpr hl))
    (hb:=AstraJ.emb_zero ((map_ne_zero_iff e e.injective).mpr hd))
    (ht:=local_scale e hr) (closureMap e) (over_base e m) (over_base e D) rfl P
end

variable {m D : ℚ} {r : Ω ℚ} {χ : Quad ℚ}

def isogenyMap (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι ℚ D))
    (hχ : Cuts (-D) χ) : System.Map (twistSystem m χ) (nonsplit m D) where
  f := quotientHom hm hl hd hr
  g v := quotientHom ((map_ne_zero_iff (placeMap v) (placeMap v).injective).mpr hm)
    ((map_ne_one_iff (placeMap v) (placeMap v).injective).mpr hl)
    ((map_ne_zero_iff (placeMap v) (placeMap v).injective).mpr hd)
    (local_scale (placeMap v) hr)
  eq := quotient_action hm hl hd hr hχ
  eqv v := quotient_action _ _ _ (local_scale (placeMap v) hr) (local_sign (placeMap v) hχ)
  map v := quotient_local (placeMap v) hm hl hd hr

theorem transfer_two (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι ℚ D))
    (hχ : Cuts (-D) χ) (x : (twistSystem m χ).Sel)
    (hx : (isogenyMap hm hl hd hr hχ).onSel x = 0) : (2:ℕ) • x = 0 := by
  have hs : Function.Surjective (isogenyMap hm hl hd hr hχ).f :=
    Isog.geometric_surj (AstraJ.emb_zero hm) (AstraJ.emb_one hl) (AstraJ.emb_zero hd) hr
  have hk (P) (h : (isogenyMap hm hl hd hr hχ).f P = 0) : (2:ℕ)^1 • P = 0 := by
    rw [pow_one]
    exact Isog.geometric_kernel (AstraJ.emb_zero hm) (AstraJ.emb_one hl)
      (AstraJ.emb_zero hd) hr P h
  simpa only [pow_one] using System.transfer_kernel _ hs hk x hx

end DotsCurve.Center
#print axioms DotsCurve.Center.quotient_action
#print axioms DotsCurve.Center.quotient_local
#print axioms DotsCurve.Center.isogenyMap
#print axioms DotsCurve.Center.transfer_two
