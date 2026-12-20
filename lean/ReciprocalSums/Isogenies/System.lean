import ReciprocalSums.Diophantine.GeometricIsogeny
import ReciprocalSums.Isogenies.Action
import ReciprocalSums.Diophantine.NonsplitSystem
import ReciprocalSums.Diophantine.OneWayTransfer
import ReciprocalSums.TraceForms.Kummer

/-! The actual system morphism including all completions. The
same square root maps through the same embedding used for restriction.
Surjectivity is used only on geometric points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open ReciprocalSums.Selmer
open scoped Classical ReciprocalSums.EllipticCurves.Center.System

section
variable {k L : Type} [Field k] [Field L] [CharZero k] [CharZero L]
  {m D : k} {r : Ω k} {χ : Quad k}

def quotientHom (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι k D)) :
    Geom m →+ ReciprocalSums.SelmerCompanions.Geom m D :=
  Isog.geometric (ReciprocalSums.SelmerCompanions.emb_zero hm) (ReciprocalSums.SelmerCompanions.emb_one hl) (ReciprocalSums.SelmerCompanions.emb_zero hd) hr

theorem quotient_action (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -(ι k D))
    (hχ : Cuts (-D) χ) (σ : Γ k) (P : Geom m) :
    quotientHom hm hl hd hr (System.twistOp (χ σ) (actHom m σ) P) =
      ReciprocalSums.SelmerCompanions.act m D σ (quotientHom hm hl hd hr P) :=
  Isog.galois_compat (hm:=ReciprocalSums.SelmerCompanions.emb_zero hm) (hl:=ReciprocalSums.SelmerCompanions.emb_one hl)
    (hd:=ReciprocalSums.SelmerCompanions.emb_zero hd) (hr:=hr) hχ σ P

omit [CharZero k] [CharZero L] in
theorem local_scale (e : k →+* L) (hr : r^2 = -(ι k D)) :
    (closureMap e r)^2 = -(ι L (e D)) := by
  rw [←map_pow,hr,map_neg,over_base]

omit [CharZero k] [CharZero L] in
theorem local_sign (e : k →+* L) (hχ : Cuts (-D) χ) :
    Cuts (-(e D)) (ReciprocalSums.Selmer.restrict e χ) := by
  rw [←map_neg]
  exact hχ.restrict e

theorem quotient_local (e : k →+* L) (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hr : r^2 = -(ι k D)) (P : Geom m) :
    ReciprocalSums.SelmerCompanions.mapGeom e m D (quotientHom hm hl hd hr P) =
    quotientHom ((map_ne_zero_iff e e.injective).mpr hm) ((map_ne_one_iff e e.injective).mpr hl)
      ((map_ne_zero_iff e e.injective).mpr hd) (local_scale e hr) (mapGeom e m P) :=
  Isog.map_compat (hm:=ReciprocalSums.SelmerCompanions.emb_zero hm) (hl:=ReciprocalSums.SelmerCompanions.emb_one hl)
    (hd:=ReciprocalSums.SelmerCompanions.emb_zero hd) (hr:=hr)
    (hn:=ReciprocalSums.SelmerCompanions.emb_zero ((map_ne_zero_iff e e.injective).mpr hm))
    (hn':=ReciprocalSums.SelmerCompanions.emb_one ((map_ne_one_iff e e.injective).mpr hl))
    (hb:=ReciprocalSums.SelmerCompanions.emb_zero ((map_ne_zero_iff e e.injective).mpr hd))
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
    Isog.geometric_surj (ReciprocalSums.SelmerCompanions.emb_zero hm) (ReciprocalSums.SelmerCompanions.emb_one hl) (ReciprocalSums.SelmerCompanions.emb_zero hd) hr
  have hk (P) (h : (isogenyMap hm hl hd hr hχ).f P = 0) : (2:ℕ)^1 • P = 0 := by
    rw [pow_one]
    exact Isog.geometric_kernel (ReciprocalSums.SelmerCompanions.emb_zero hm) (ReciprocalSums.SelmerCompanions.emb_one hl)
      (ReciprocalSums.SelmerCompanions.emb_zero hd) hr P h
  simpa only [pow_one] using System.transfer_kernel _ hs hk x hx

end ReciprocalSums.EllipticCurves.Center
