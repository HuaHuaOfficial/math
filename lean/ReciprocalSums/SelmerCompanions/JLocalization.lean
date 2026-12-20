import ReciprocalSums.SelmerCompanions.JRealizes
import ReciprocalSums.SelmerCompanions.JTranslate

/-!
# Functoriality and the affine point formula for a moving square root
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
open ReciprocalSums.Selmer (Ω Γ ι sign resGal)
open ReciprocalSums.Arithmetic.Twisted
open scoped Classical

variable {k L : Type} [Field k] [Field L] {m D u v x y : k} {f : ZOne m D}

theorem root_lift (e : k →+* L) {s : Ω L} (hs : s^2=ι L (e m)) :
    ∃ r : Ω k, r^2=ι k m ∧ closureMap e r=s := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (ι k m) (show 0<2 by decide)
  have he : (closureMap e r)^2=s^2 := by rw [←map_pow,hr,over_base,hs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact ⟨r,hr,h⟩
  exact ⟨-r,neg_root hr,by rw [map_neg,h,neg_neg]⟩

theorem Realizes.restrict (e : k →+* L) (h : Realizes f u v) :
    Realizes (resZ e m D f) (e u) (e v) := by
  obtain ⟨z,hz⟩ := h
  let Z (s : Ω L) := closureMap e (z (Function.invFun (closureMap e) s))
  have hZ (r : Ω k) : Z (closureMap e r) = closureMap e (z r) := by
    unfold Z;rw [Function.leftInverse_invFun (closureMap e).injective r]
  refine ⟨Z,fun s hs => ?_⟩
  obtain ⟨r,hr,rfl⟩ := root_lift e hs
  rw [hZ]
  refine ⟨(map_ne_zero_iff _ (closureMap e).injective).mpr (hz r hr).1,?_,fun σ => ?_⟩
  · rw [←map_pow,(hz r hr).2.1,evalPair,evalPair,map_add,map_mul,map_add,
      map_one,over_base,over_base]
  rw [←over_act,←over_act,hZ,wt_restrict,(hz r hr).2.2,map_mul,ReciprocalSums.Selmer.map_sign]


theorem eval_affine {r : Ω k} (hr : r^2=ι k m) (x D : k) :
    evalPair (x+D*(1-m)) (-2*D) r=ι k x-root (ι k D) r := by
  simp only [evalPair,root,map_mul,map_add,map_sub,map_one,map_neg,map_ofNat,←hr]
  ring

theorem boundary_base (P : Points m D) : boundary m D (base m D P)=0 :=
  Subtype.ext (funext fun σ => sub_eq_zero.mpr (act_base σ P))

theorem boundary_double {R : Geom m D} {P : Points m D}
    (h : R+R=base m D P) : boundary m D R+boundary m D R=0 := by
  rw [←map_add,h,boundary_base]

variable [CharZero k]
theorem realizes_half (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (hx : (J m D).Nonsingular x y) (hy : y≠0) {R : Geom m D}
    (h : R+R=base m D (.some x y hx)) :
    Realizes (boundary m D R) (x+D*(1-m)) (-2*D) := by
  have hf := boundary_double h
  have hn : R+R≠0 := by rw [h];intro h';cases h'
  let H := (nonsingular_map (ι k) (m:=m) (D:=D) rfl rfl _ _).mpr hx
  have hh : R+R=.some (ι k x) (ι k y) H := h
  refine ⟨fun r => witness r R,fun r hr => ?_⟩
  have hx' : ι k x≠root (ι k D) r := by
    intro h'
    exact pow_ne_zero 2 (emb_zero hy) (by rw [(split_eq hr).mp H.1,h'];ring)
  have he := witness_sq hr R H hh hx'
  refine ⟨fun e => sub_ne_zero.mpr hx' (by rw [←he,show witness r R=0 from e];ring),
    he.trans (eval_affine hr x D).symm,fun σ => ?_⟩
  have ha : act m D σ R=R+(boundary m D R).val σ := by
    rw [boundary_apply];abel
  calc
    _ = witness (σ r) (act m D σ R) :=
      (witness_map (r:=r) σ.toRingHom (σ.commutes m) (σ.commutes D) R).symm
    _ = _ := by
      rw [ha]
      exact translate_two (emb_zero hm) (emb_one hl) (emb_zero hd) (act_root hr σ)
        R _ hn (double_val hf σ)

end ReciprocalSums.SelmerCompanions
