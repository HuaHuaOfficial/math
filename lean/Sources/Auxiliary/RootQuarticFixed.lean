import RootQuarticNorm
import AstraOneCoherent

/-! Coordinates fixed by the full open subgroup, rather than just
by one selected lift of a generator. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootQuartic
open AstraRay AstraFrob AstraOnePlace IntermediateField NumberField MulAction
open scoped Classical Topology

theorem cyclic_norm_open (H : Subgroup GI) (ho : IsOpen (H : Set GI))
    (φ : H →* Digit 2) (hc : Continuous φ) (g : H)
    (hg : φ g=Multiplicative.ofAdd 1) :
    ∃ u : AA, g.val (g.val u)=u ∧ u*g.val u= -1 ∧
      ∀ h : H, φ h=1 → h.val u=u ∧ h.val (g.val u)=g.val u := by
  let U : ClosedSubgroup GI := ⟨H,H.isClosed_of_isOpen ho⟩
  have hh : (fixedField H).fixingSubgroup=H :=
    InfiniteGalois.fixingSubgroup_fixedField U
  have h := cyclic_norm (K:=fixedField H)
  rw [hh] at h
  exact h ho φ hc g hg

theorem fixed_all {H : Subgroup GI} {φ : H →* Digit 2} {g : H}
    (hg : φ g=Multiplicative.ofAdd 1) {x : AA}
    (hk : ∀ h : H, φ h=1 → h.val x=x) (hx : g.val x=x) :
    ∀ h : H, h.val x=x := by
  let P := stabilizer H x
  have hp : g∈P := hx
  intro h
  obtain ⟨j,hj⟩ := digit_spans hg (φ h)
  have hh : h*(g^j)⁻¹∈P := hk _ (by rw [map_mul,map_inv,hj,mul_inv_cancel])
  have he := P.mul_mem hh (P.pow_mem hp j)
  have hf : h∈P := by simpa only [mul_assoc,inv_mul_cancel,mul_one] using he
  exact hf

theorem two_fixed_squares (H : Subgroup GI) (ho : IsOpen (H : Set GI))
    (φ : H →* Digit 2) (hc : Continuous φ) (g : H)
    (hg : φ g=Multiplicative.ofAdd 1) (i : AA) (hi : i^2= -1)
    (he : ∀ h : H, lower 1 (φ h).toAdd=0 ↔ h.val i=i) :
    ∃ x y : AA, (∀ h : H, h.val x=x) ∧ (∀ h : H, h.val y=y) ∧
      x^2+y^2= -1 := by
  obtain ⟨u,hu,hn,hk⟩ := cyclic_norm_open H ho φ hc g hg
  have hi0 : i≠0 := by intro h;rw [h] at hi;norm_num at hi
  have hgi : g.val i= -i := by
    have hs : (g.val i)^2=i^2 := by rw [←map_pow,hi,map_neg,map_one]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · have hh := (he g).mpr h
      rw [hg] at hh
      change (1:ZMod 2)=0 at hh
      exact False.elim ((by decide : (1:ZMod 2)≠0) hh)
    exact h
  let v := g.val u
  let x := (u+v)/2
  let y := (u-v)/(2*i)
  have hgv : g.val v=u := hu
  have hxg : g.val x=x := by
    dsimp [x]
    rw [map_div₀,map_add,map_ofNat,hgv]
    exact congrArg (fun z : AA => z/2) (add_comm v u)
  have hyg : g.val y=y := by
    dsimp [y]
    rw [map_div₀,map_sub,map_mul,map_ofNat,hgi,hgv]
    change (v-u)/(2* -i)=(u-v)/(2*i)
    rw [mul_neg,←neg_sub u v,neg_div_neg_eq]
  have hxyk (h : H) (hh : φ h=1) : h.val x=x ∧ h.val y=y := by
    obtain ⟨hhu,hhv⟩ := hk h hh
    have hhi : h.val i=i := (he h).mp (by rw [hh];exact map_zero _)
    constructor
    · dsimp [x]
      rw [map_div₀,map_add,map_ofNat,hhu,hhv]
    dsimp [y]
    rw [map_div₀,map_sub,map_mul,map_ofNat,hhu,hhv,hhi]
  refine ⟨x,y,fixed_all hg (fun h hh => (hxyk h hh).1) hxg,
    fixed_all hg (fun h hh => (hxyk h hh).2) hyg,?_⟩
  change ((u+v)/2)^2+((u-v)/(2*i))^2= -1
  calc
    ((u+v)/2)^2+((u-v)/(2*i))^2 = u*v := by
      rw [div_pow,div_pow,mul_pow,hi]
      ring
    _ = -1 := hn

end G5.RootQuartic
#print axioms G5.RootQuartic.cyclic_norm_open
#print axioms G5.RootQuartic.fixed_all
#print axioms G5.RootQuartic.two_fixed_squares
