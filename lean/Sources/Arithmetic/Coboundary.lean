import DotsHalf
import AstraGeometric
import AstraTranslation

/-!
# The local Kummer condition as an actual Galois coboundary

The formula for σ(R)−R is checked in the group law on the geometric
points of the original curve.  Both the zero point and rational points
of order two are included.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve WeierstrassCurve
open scoped Classical

section Natural
variable {k L : Type*} [Field k] [Field L] [DecidableEq k] [DecidableEq L]

theorem radial_map (f : k →+* L) (d x y : k) :
    radial (f d) (f x) (f y) = f (radial d x y) := by
  unfold radial
  rw [←map_pow]
  simp only [map_eq_zero_iff f f.injective, f.injective.eq_iff,apply_ite f,map_one,
    map_div₀,map_sub,map_mul,map_ofNat]

theorem roots_map (f : k →+* L) {m : k} {n : L} (h : f m=n) (R : Points m) :
    roots (onPoints f h R) = (f (roots R).1,f (roots R).2) := by
  cases R with
  | zero =>
    change ((1:L),1)=(f 1,f 1)
    rw [map_one]
  | some x y he =>
    rw [onPoints_some,roots_some,roots_some]
    rw [←h,←map_one f,←map_sub,←map_sub,radial_map,radial_map]

end Natural

variable {k : Type*} [Field k] [CharZero k] {m a b : k} {χ ψ : Quad k}
    (hm : m ≠ 0) (hl : m ≠ 1)

omit [CharZero k] in
theorem emb_zero (hm : m ≠ 0) : ι k m ≠ 0 :=
  fun h => hm ((ι k).injective (h.trans (map_zero (ι k)).symm))
omit [CharZero k] in
theorem emb_one (hl : m ≠ 1) : ι k m ≠ 1 :=
  fun h => hl ((ι k).injective (h.trans (map_one (ι k)).symm))

def geomTor (u v : ℤˣ) : Geom m := torsion (emb_zero hm) (emb_one hl) u v

theorem geomTor_double (u v : ℤˣ) : geomTor hm hl u v + geomTor hm hl u v = 0 :=
  torsion_double _ _ u v

theorem geomTor_fixed (σ : Γ k) (u v : ℤˣ) :
    act m σ (geomTor hm hl u v) = geomTor hm hl u v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    simp [geomTor,T₀,T₁,Tₘ,ι]

omit [CharZero k] in
theorem roots_act (σ : Γ k) (R : Geom m) :
    roots (act m σ R) = (σ (roots R).1,σ (roots R).2) :=
  roots_map σ.toRingHom (n:=ι k m) (σ.commutes m) R

include hm hl in
theorem geom_fixed_of_two (R : Geom m) (hr : R+R=0) (σ : Γ k) : act m σ R = R := by
  obtain ⟨u,v,rfl⟩ := torsion_surjective (emb_zero hm) (emb_one hl) R hr
  exact geomTor_fixed hm hl σ u v

theorem roots_action_iff (R : Geom m) (σ : Γ k) (hs : act m σ (R+R) = R+R)
    (u v : ℤˣ) :
    act m σ R = R+geomTor hm hl u v ↔
    σ (roots R).1 = sign (Ω k) u * (roots R).1 ∧
    σ (roots R).2 = sign (Ω k) v * (roots R).2 := by
  have htwo : act m σ R - R + (act m σ R - R) = 0 := by
    rw [sub_add_sub_comm,←act_add,hs,sub_self]
  obtain ⟨c,d,he⟩ := torsion_surjective (emb_zero hm) (emb_one hl) _ htwo
  have ha : act m σ R = R + geomTor hm hl c d := by
    rw [geomTor,he]
    abel
  have ht : roots (act m σ R) =
      (sign (Ω k) c * (roots R).1,sign (Ω k) d * (roots R).2) := by
    by_cases hr : R+R=0
    · have hf := geom_fixed_of_two hm hl R hr σ
      rw [hf,sub_self] at he
      obtain ⟨rfl,rfl⟩ := (torsion_eq_zero (emb_zero hm) (emb_one hl)).mp he
      rw [hf,sign_one,one_mul,one_mul]
    rw [ha]
    exact translate_torsion _ _ R hr c d
  rw [roots_act] at ht
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ht
  obtain ⟨hn,hp⟩ := roots_ne (emb_zero hm) (emb_one hl) R
  rw [ha,add_right_inj]
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := torsion_injective (emb_zero hm) (emb_one hl) h
    exact ⟨h₁,h₂⟩
  rintro ⟨hc,hd⟩
  have hcu := sign_inj (Ω k) (mul_right_cancel₀ hn (h₁.symm.trans hc))
  have hdv := sign_inj (Ω k) (mul_right_cancel₀ hp (h₂.symm.trans hd))
  rw [hcu,hdv]

theorem action_iff_square {x : k} {r : Ω k} (hχ : Cuts a χ)
    (hr : r ≠ 0) (he : r^2=ι k x) :
    (∀ σ : Γ k, σ r = sign (Ω k) (χ σ) * r) ↔ IsSquare (x/a) := by
  constructor
  · intro hσ
    exact ((Cuts.eq_iff (χ:=χ) (a:=x) ⟨r,hr,he,hσ⟩ hχ)).mp rfl
  intro hs
  have hx : x≠0 := fun h => pow_ne_zero 2 hr (by rw [he,h,map_zero])
  obtain ⟨ψ,hψ⟩ := cuts_exists hx
  have h := (hψ.eq_iff hχ).mpr hs
  subst ψ
  exact hψ.action he

/-- A pair of continuous quadratic characters viewed as a cocycle in
geometric two-torsion.  Being a coboundary is tested in the full group
of geometric points. -/
def Trivial (χ ψ : Quad k) : Prop :=
  ∃ R : Geom m, ∀ σ : Γ k, act m σ R = R + geomTor hm hl (χ σ) (ψ σ)

theorem represents_iff [DecidableEq k] (hχ : Cuts a χ) (hψ : Cuts b ψ)
    {P : Points m} {R : Geom m} (hR : R+R=base m P) :
    Represents P a b ↔ ∀ σ : Γ k, act m σ R = R + geomTor hm hl (χ σ) (ψ σ) := by
  have hs (σ : Γ k) : act m σ (R+R) = R+R := by rw [hR,act_base]
  have h := roots_sq R
  rw [hR,base_pair] at h
  obtain ⟨h1,h2⟩ := roots_ne (emb_zero hm) (emb_one hl) R
  simp_rw [fun σ => roots_action_iff hm hl R σ (hs σ) (χ σ) (ψ σ)]
  rw [forall_and,action_iff_square hχ h1 h.1,action_iff_square hψ h2 h.2]
  rfl

include hm hl in
theorem geometric_half (R : Geom m) : ∃ S : Geom m, S+S=R := by
  have sq (x : Ω k) : IsSquare x := by
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq x (show 0<2 by decide)
    exact (isSquare_iff_exists_sq _).mpr ⟨s,hs.symm⟩
  exact half_of_pair (emb_zero hm) (emb_one hl) R (sq _) (sq _)

/-- The exact split covering used in the descent is locally soluble iff
its actual geometric two-torsion cocycle is a coboundary. -/
theorem cover_iff_trivial (hχ : Cuts a χ) (hψ : Cuts b ψ) :
    Cover m a b ↔ Trivial hm hl χ ψ := by
  rw [cover_point hm hl hχ.ne hψ.ne]
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨R,hR⟩ := geometric_half hm hl (base m P)
    exact ⟨R,(represents_iff hm hl hχ hψ hR).mp hP⟩
  rintro ⟨R,hR⟩
  have hfix : ∀ σ : Γ k, act m σ (R+R)=R+R := by
    intro σ
    rw [act_add,hR,add_add_add_comm,geomTor_double,add_zero]
  obtain ⟨P,hP⟩ := (act_fixed _).mp hfix
  exact ⟨P,(represents_iff hm hl hχ hψ hP.symm).mpr hR⟩

end AstraSelmer
#print axioms AstraSelmer.roots_action_iff
#print axioms AstraSelmer.geometric_half
#print axioms AstraSelmer.cover_iff_trivial
