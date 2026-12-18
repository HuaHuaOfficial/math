import DotsCharacterSystems

/-! CP119. Restriction of a two-component cocycle at a nonsplit site.
The first projection alone detects coboundaries on the index-two
kernel. The formula constructs the other primitive. No division by two. -/
noncomputable section
namespace DotsCurve.Center.System
open scoped Classical
variable {G X : Type} [Group G] [AddCommGroup X]
  (δ : G → ℤˣ) (ρ : G → X →+ X)
  (hδ : ∀ a b, δ (a*b) = δ a * δ b)
  (hρ : ∀ a b x, ρ (a*b) x = ρ a (ρ b x))
  (f : G → X × X)
  (hf : ∀ a b, f (a*b) = pairOp (δ a) (ρ a) (f b) + f a)
  (s : G) (hs : δ s ≠ 1) (x : X)
  (hx : ∀ a, δ a = 1 → (f a).1 = ρ a x - x)

include hδ hρ hf hs hx in
theorem pair_primitive (a : G) :
    f a = pairOp (δ a) (ρ a) (x,ρ s x - (f s).2) - (x,ρ s x - (f s).2) := by
  have hneg := (Int.units_eq_one_or (δ s)).resolve_left hs
  have first (b : G) : (f b).1 = ρ b (if δ b = 1 then x else ρ s x - (f s).2) - x := by
    by_cases h : δ b = 1
    · rw [ite_eq_left h,hx b h]
    have hh := hx (b*s) (by
      rw [hδ,(Int.units_eq_one_or (δ b)).resolve_left h,hneg]
      simp)
    rw [hf,pairOp,ite_eq_right h,Prod.fst_add,hρ] at hh
    change ρ b (f s).2 + (f b).1 = _ at hh
    rw [ite_eq_right h,map_sub,eq_sub_iff_add_eq'.mpr hh]
    abel
  have second : (f a).2 = ρ a (if δ a = 1 then ρ s x - (f s).2 else x) -
      (ρ s x - (f s).2) := by
    let b := s⁻¹*a
    have ha : s*b=a := mul_inv_cancel_left s a
    have hh : (f a).2 = ρ s (f b).1 + (f s).2 := by
      rw [←ha,hf,pairOp,ite_eq_right hs]
      rfl
    have htest : δ a = 1 ↔ ¬ δ b = 1 := by
      rw [←ha,hδ,hneg]
      rcases Int.units_eq_one_or (δ b) with h|h <;> simp [h]
    rw [hh,first b,map_sub,←hρ,ha,if_congr htest rfl rfl,ite_not]
    abel
  apply Prod.ext
  · rw [first]
    by_cases h : δ a = 1 <;> simp [pairOp,h]
  · rw [second]
    by_cases h : δ a = 1 <;> simp [pairOp,h]

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.pair_primitive
