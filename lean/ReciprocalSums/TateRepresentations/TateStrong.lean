import ReciprocalSums.Diophantine.ActualSetting

/-! Intersect the testing kernel with the termwise kernel
of *any* abelian character of the absolute group, in particular
the full dyadic cyclotomic character. No assumption identifying
that character with the determinant is used. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.Selmer Center Evaluation ReciprocalSums.TateModule
open scoped Classical

variable {m : ℚ} {χ : Quad ℚ} {τ : Γ ℚ} {U : Axes (Geom m)}
variable {I B C k : Type*} [CommMonoid B] [CommMonoid C]
    [TopologicalSpace B] [T1Space B] [Field k] [CharZero k]

def strong (I : Type*) (U : Axes (Geom m)) (θ : cutGroup χ →* B)
    (c : Γ ℚ →* C) : Subgroup (I → cutGroup χ) :=
  joint I (overCut U χ) (θ.prod (c.comp (cutGroup χ).subtype))

omit [TopologicalSpace B] [T1Space B] in
theorem strong_iff {θ : cutGroup χ →* B} {c : Γ ℚ →* C} {g : I → cutGroup χ} :
    g ∈ strong I U θ c ↔ ∀ i, overCut U χ (g i)=1 ∧ θ (g i)=1 ∧ c (g i).val=1 := by
  rw [strong,joint_iff]
  exact forall_congr' fun i => and_congr_right fun _ =>
    ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

theorem Base.strong_setting (d : Base m U χ τ)
    (u : Ultrafilter I) (ι : ℤ_[2] →+* k) {θ : cutGroup χ →* B}
    (φ : (I → B) →* k) (hc : Continuous θ)
    (ha : ∀ g, θ g*θ (reflect χ τ g)=1) (hp : ∃ x, weight θ φ x ^ 4 ≠ 1)
    (c : Γ ℚ →* C) :
    Setting (twist (weight θ φ) ι (limit u (overCut U χ)))
      (strong I U θ c) (flip I (reflect χ τ)) := by
  have w := d.setting u ι φ hc ha hp
  have incl : strong I U θ c ≤ joint I (overCut U χ) θ := by
    intro g hg
    exact joint_iff.mpr fun i => ⟨(strong_iff.mp hg i).1,(strong_iff.mp hg i).2.1⟩
  refine ⟨fun g hg => w.kernel g (incl hg),MonoidHom.normal_ker _,?_,?_,
    w.simple,w.involution,w.distinct⟩
  · intro g hg
    apply strong_iff.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := joint_iff.mp (w.stable g (incl hg)) i
    refine ⟨h₁,h₂,?_⟩
    rw [flip_app,reflect_val,map_mul,map_mul,(strong_iff.mp hg i).2.2,mul_one,
      ←map_mul,mul_inv_cancel,map_one]
  · obtain ⟨x,hx⟩ := hp
    have hψ (g : I → cutGroup χ) (hg : ∀ i, θ (g i)=1) : weight θ φ g=1 := by
      have he : each θ g=1 := funext hg
      rw [weight,MonoidHom.comp_apply,he,map_one]
    have he : weight θ φ x*weight θ φ (flip I (reflect χ τ) x)=1 := by
      rw [weight,MonoidHom.comp_apply,MonoidHom.comp_apply,←map_mul,
        show each θ x * each θ (flip I (reflect χ τ) x) = 1 from funext fun i => ha (x i),
        map_one]
    obtain ⟨r,hr,hr'⟩ := scalar d.layer d.full hc (reflect_det U τ) hψ he
    refine ⟨r,weight θ φ x^4,hx,by rw [twist_apply,hr',limit_one u hr,map_one],?_⟩
    exact fun g => ⟨word r g,comm_joint hr g,by rw [word,inv_mul_cancel_right]⟩

end ReciprocalSums.EllipticCurves.TateImage
