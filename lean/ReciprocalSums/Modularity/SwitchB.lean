import ReciprocalSums.PrincipalSeries.Switch

/-! Retain the old primary kernel, not the whole old family. The tested
line and the fresh line are compared at *different* readings. Comparison
is only required in the direction needed for the rank inequality. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ReciprocalSums.DescentCohomology.Shore
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.EllipticCurves.TateImage
open ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Inert ReciprocalSums.EllipticCurves.Horizontal
open ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Shear Filter Matrix IsLocalRing
open scoped Classical Topology
local notation "O" => ℤ_[2]

section
variable {X A B:Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    [AddCommGroup A] [Module O A] [AddCommGroup B] [Module O B]

lemma rank_reversal (f:X→ₗ[O]A) (g:X→ₗ[O]B)
    (h:LinearMap.ker g ≤ LinearMap.ker f) :
    Module.finrank O (LinearMap.range f)≤Module.finrank O (LinearMap.range g) := by
  have hf:=(LinearMap.ker f).finrank_quotient_add_finrank
  have hg:=(LinearMap.ker g).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq f.quotKerEquivRange] at hf
  rw [LinearEquiv.finrank_eq g.quotKerEquivRange] at hg
  have := Submodule.finrank_mono h
  omega
end

variable {χ:Quad ℚ} {I J R:Type} [Fintype J] [CommRing R] [Algebra O R]
    {u:Ultrafilter I} {m:ℚ} {U:Axes (Geom m)}
    {lam0:(I→cutGroup χ)→R} {N:Set (I→cutGroup χ)}
    {w w':World χ I R→V O} {Y:Submodule O (World χ I R→V O)}
    {t:R} {r s d:ℕ}

def replacement (Y:Submodule O (World χ I R→V O)) (g:I→cutGroup χ)
    (hw':w'∈envelope U u lam0 N):Submodule O (World χ I R→V O):=
  (Y ⊓ LinearMap.ker (readAt g)) ⊔ LinearMap.range (translates hw')

theorem replacement_le (g:I→cutGroup χ) (hw':w'∈envelope U u lam0 N)
    (P:Submodule O (World χ I R→V O)) (hy:Y ⊓ LinearMap.ker (readAt g)≤P)
    (ht:∀c:R,translates hw' c ∈ P) :
    replacement Y g hw' ≤ P := by
  refine sup_le hy ?_
  rintro _ ⟨c,rfl⟩
  exact ht c

theorem shifted_kernel (hY:Band U u lam0 N t r d w Y)
    (g σ:I→cutGroup χ) (hw':w'∈envelope U u lam0 N)
    (hi:∀c:R,readAt g (translates (hY.inside hY.line) c)=0→
      translates (hY.inside hY.line) c=0)
    (hc:∀z:R,w' (σ,z)=0→w (g,z)=0) :
    LinearMap.ker ((readAt σ).comp (translates hw')) ≤
      LinearMap.ker (translates (hY.inside hY.line)) := by
  intro c h
  apply hi
  funext v
  exact hc (c*v) (congrFun (show readAt σ (translates hw' c)=0 from h) v)

theorem switched (B:Module.Basis J O R) (hd:0<d)
    (hY:Band U u lam0 N t r d w Y)
    (g σ:I→cutGroup χ) (hw':w'∈envelope U u lam0 N)
    (hs:w'∈staged χ R u) (hk:w'∈Killed χ I (t^s)) (hn:w'≠0)
    (hw:Module.finrank O (LinearMap.range (translates hw'))=s*d)
    (hJ:∀ y∈Y,∀z:R,y (σ,z)=0)
    (hi:∀c:R,readAt g (translates (hY.inside hY.line) c)=0→
      translates (hY.inside hY.line) c=0)
    (hc:∀z:R,w' (σ,z)=0→w (g,z)=0) :
    let Z:=replacement Y g hw'
    r≤ s ∧ Band U u lam0 N t s d w' Z ∧
      Y ⊓ LinearMap.ker (readAt g) ≤ Z ⊓ LinearMap.ker (readAt σ) ∧
      r*d≤Module.finrank O (LinearMap.range ((readAt σ).comp (translates hw'))) ∧
      r*d≤Module.finrank O (Z.map (readAt σ)) := by
  intro Z
  let : Module.Finite O R:=Module.Finite.of_basis B
  let := hY.finite
  let F:=translates hw'
  have hc':=shifted_kernel hY g σ hw' hi hc
  have hl:=rank_reversal _ _ hc'
  rw [hY.width] at hl
  have hr:r≤ s:=by
    have he:LinearMap.ker F≤LinearMap.ker ((readAt σ).comp F):=by
      intro z hz
      rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
    have hle:=hl.trans (rank_reversal ((readAt σ).comp F) F he)
    rw [show Module.finrank O (LinearMap.range F)=s*d from hw] at hle
    exact Nat.le_of_mul_le_mul_right hle hd
  have hL:Y ⊓ LinearMap.ker (readAt g)≤Z:=le_sup_left
  have hR:LinearMap.range F ≤ Z:=le_sup_right
  let : Module.Finite O (Y ⊓ LinearMap.ker (readAt g) : Submodule O (World χ I R→V O)) := by
    let j: (Y ⊓ LinearMap.ker (readAt g):Submodule O (World χ I R→V O)) →ₗ[O] Y :=
      Submodule.inclusion inf_le_left
    exact Module.Finite.of_injective j (fun _ _ he=>Subtype.ext (congrArg Y.subtype he))
  let : Module.Finite O (LinearMap.range F):=
    Module.Finite.of_surjective F.rangeRestrict F.surjective_rangeRestrict
  let : Module.Finite O Z:=by
    change Module.Finite O ((Y ⊓ LinearMap.ker (readAt g)) ⊔ LinearMap.range F :
      Submodule O (World χ I R→V O))
    infer_instance
  refine ⟨hr,?_,?_,hl,?_⟩
  · have htr:∀c:R,translates hw' c∈Z:=fun c=>hR (LinearMap.mem_range_self _ c)
    refine ⟨inferInstance,
      replacement_le g hw' _ (inf_le_left.trans hY.inside) (translates_inside hw'),
      replacement_le g hw' _ (inf_le_left.trans hY.stagedAt) (translates_staged hw' hs),
      replacement_le g hw' _ ?_ ?_,?_,hn,htr,hw⟩
    · intro y hy x a
      obtain ⟨k,hk'⟩:=Nat.exists_eq_add_of_le hr
      change y (x,t^s*a)=0
      rw [hk',pow_add,mul_assoc]
      exact hY.killed hy.1 x _
    · intro c x a
      change w' (x,c*(t^s*a))=0
      rw [mul_left_comm c]
      exact hk x _
    · have e:translates hw' 1=w':=by funext x;exact congrArg w' (Prod.ext rfl (one_mul x.2))
      exact (congrArg (fun z=>z∈Z) e).mp (htr 1)
  · exact le_inf hL (fun y hy=>show readAt σ y=0 from funext (hJ y hy.1))
  · rw [LinearMap.range_comp] at hl
    exact hl.trans (Submodule.finrank_mono (Submodule.map_mono hR))

end ReciprocalSums.DescentCohomology.Shore
end
