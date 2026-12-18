import DotsWeighted

/-! CP251a. The actual corestricted cochains have the crossed law
in the integral large-level limit. We do not endow a localized
coefficient field with an ad hoc topology. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Matrix Inert TateImage
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet na_sheet

abbrev S := IntegralSheet

def coeff : ℤ_[2] →+* S := algebraMap ℤ_[2] S

theorem coeff_cont : Continuous coeff := by
  have he : coeff=(PowerSeries.C (R:=PowerSeries ℤ_[2])).comp (PowerSeries.C (R:=ℤ_[2])) := by
    apply RingHom.ext
    intro a
    exact PowerSeries.algebraMap_apply (R:=ℤ_[2]) (A:=PowerSeries ℤ_[2]) (r:=a)
  rw [he]
  exact (PowerSeries.WithPiTopology.continuous_C (R:=PowerSeries ℤ_[2])).comp
    (PowerSeries.WithPiTopology.continuous_C (R:=ℤ_[2]))

variable {χ : Quad ℚ} {m : ℚ} {B : Type*} [Group B] [Fintype B]
    {D : Distribution χ B} {X Q : Geom m} {b : ℕ} {c : D.π.ker → Geom m}

theorem raw_quotient (U : Axes (Geom m)) (e : B → S) (V₀ : Ideal S)
    (ψ : B →* (S ⧸ V₀)) (hd : ∀ j, Ideal.Quotient.mk V₀ (e j)=ψ j)
    (hp : (2:S ⧸ V₀)^b=0) (h : Descent X Q b D.π.ker c)
    (g y : cutGroup χ) (r : Fin 2) :
    Ideal.Quotient.mk V₀ (D.raw U b c e (g*y) r -
      (D.raw U b c e g r + e (D.π g) *
       ((overCut U χ g).map coeff *ᵥ D.raw U b c e y) r))=0 := by
  let π := Ideal.Quotient.mk V₀
  have he (z : cutGroup χ) (j : Fin 2) :
      π (D.raw U b c e z j)=D.weighted U b c ψ z j :=
    congrFun (raw_eval (U:=U) (a:=b) (c:=c) e π ψ hd z) j
  change π _=_
  have hr := congrFun (weighted_cross U (π.comp coeff) ψ hp h g y) r
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_two,
    map_apply,RingHom.comp_apply] at hr
  rw [map_sub,sub_eq_zero,map_add,map_mul,he,he,show π _=ψ (D.π g) from hd _]
  simpa only [mulVec,dotProduct,Fin.sum_univ_two,map_add,map_mul,he,map_apply] using hr

variable {I : Type*} {J : I → Type*} [∀ i, Group (J i)] [∀ i, Fintype (J i)]
    {u : Ultrafilter I} {a : I → ℕ} {d : ∀ i, J i → S}
    {Δ : ∀ i, Distribution χ (J i)} {C : ∀ i, (Δ i).π.ker → Geom m}
    {P Z : I → Geom m}

def transfer (u : Ultrafilter I) (Δ : ∀ i, Distribution χ (J i)) (U : Axes (Geom m))
    (a : I → ℕ) (C : ∀ i, (Δ i).π.ker → Geom m) (d : ∀ i, J i → S)
    (x : I → cutGroup χ) : V S := limVec u fun i => (Δ i).raw U (a i) (C i) (d i) (x i)

theorem crossed (U : Axes (Geom m)) (ha : Tendsto a (u:Filter I) atTop)
    (h : Compatible u d) (hc : ∀ i, Descent (P i) (Z i) (a i) (Δ i).π.ker (C i))
    (x y : I → cutGroup χ) :
    transfer u Δ U a C d (x*y) = transfer u Δ U a C d x +
      h.family (fun i => (Δ i).π (x i)) •
      ((TateImage.limit u (overCut U χ) x).map coeff *ᵥ transfer u Δ U a C d y) := by
  let f (z : I → cutGroup χ) (i : I) := (Δ i).raw U (a i) (C i) (d i) (z i)
  have hv (z : I → cutGroup χ) (r : Fin 2) :
      Tendsto (fun i => f z i r) (u:Filter I) (𝓝 (transfer u Δ U a C d z r)) :=
    toU u _
  have hw : Tendsto (fun i => d i ((Δ i).π (x i))) (u:Filter I)
      (𝓝 (h.family (fun i => (Δ i).π (x i)))) := toU u _
  have hm (r j : Fin 2) : Tendsto (fun i => coeff (overCut U χ (x i) r j))
      (u:Filter I) (𝓝 (coeff (TateImage.limit u (overCut U χ) x r j))) :=
    ((coeff_cont.comp (show Continuous (fun M : T => M r j) by fun_prop)).tendsto _).comp
      (ultra_tendsto u (fun i => overCut U χ (x i)))
  funext r
  apply sub_eq_zero.mp
  refine zero_of_quotients (u:=(u:Filter I)) (z:=fun i => f (x*y) i r -
      (f x i r + d i ((Δ i).π (x i)) * ((overCut U χ (x i)).map coeff *ᵥ f y i) r)) ?_ ?_
  · simp only [mulVec,dotProduct,Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      map_apply]
    exact (hv (x*y) r).sub ((hv x r).add (hw.mul
      (((hm r 0).mul (hv y 0)).add ((hm r 1).mul (hv y 1)))))
  intro V₀ hV
  filter_upwards [h V₀ hV,(two_small.comp ha).eventually hV] with i hi hi'
  obtain ⟨ψ,hψ⟩ := hi
  have hp : (2:S ⧸ V₀)^(a i)=0 := by
    have h₀ : Ideal.Quotient.mk V₀ ((2:S)^(a i))=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi'
    rwa [map_pow,map_ofNat] at h₀
  exact raw_quotient U (d i) V₀ ψ hψ hp (hc i) (x i) (y i) r

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.crossed

/-! CP251b. Transfer at one genuine arithmetic height of the sheet.
Both the crossed law and the compact integral provenance needed to
evaluate a varying odd power hold for these same cochains. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Center AstraSelmer G5.AstraTate Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet na_sheet

variable {χ : Quad ℚ} {m : ℚ} {I : Type*} {J : I → Type*} [∀ i, CommGroup (J i)]
    [∀ i, Fintype (J i)] {u : Ultrafilter I} {a : I → ℕ} {d : ∀ i, J i → S}
    {Δ : ∀ i, Distribution χ (J i)} {C : ∀ i, (Δ i).π.ker → Geom m}
    {P Z : I → Geom m} {R k : Type*} [CommRing R] [Field k] {n : ℕ}

def Compatible.evaluation (h : Compatible u d) (π : S →+* R) :
    (I → ∀ i, J i) →* R := π.toMonoidHom.comp (h.family.comp extract)

def chosen (u : Ultrafilter I) (Δ : ∀ i, Distribution χ (J i)) (U : Axes (Geom m))
    (a : I → ℕ) (C : ∀ i, (Δ i).π.ker → Geom m) (d : ∀ i, J i → S) (π : S →+* R)
    (x : I → cutGroup χ) : V R := fun r => π (transfer u Δ U a C d x r)

theorem chosen_cross (U : Axes (Geom m)) (ha : Tendsto a (u:Filter I) atTop)
    (h : Compatible u d) (hc : ∀ i, Descent (P i) (Z i) (a i) (Δ i).π.ker (C i))
    (π : ArithmeticFiber n →+* k) :
    Cross (twist (TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)))
        (coeffTo π) (TateImage.limit u (overCut U χ))) (chosen u Δ U a C d (atHeight π)) := by
  intro x y
  funext r
  have he (a : ℤ_[2]) : atHeight π (coeff a)=coeffTo π a := height_coeff π a
  have hs : TateImage.weight (diagonal Δ) (h.evaluation (atHeight π)) x=
      atHeight π (h.family (fun i => (Δ i).π (x i))) := rfl
  simp only [chosen,crossed U ha h hc,twist_apply,hs,smul_mulVec,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_two,map_apply,
    map_add,map_mul,he,RingHom.mapMatrix_apply]

theorem chosen_limit (U : Axes (Geom m))
    (hc : ∀ i, Descent (P i) (Z i) (a i) (Δ i).π.ker (C i))
    (π : ArithmeticFiber n →+* k) (d : ∀ i, J i → S) (u : Ultrafilter I) :
    MatrixLimit u (coeffTo π) (chosen u Δ U a C d (atHeight π)) := by
  let L : V S →ₛₗ[atHeight π] V k :=
    { toFun := fun v r => atHeight π (v r)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  let f (i : I) := (Δ i).raw U (a i) (C i) (d i)
  refine MatrixLimit.of_sheet π f L (fun i => (raw_lc U (d i) (hc i)).continuous) ?_
  intro x
  funext r
  have ht : (atU u (fun i => f i (x i))) r=transfer u Δ U a C d x r := by
    exact tendsto_nhds_unique (((continuous_apply r).tendsto _).comp
      (toU u (fun i => f i (x i)))) (toU u (fun i => f i (x i) r))
  exact congrArg (atHeight π) ht

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.chosen_cross
#print axioms DotsCurve.Derivative.Distribution.chosen_limit
