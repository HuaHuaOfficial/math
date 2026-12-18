import DotsCoinduction
import DotsPairQuotient

/-! CP124. All local conditions survive coinduction, including nonsplit
places. Hence a true integral Shapiro isomorphism of the primary quotients. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology
variable (D : System) (χ : Quad ℚ) {s : Γ ℚ}

theorem assembled_local (hs : χ s ≠ 1) (f : D.hcycles χ) :
    (D.paired χ).locallySplit (D.assembled χ s f) := by
  intro v
  let δ (σ : Γ (atSite v)) := χ (resGal (placeMap v) σ)
  let g (σ : Γ (atSite v)) := (D.r v).prodMap (D.r v)
    (D.assembled χ s f (resGal (placeMap v) σ))
  have he (a : ℤˣ) : ∃ P : D.B v, ∀ σ, δ σ = 1 →
      slot a (g σ) = D.ρv v σ P - P := by
    obtain ⟨P,hP⟩ := f.property.2.2.2.2 v (rep s a)
    refine ⟨P,fun σ h => ?_⟩
    unfold g
    rw [slot_map,slot_assembled,D.row_fixed _ _ _ _ _ h,hP σ h]
  obtain ⟨P,hP⟩ := he 1
  have h1 (σ) (h : δ σ = 1) : (g σ).1 = D.ρv v σ P - P := by
    simpa [slot] using hP σ h
  change ∃ R : D.B v × D.B v, ∀ σ, pairOp (δ σ) (D.ρv v σ) R - R = g σ
  by_cases hh : ∀ σ, δ σ = 1
  · obtain ⟨Q,hQ⟩ := he (-1)
    refine ⟨(P,Q),fun σ => ?_⟩
    rw [pairOp,ite_eq_left (hh σ)]
    apply Prod.ext
    · exact (h1 σ (hh σ)).symm
    · simpa [slot] using (hQ σ (hh σ)).symm
  obtain ⟨τ,hτ⟩ := not_forall.mp hh
  have hd (σ τ) : δ (σ*τ) = δ σ * δ τ := by simp only [δ,map_mul]
  have hg (σ τ) : g (σ*τ) = pairOp (δ σ) (D.ρv v σ) (g τ) + g σ := by
    unfold g δ
    rw [map_mul,D.assembled_mul χ s hs,map_add,paired_map _ _ (D.equiv v σ)]
  exact ⟨_,fun σ => (pair_primitive δ (D.ρv v) hd (D.mulv v) g hg τ hτ P h1 σ).symm⟩

theorem assembled_cycle (hs : χ s ≠ 1) (f : D.hcycles χ) :
    D.assembled χ s f ∈ (D.paired χ).cycles := by
  refine ⟨D.assembled_mul χ s hs f,?_,?_,D.assembled_local χ hs f⟩
  · filter_upwards [D.row_stable χ s f 1, D.row_stable χ s f (-1)] with σ h₁ h₂
    exact Prod.ext h₁ h₂
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.2.1
  have ht (a : ℤˣ) (σ : Γ ℚ) : (2:ℕ)^n • D.row χ s f a σ = 0 := by
    rw [row,←map_nsmul,show (2:ℕ)^n • f.val (shift χ s a σ)=0 from congrFun hn _,map_zero]
  exact mem_primaryComponent.mpr ⟨n,funext fun σ => Prod.ext (ht _ σ) (ht _ σ)⟩

def coinduced (hs : χ s ≠ 1) (f : D.hcycles χ) : (D.paired χ).cycles :=
  ⟨D.assembled χ s f,D.assembled_cycle χ hs f⟩

theorem restrict_assembled (hs : χ s ≠ 1) (f : D.hcycles χ) :
    D.restrictHalf χ (D.coinduced χ hs f) = f := by
  apply Subtype.ext
  funext σ
  rw [restrict_apply]
  by_cases h : χ σ = 1
  · rw [ite_eq_left h]
    change D.row χ s f 1 σ = f.val σ
    rw [D.row_fixed _ _ _ _ _ h]
    simp [rep,D.one]
  rw [ite_eq_right h,f.property.1 σ h]

theorem shapiro_surjective (hs : χ s ≠ 1) : Function.Surjective (D.shapiro χ) := by
  intro x
  obtain ⟨f,rfl⟩ := D.hcls_surj χ x
  exact ⟨(D.paired χ).cls (D.coinduced χ hs f),
    by rw [D.shapiro_cls,D.restrict_assembled]⟩

def shapiroIso (hs : χ s ≠ 1) : (D.paired χ).Sel ≃+ D.HSel χ :=
  AddEquiv.ofBijective (D.shapiro χ) ⟨D.shapiro_injective χ hs,D.shapiro_surjective χ hs⟩

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.assembled_local
#print axioms DotsCurve.Center.System.shapiroIso
