import AstraInertiaKernel

/-! All continuous abelian characters unramified away from two
    simultaneously tend to one on the same extracted Frobenius sequence. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Ideal MulAction Filter
open scoped Classical Pointwise Topology
variable {L : Subgroup GI} {u g : ℕ → GI} {τ : GI}

theorem restricted_limit (hL : IsOpen (L : Set GI)) (hk : ∀ i, u i ∈ dyadicKernel L)
    (hu : Tendsto u atTop (𝓝 τ)) (hg : Tendsto g atTop (𝓝 τ)) :
    ∃ (x : L) (v : ℕ → L), x.val=τ ∧
      (∀ᶠ i in atTop, (v i).val = g i) ∧ Tendsto v atTop (𝓝 x) ∧
      ∀ (B : Type*) [CommGroup B] [TopologicalSpace B] [T2Space B]
        (φ : L →* B), Continuous φ →
        (∀ σ : L, σ.val ∈ OddInertia L → φ σ=1) →
        φ x=1 ∧ Tendsto (fun i => φ (v i)) atTop (𝓝 1) := by
  have ht : τ ∈ L := (L.isClosed_of_isOpen hL).mem_of_tendsto hu
    (Eventually.of_forall (fun i => kernel_le_base L (hk i)))
  let x : L := ⟨τ,ht⟩
  let w : ℕ → L := fun i => ⟨u i,kernel_le_base L (hk i)⟩
  let v : ℕ → L := fun i => if h : g i ∈ L then ⟨g i,h⟩ else 1
  have he : ∀ᶠ i in atTop, (v i).val=g i := by
    filter_upwards [hg.eventually (hL.mem_nhds ht)] with i hi
    simp [v,show g i ∈ L from hi]
  have hw : Tendsto w atTop (𝓝 x) := tendsto_subtype_rng.mpr hu
  have hv : Tendsto v atTop (𝓝 x) := tendsto_subtype_rng.mpr
    (hg.congr' (he.mono (fun i e => e.symm)))
  refine ⟨x,v,rfl,he,hv,?_⟩
  intro B _ _ _ φ hc hi
  have hs (i : ℕ) : φ (w i)=1 := by
    obtain ⟨z,hz,hv⟩ := kernel_character φ hi (hk i)
    have e : z=w i := Subtype.ext hv
    rw [←e]
    exact hz
  have hx : φ x=1 := isClosed_singleton.mem_of_tendsto ((hc.tendsto x).comp hw)
    (Eventually.of_forall hs)
  exact ⟨hx,by rw [←hx];exact (hc.tendsto x).comp hv⟩

end G5.AstraFrob
#print axioms G5.AstraFrob.restricted_limit

