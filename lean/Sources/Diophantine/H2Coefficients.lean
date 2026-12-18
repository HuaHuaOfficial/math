import DotsSelfStep

/-! The only remaining global prelift obstruction is an ordinary
continuous 2-cocycle with trivial F₂ coefficients. We keep the
corresponding local-global principle explicit, including the fixed
embeddings of the Galois groups. -/
noncomputable section
namespace DotsCurve
open AstraSelmer Module Filter
open scoped Classical Topology
variable {V : Type} [AddCommGroup V]

def CentralTwo (c : Γ ℚ → Γ ℚ → V) : Prop :=
  (∀ p : Γ ℚ × Γ ℚ, ∀ᶠ t in 𝓝 p, c t.1 t.2=c p.1 p.2) ∧
  ∀ σ τ υ, c σ τ+c (σ*τ) υ=c τ υ+c σ (τ*υ)

def CentralSplit {k : Type} [Field k] (c : Γ k → Γ k → V) : Prop :=
  ∃ b : Γ k → V, (∀ σ, ∀ᶠ τ in 𝓝 σ, b τ=b σ) ∧
    ∀ σ τ, c σ τ=b σ+b τ-b (σ*τ)

def H2Test (V : Type) [AddCommGroup V] : Prop :=
  ∀ c : Γ ℚ → Γ ℚ → V, CentralTwo c →
    (∀ v : Site, CentralSplit (fun σ τ =>
      c (resGal (placeMap v) σ) (resGal (placeMap v) τ))) →
    CentralSplit c

theorem CentralTwo.post {c : Γ ℚ → Γ ℚ → V} (hc : CentralTwo c)
    (a : V →+ ZMod 2) : CentralTwo (fun σ τ => a (c σ τ)) := by
  constructor
  · intro p
    filter_upwards [hc.1 p] with t ht
    exact congrArg a ht
  intro σ τ υ
  simpa only [map_add] using congrArg a (hc.2 σ τ υ)

theorem CentralSplit.post {k : Type} [Field k] {c : Γ k → Γ k → V} (hc : CentralSplit c)
    (a : V →+ ZMod 2) : CentralSplit (fun σ τ => a (c σ τ)) := by
  obtain ⟨b,hb,he⟩ := hc
  refine ⟨fun σ => a (b σ),?_,?_⟩
  · intro σ
    filter_upwards [hb σ] with τ hτ
    exact congrArg a hτ
  intro σ τ
  dsimp only
  rw [he,map_sub,map_add]

theorem h2_coordinates [Module (ZMod 2) V] [Finite V] (h : H2Test (ZMod 2)) :
    H2Test V := by
  let _ : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let e := (finBasis (ZMod 2) V).equivFun
  let a := fun i : Fin (finrank (ZMod 2) V) => (LinearMap.proj i ∘ₗ e.toLinearMap).toAddMonoidHom
  intro c hc hv
  have hh (i : Fin (finrank (ZMod 2) V)) :
      CentralSplit (fun σ τ => a i (c σ τ)) :=
    h _ (hc.post (a i)) (fun v => (hv v).post (a i))
  unfold CentralSplit at hh
  choose b hb he using hh
  refine ⟨fun σ => e.symm (fun i => b i σ),?_,?_⟩
  · intro σ
    filter_upwards [eventually_all.mpr (fun i => hb i σ)] with τ hτ
    exact congrArg e.symm (funext hτ)
  intro σ τ
  apply e.injective
  rw [map_sub,map_add,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
  exact funext (fun i => he i σ τ)

abbrev GeomTwo {k : Type} [Field k] (m : k) := ↥(byTwo (Geom m)).ker
variable {m : ℚ} (hm : m≠0) (hl : m≠1)

include hm hl

theorem geom_two_fixed (P : GeomTwo m) (σ : Γ ℚ) : act m σ P.val=P.val :=
  geom_fixed_of_two hm hl P.val (by
    rw [←two_smul ℕ]
    exact P.property) σ

theorem h2_geom_two (h : H2Test (ZMod 2)) : H2Test (GeomTwo m) := by
  let q : ℤˣ × ℤˣ → GeomTwo m := fun p => ⟨geomTor hm hl p.1 p.2,by
    change (2:ℕ) • geomTor hm hl p.1 p.2=0
    rw [two_smul]
    exact geomTor_double hm hl p.1 p.2⟩
  have hs : Function.Surjective q := by
    intro P
    obtain ⟨a,b,e⟩ := torsion_surjective (emb_zero hm) (emb_one hl) P.val
      (by rw [←two_smul ℕ];exact P.property)
    exact ⟨(a,b),Subtype.ext e⟩
  let _ : Finite (GeomTwo m) := Finite.of_surjective q hs
  let _ : Module (ZMod 2) (GeomTwo m) := AddCommGroup.zmodModule
    (fun P => Subtype.ext P.property)
  exact h2_coordinates h

end DotsCurve
#print axioms DotsCurve.h2_coordinates
#print axioms DotsCurve.geom_two_fixed
#print axioms DotsCurve.h2_geom_two
