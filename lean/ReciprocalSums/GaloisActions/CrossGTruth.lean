import ReciprocalSums.GaloisActions.CrossGGood

/-!
# Integral cochains on the genuine unramified quotient

Inertia is imposed on the whole complement of the permitted support,
not on a smaller family. Both the action and the cocycle descend. The
strict cohomology here uses an explicit trivialization at the chosen
dyadic embedding F.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Geometry
open ReciprocalSums.CrossPrime.Triad.Artin ReciprocalSums.CrossPrime.Triad.Relative
open ReciprocalSums.DescentCohomology.Wires (plain subset_plain off_generates)
open ReciprocalSums.DescentCohomology.Geometry (directions)
open ReciprocalSums.ResidualRepresentations (outside divisors)
open ReciprocalSums.RayClassGroups ReciprocalSums.OnePlace ReciprocalSums.Frobenius
open ReciprocalSums.Selmer (Γ Ω)
open scoped Classical Topology

variable {d r a b n : ℕ} {m w : ℚ} {S : Finset ℕ}
    {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup}
    {δ : ZI} {F : K →+* ℚ_[2]}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic}
    {z : K.fixingSubgroup} {ψ : K.fixingSubgroup →* Digit (height r)}

def qθ (ρ : Γ K →* K.fixingSubgroup)
    (θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic) (r : ℕ) :
    Γ K →* Digit (height r) := (shave (height r)).comp (θ.comp ρ)

theorem ker_group {G : Type} [Group G] {E : Type} [Monoid E] (A : G →* E) :
    ∃ V : Subgroup G, ∀ g, g∈V ↔ A g=1 := by
  let V : Subgroup G := {
    carrier := {g | A g=1}
    one_mem' := map_one A
    mul_mem' := fun {g h} hg hh => by
      change A g=1 at hg
      change A h=1 at hh
      change A (g*h)=1
      rw [map_mul,hg,hh,one_mul]
    inv_mem' := fun {g} hg => by
      change A g=1 at hg
      change A g⁻¹=1
      simpa only [map_mul,hg,mul_one,map_one] using congrArg A (inv_mul_cancel g) }
  exact ⟨V,fun _ => Iff.rfl⟩

theorem inert (s : RadicalFrame m w) (he : Intertwines i ρ)
    (hB : divisors (bad m w) ⊆ S)
    (hθ : Visible K.fixingSubgroup S θ) (hψ : Signed r z ψ)
    (hh : a+(b+1)≤height r) (hn : a+(n+1)≤height r)
    (σ : Γ K) (hσ : σ∈outside ρ r S) :
    (orbit (qθ ρ θ r) (ψ.comp ρ) hh hn σ : EndSlot (m:K) (w:K) a b n)=1 := by
  obtain ⟨j,k⟩ := directions hσ hθ hψ
  have jp : project (qθ ρ θ r) σ=0 := by
    rw [project,qθ,MonoidHom.comp_apply,MonoidHom.comp_apply,j,map_one]
    exact ZMod.val_zero
  have kp : project (ψ.comp ρ) σ=0 := by
    rw [project,MonoidHom.comp_apply,k]
    exact ZMod.val_zero
  apply LinearMap.ext
  intro x
  change ((1+Artin.S)^project (qθ ρ θ r) σ)
    (((1+W)^project (ψ.comp ρ) σ) (σact σ x))=x
  rw [jp,kp,pow_zero,pow_zero]
  apply Subtype.ext
  funext i j
  exact Geometry.fixed s he hB hσ _ (x.property.1 i j)

theorem whole (s : RadicalFrame m w) (he : Intertwines i ρ)
    (hρ : Function.Bijective ρ) (hS : ∀ p∈S, p.Prime ∧ ¬p∣2)
    (hB : divisors (bad m w) ⊆ S) (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ)
    (hθ : Visible K.fixingSubgroup S θ) (hψ : Signed r z ψ)
    (hh : a+(b+1)≤height r) (hn : a+(n+1)≤height r)
    (σ : Γ K) (hσ : σ∈ReciprocalSums.DescentCohomology.Wires.plain ρ r S) :
    (orbit (qθ ρ θ r) (ψ.comp ρ) hh hn σ : EndSlot (m:K) (w:K) a b n)=1 := by
  obtain ⟨V,hV⟩ := ker_group
    (orbit (qθ ρ θ r) (ψ.comp ρ) hh hn : Γ K →* EndSlot (m:K) (w:K) a b n)
  apply (hV σ).mp
  exact off_generates hρ hS hδ hb
    (fun τ ht => (hV τ).mpr (inert s he hB hθ hψ hh hn τ ht)) hσ

theorem equal_rows {M D : K} {u v : Γ K → ℕ}
    (hρ : Function.Bijective ρ) (hS : ∀ p∈S, p.Prime ∧ ¬p∣2)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ) :
    rows M D u v (outside ρ r S) F a b n = rows M D u v (ReciprocalSums.DescentCohomology.Wires.plain ρ r S) F a b n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
    have h₀ : x 1=0 := by simpa only [map_one] using h₅ 1
    let V : Subgroup (Γ K) := {
      carrier := {σ | x σ=0}
      one_mem' := h₀
      mul_mem' := fun {σ τ} hσ hτ => by
        change x σ=0 at hσ
        change x τ=0 at hτ
        change x (σ*τ)=0
        rw [h₆,hσ,hτ,map_zero,add_zero]
      inv_mem' := fun {σ} hσ => by
        change x σ=0 at hσ
        have h := h₆ σ⁻¹ σ
        rw [inv_mul_cancel,h₀,hσ,map_zero,add_zero] at h
        exact h.symm }
    exact ⟨h₁,h₂,h₃,fun σ hσ => off_generates hρ hS hδ hb
      (V:=V) (fun τ ht => h₄ τ ht) hσ,h₅,h₆⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hx
  exact ⟨h₁,h₂,h₃,fun σ hσ => h₄ σ (subset_plain hS hσ),h₅,h₆⟩

def cohomology (s : RadicalFrame m w) (he : Intertwines i ρ)
    (hc : Continuous ρ) (hρ : Function.Bijective ρ)
    (hS : ∀ p∈S, p.Prime ∧ ¬p∣2) (hB : divisors (bad m w) ⊆ S)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=ReciprocalSums.Frobenius.base δ)
    (hθ : Visible K.fixingSubgroup S θ) (hψ : Signed r z ψ)
    (hh : a+(b+1)≤height r) (hn : a+(n+1)≤height r) :
    Leaf (m:K) (w:K) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a b n ≃+
      Relative.H (orbit (m:=(m:K)) (D:=(w:K)) (qθ ρ θ r) (ψ.comp ρ) hh hn) (ReciprocalSums.DescentCohomology.Wires.plain ρ r S) F := by
  let e : Leaf (m:K) (w:K) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a b n ≃+
      Leaf (m:K) (w:K) (qθ ρ θ r) (ψ.comp ρ) (ReciprocalSums.DescentCohomology.Wires.plain ρ r S) F a b n :=
    AddEquiv.addSubgroupCongr (equal_rows hρ hS hδ hb)
  exact e.trans (Relative.normalize _ _ hh hn ((shave_cont _).comp (hθ.1.comp hc))
    (hψ.1.comp hc) (whole s he hρ hS hB hδ hb hθ hψ hh hn))

end ReciprocalSums.CrossPrime.Triad.Geometry
