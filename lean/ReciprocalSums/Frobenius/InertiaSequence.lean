import ReciprocalSums.Frobenius.InertiaTate

/-! The same sequence has the two quartic switches, any prescribed
    finite set of odd quadratic switches, and no fixed Tate vector
    at the limit. Its limiting Galois data kills every abelian
    character of Q(Δ) unramified outside two. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.Frobenius
open NumberField Ideal MulAction ReciprocalSums.EllipticCurves ReciprocalSums.TateModule Filter
open scoped Classical Pointwise commutatorElement Topology
variable {d K : ℕ} {m ε : ℚ} {Δ w t : ZI} {σ : GI} {S : Finset ℕ}

theorem signed_sequence (s : Sample K ε m)
    (hd : d.Prime) (ho : ¬d∣2) (hΔ : Δ^2= -(d:ZI))
    (hw : w^2=Δ) (ht : t^4=2) (S : Finset ℕ) (hS : ∀ q ∈ S, Tested d q) :
    ∃ (p : ℕ → ℕ) (g u : ℕ → GI) (τ : GI),
      (∀ i, (p i).Prime ∧ i<p i ∧ AbsoluteFrob (p i) (g i) ∧ Signs Δ w t S (u i)) ∧
      Tendsto p atTop atTop ∧ Tendsto u atTop (𝓝 τ) ∧ Tendsto g atTop (𝓝 τ) ∧
      Tendsto (fun i => J_matrix s (g i)) atTop (𝓝 (J_matrix s τ)) ∧
      (J_matrix s τ-1).det≠0 := by
  obtain ⟨γ,hγ⟩ := simultaneous hd ho hΔ hw ht S hS
  obtain ⟨δ,hδ,he⟩ := signs_avoiding s hγ
  obtain ⟨p,g,j,τ,hp,hl,hj,hg⟩ := tendsto_frob δ
  exact ⟨p,g,fun i => δ^(2*j i+1),τ,fun i =>
    ⟨(hp i).1,(hp i).2.1,(hp i).2.2,hδ.odd _⟩,hl,hj,hg,
      ((J_continuous s).tendsto τ).comp hg,nonfixed_limit s _ he hj⟩

theorem same_residue {u g : ℕ → GI} {τ : GI} (hu : Tendsto u atTop (𝓝 τ))
    (hg : Tendsto g atTop (𝓝 τ)) (x : ZI) :
    ∀ᶠ i in atTop, g i • x=u i • x := by
  filter_upwards [hu.eventually (integer_stable x τ),hg.eventually (integer_stable x τ)]
    with i he hf
  exact hf.trans he.symm

end ReciprocalSums.Frobenius
