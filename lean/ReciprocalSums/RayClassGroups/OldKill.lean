import ReciprocalSums.RayClassGroups.OldFrob

/-!
# Eliminating old odd inertia with loss of one coefficient

The step uses the actual Frobenius action on inertia. No freeness
or local-complex inflation hypothesis is required.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open ReciprocalSums.EllipticCurves.Tower Ideal PowerSeries
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {p n j : ℕ} {ξ : Γ K →* Digit n} {σ τ : Γ K} {c : Γ K → PS}
    {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p]

theorem Intertwines.kill_at (he : Intertwines i ρ) (ho : ¬p∣2)
    (hf : ∀ x : ZI, Ideal.Quotient.mk Q ((ρ σ).val • x)=(Ideal.Quotient.mk Q x)^p)
    (hg : InQ Q (ρ τ).val)
    (hξ : Continuous ξ) (ht : ξ τ=1) (hl : coeff 1 (series ξ σ)=1)
    (hc : CocTo (j+1) (series ξ) c) :
    ∀ l ≤ j, coeff l (c τ)=0 := by
  let a := σ⁻¹*τ*σ
  have hker : IsOpen (ξ.ker:Set (Γ K)) :=
    (isOpen_discrete ({1}:Set (Digit n))).preimage hξ
  have ha : ξ a=1 := by rw [show a=σ⁻¹*τ*σ from rfl,map_mul,map_mul,map_inv,ht,mul_one,inv_mul_cancel]
  have heq (l : ℕ) (h : l ≤ j+1) : coeff l (c τ)=coeff l (c a) := by
    have hq : CharOn ξ.ker (fun x => coeff l (c x)) := by
      refine ⟨(hc l h).1,?_⟩
      intro x hx y _
      dsimp only
      rw [(hc _ h).2,series_one (MonoidHom.mem_ker.mp hx),one_mul,map_add]
    exact he.inertia_bit hker hq ho hf hg ht ha
  have hv : coeff 1 (series ξ σ-1)≠0 := by rw [map_sub,hl,coeff_one];simp
  intro l h
  rw [heq l (by omega)]
  refine coeff_cancel_low hv ?_ l h
  intro k hk
  have hga : τ*σ=σ*a := by simp [a,←mul_assoc]
  have hh := congrArg (fun u => coeff k (c u)) hga
  rw [(hc _ hk).2 τ σ,(hc _ hk).2 σ a,series_one ht,one_mul,map_add,map_add,heq _ hk,add_comm] at hh
  rw [mul_sub,mul_one,mul_comm (c a),map_sub,sub_eq_zero]
  exact (add_left_cancel hh).symm

end ReciprocalSums.RayClassGroups


/-!
# Full old odd support on the selected companion

The old primes are allowed in the cochain. One additional scalar
coefficient removes all of them at once, before applying the global
dyadic obstruction.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols Ideal PowerSeries
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA}

def OutsideOld (ρ : Γ K →* K.fixingSubgroup) (r : ℕ) (S : Finset ℕ)
    (j : ℕ) (c : Γ K → PS) : Prop :=
  ∀ τ : Γ K, Off (2*(r:ZI)) (ρ τ).val →
    (∀ p ∈ S, ¬AtInertia p (ρ τ).val) → ∀ l ≤ j, coeff l (c τ)=0

variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r j : ℕ} [hr : Fact r.Prime] {δ α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI} {s : K.fixingSubgroup}
    {χ : K.fixingSubgroup →* Digit n} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {θ : K.fixingSubgroup →* ReciprocalSums.OnePlace.Dyadic} {c : Γ K → PS}

theorem Signed.remove_old (hχ : Signed r s χ)
    (he : Intertwines i ρ) (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hs : ScalarBound f (χ.comp ρ))
    (hc : CocTo (j+1) (series (χ.comp ρ)) c) (hu : OutsideOld ρ r S j c) :
    TrivialAway ρ r j c := by
  intro τ ht
  by_cases hh : ∀ p ∈ S, ¬AtInertia p (ρ τ).val
  · exact hu τ ht hh
  push Not at hh
  obtain ⟨p,hp,htp⟩ := hh
  obtain ⟨hpr,ho⟩ := hS p hp
  let : Fact p.Prime := ⟨hpr⟩
  obtain ⟨Q,hQ,hcp,hτ⟩ := htp
  obtain ⟨g,hg⟩ := abs_frob_at (p:=p) Q
  have hg' : AbsoluteFrob p g := ⟨Q,hQ,hcp,hg⟩
  have hgK := (hθ.2.2.2.2.2 p hp).1 g hg'
  obtain ⟨σ,hσ⟩ := he.bijective.2 ⟨g,hgK⟩
  have hσ' : (ρ σ).val=g := congrArg Subtype.val hσ
  have hτ' : χ (ρ τ)=1 := by
    apply hχ.2.2.1
    obtain ⟨U,hU,hn,ht'⟩ := ht
    exact ⟨U,hU,fun h₀ => hn (U.mul_mem_left _ h₀),ht'⟩
  obtain ⟨κ,hκ,hlin⟩ := hs.2.2.2.2.1
  exact he.kill_at (σ:=σ) (Q:=Q) ho (by rw [hσ'];exact hg) hτ hs.1 hτ'
    ((hlin σ).trans (he.old_bit h.mod8 ho (h.symbols p hp) hκ (by rw [hσ'];exact hg'))) hc

theorem Signed.old_bound (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hθ : Visible K.fixingSubgroup S θ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hs : ScalarBound f (χ.comp ρ)) (F : K →+* ℚ_[2]) (hj : j+4<2^n)
    (b : PS) (hc : CocTo (j+4) (series (χ.comp ρ)) c)
    (hu : OutsideOld ρ r S (j+3) c)
    (hb : ∀ σ, ∀ l ≤ j+1,
      coeff l (c (resGal F σ))=coeff l ((series (χ.comp ρ) (resGal F σ)-1)*b)) :
    ∀ σ, X^(j+1)∣c σ-(series (χ.comp ρ) σ-1)*b :=
  hχ.inertia_bound ho he hρ h hs F (by omega) b (coc_lower hc (by omega))
    (hχ.remove_old he hθ hS h hs hc hu) hb

end ReciprocalSums.RayClassGroups
