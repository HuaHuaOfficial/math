import ReciprocalSums.Sieve.RootQuarticFixed
import ReciprocalSums.Arithmetic.OddSwitch
import ReciprocalSums.Arithmetic.DyadicFixed

/-! The Gaussian quadratic character of Q(sqrt(-d)), d = 7 (mod 8),
cannot be the first layer of a cyclic quartic character. -/
set_option autoImplicit false
noncomputable section
namespace G5.RootQuartic
open ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace IntermediateField NumberField MulAction
open scoped Classical Topology

variable {d : ℕ} {δ i : ZI}

theorem gaussian_generator (hm : d%8=7) (hr : δ^2= -(d:ZI)) (hi : i^2= -1)
    (φ : base δ →* Digit 2)
    (he : ∀ g : base δ, lower 1 (φ g).toAdd=0 ↔ g.val • i=i) :
    ∃ g : base δ, φ g=Multiplicative.ofAdd 1 := by
  have hi0 : i≠0 := by intro h;rw [h] at hi;norm_num at hi
  obtain ⟨τ,hτ⟩ := neg_flip (p:=1) (by decide) (by simpa using hi)
  obtain ⟨σ,hσ,hsi⟩ := RootChar.gaussian_inertia hi hτ
  have hsδ : σ∈base δ := primary_fix hσ δ (-(d:ℤ))
    (by simpa using hr) (by omega)
  let g : base δ := ⟨σ,hsδ⟩
  have hg : lower 1 (φ g).toAdd≠0 := by
    intro h
    have hf := (he g).mp h
    change σ • i=i at hf
    rw [hsi] at hf
    exact RootChar.neg_root_ne hi0 hf
  have hcases : ∀ x : ZMod 4, lower 1 x≠0 → x=1 ∨ x= -1 := by decide
  rcases hcases (φ g).toAdd hg with h|h
  · exact ⟨g,Multiplicative.toAdd.injective h⟩
  refine ⟨g⁻¹,Multiplicative.toAdd.injective ?_⟩
  rw [map_inv]
  change -(φ g).toAdd=1
  rw [h,neg_neg]

theorem no_gaussian_lift (hd : d.Prime) (hm : d%8=7)
    (hr : δ^2= -(d:ZI)) (hi : i^2= -1)
    (φ : base δ →* Digit 2) (hc : Continuous φ)
    (he : ∀ g : base δ, lower 1 (φ g).toAdd=0 ↔ g.val • i=i) : False := by
  obtain ⟨g,hg⟩ := gaussian_generator hm hr hi φ he
  have hiA : (i:AA)^2= -1 := by
    have h := congrArg (algebraMap ZI AA) hi
    simpa only [map_pow,map_neg,map_one] using h
  have heA (h : base δ) : lower 1 (φ h).toAdd=0 ↔ h.val (i:AA)=(i:AA) := by
    rw [he h]
    exact ⟨fun e => congrArg (fun x : ZI => (x:AA)) e,fun e => RingOfIntegers.ext e⟩
  obtain ⟨x,y,hx,hy,hh⟩ := two_fixed_squares (base δ) (base_open δ) φ hc g hg i hiA heA
  exact ReciprocalSums.LocalTwo.no_fixed_two_squares hd hm hr hx hy hh

end G5.RootQuartic
