import AstraTameQuotient

/-!
# Precision loss for scalar cochains

The argument divides an actual cochain only after showing its lower
coefficients vanish pointwise. Division of classes is never assumed.
-/
noncomputable section
namespace AstraTame
open AstraSelmer DotsCurve.Tower PowerSeries Filter
open scoped Classical Topology
variable {K L : Type} [Field K] [Field L] {P c : Γ K → PS}
    {m n : ℕ}

theorem coeff_right {a a' : PS} (h : ∀ j ≤ n, coeff j a=coeff j a') (b : PS) :
    coeff n (a*b)=coeff n (a'*b) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he : p.1 + p.2=n := by simpa using hp
  rw [h p.1 (by omega)]

theorem normalize_coc (hp : ActTo n P) (hc : CocTo n P c) (b : PS) :
    CocTo n P (fun σ => c σ-(P σ-1)*b) := by
  intro i hi
  constructor
  · intro σ
    have ht : ∀ j : Fin (i+1), ∀ᶠ τ in 𝓝 σ, coeff j.val (P τ)=coeff j.val (P σ) :=
      fun j => (hp.2 j.val (by omega)).1 σ
    filter_upwards [(hc i hi).1 σ,eventually_all.mpr ht] with τ hτ hτ'
    rw [map_sub,map_sub,hτ]
    have h (j : ℕ) (hj : j ≤ i) : coeff j (P τ-1)=coeff j (P σ-1) := by
      rw [map_sub,map_sub,hτ' ⟨j,by omega⟩]
    rw [coeff_right h]
  · intro σ τ
    have h (j : ℕ) (hj : j ≤ i) :
        coeff j (P (σ*τ)-1)=coeff j (P σ*P τ-1) := by
      rw [map_sub,map_sub,(hp.2 j (hj.trans hi)).2]
    rw [map_sub,(hc i hi).2,coeff_right h,←map_sub]
    congr 1
    ring

theorem normalize_vanish {a b u : PS}
    (ha : coeff n a=0) (hu : ∀ i ≤ n, coeff i u=coeff i 1) :
    coeff n (a-(u-1)*b)=0 := by
  have he (j : ℕ) (hj : j ≤ n) : coeff j (u-1)=coeff j (0:PS) := by
    rw [map_sub,hu j hj,sub_self,map_zero]
  rw [map_sub,ha,coeff_right he,zero_mul,map_zero,sub_self]

theorem divide_coc {c' : Γ K → PS}
    (hc : CocTo (n+m) P c) (he : ∀ σ, c σ=X^m*c' σ) :
    CocTo n P c' := by
  intro i hi
  constructor
  · intro σ
    filter_upwards [(hc (i+m) (by omega)).1 σ] with τ hτ
    rwa [he,he,coeff_X_pow_mul,coeff_X_pow_mul] at hτ
  · intro σ τ
    have h := (hc (i+m) (by omega)).2 σ τ
    rwa [he,he,he,mul_left_comm (P σ),←mul_add,coeff_X_pow_mul,coeff_X_pow_mul] at h

theorem coc_lower (hc : CocTo n P c) (hm : m ≤ n) : CocTo m P c :=
  fun i hi => hc i (hi.trans hm)

theorem act_lower (hp : ActTo n P) (hm : m ≤ n) : ActTo m P :=
  ⟨hp.1,fun i hi => hp.2 i (hi.trans hm)⟩

theorem strict_precision {M : Type} [Field M] {F : K →+* L} {A : K →+* M}
    (h : ∀ u : Γ K → PS, CocTo 3 P u → LocalBoundary F P u →
      (∀ σ, ∀ i ≤ 1, coeff i (u (resGal A σ))=0) →
      ∀ σ, coeff 0 (u σ)=0)
    (hc : CocTo (n+3) P c)
    (hb : ∀ σ, ∀ i ≤ n+1, coeff i (c (resGal F σ))=0)
    (ha : ∀ σ, ∀ i ≤ n+1, coeff i (c (resGal A σ))=0) :
    ∀ σ, X^(n+1) ∣ c σ := by
  have aux (m : ℕ) (hm : m ≤ n) : ∀ σ, coeff m (c σ)=0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hv (σ : Γ K) : X^m ∣ c σ :=
        X_pow_dvd_iff.mpr fun i hi => ih i hi (by omega) σ
      choose u hu using hv
      have hu' : CocTo 3 P u := divide_coc (coc_lower hc (by omega)) hu
      have hbu : LocalBoundary F P u := by
        refine ⟨0,?_⟩
        intro σ i hi
        rw [mul_zero,map_zero]
        have hh := hb σ (i+m) (by omega)
        rwa [hu,coeff_X_pow_mul] at hh
      have hau (σ : Γ M) (i : ℕ) (hi : i ≤ 1) : coeff i (u (resGal A σ))=0 := by
        have hh := ha σ (i+m) (by omega)
        rwa [hu,coeff_X_pow_mul] at hh
      intro σ
      have hh := coeff_X_pow_mul (u σ) m 0
      rw [zero_add] at hh
      rw [hu,hh,h u hu' hbu hau]
  exact fun σ => X_pow_dvd_iff.mpr fun i hi => aux i (by omega) σ

theorem boundary_precision {M : Type} [Field M] {F : K →+* L} {A : K →+* M}
    (h : ∀ u : Γ K → PS, CocTo 3 P u → LocalBoundary F P u →
      (∀ σ, ∀ i ≤ 1, coeff i (u (resGal A σ))=0) →
      ∀ σ, coeff 0 (u σ)=0)
    (hp : ActTo (n+3) P) (hc : CocTo (n+3) P c)
    (b : PS) (hb : ∀ σ, ∀ i ≤ n+1,
      coeff i (c (resGal F σ))=coeff i ((P (resGal F σ)-1)*b))
    (ha : ∀ σ, ∀ i ≤ n+1, coeff i (c (resGal A σ))=0)
    (hpA : ∀ σ, ∀ i ≤ n+1, coeff i (P (resGal A σ))=coeff i 1) :
    ∀ σ, X^(n+1) ∣ c σ-(P σ-1)*b := by
  apply strict_precision h (normalize_coc hp hc b)
  · intro σ i hi
    rw [map_sub,hb σ i hi,sub_self]
  · intro σ i hi
    exact normalize_vanish (ha σ i hi) (fun j hj => hpA σ j (hj.trans hi))

end AstraTame
#print axioms AstraTame.strict_precision
#print axioms AstraTame.boundary_precision
