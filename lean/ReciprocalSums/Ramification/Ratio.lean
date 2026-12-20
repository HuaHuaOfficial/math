import ReciprocalSums.Ramification.Local

/-! For an automorphism preserving a prime, the quotient of an element
    by its conjugate has a well-defined nonzero residue at that prime. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
variable {A k : Type*} [CommRing A] [Field k] {ρ : A →+* k} {x y z : A}
    {f : A →+* A} {r s : k}

theorem LocalDiv.iterate (hf : ∀ u, ρ u≠0 → ρ (f u)≠0)
    (h : LocalDiv ρ x (f x)) (n : ℕ) : LocalDiv ρ x (f^[n] x) := by
  induction n with
  | zero => exact LocalDiv.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.trans (ih.map hf)

theorem LocalDiv.iterate_rev (hf : ∀ u, ρ u≠0 → ρ (f u)≠0)
    (h : LocalDiv ρ (f x) x) (n : ℕ) : LocalDiv ρ (f^[n] x) x := by
  induction n with
  | zero => exact LocalDiv.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.map hf).trans h

def Ratio (ρ : A →+* k) (x y : A) (r : k) : Prop :=
  ∃ u v : A, ρ u≠0 ∧ u*y=v*x ∧ ρ v=r*ρ u

theorem Ratio.self (ρ : A →+* k) (x : A) : Ratio ρ x x 1 :=
  ⟨1,1,by simp,rfl,by simp⟩

theorem Ratio.comp (h : Ratio ρ x y r) (g : Ratio ρ y z s) : Ratio ρ x z (r*s) := by
  obtain ⟨u,v,hu,he,hr⟩ := h
  obtain ⟨a,b,ha,hf,hs⟩ := g
  refine ⟨u*a,v*b,by rw [map_mul];exact mul_ne_zero hu ha,?_,?_⟩
  · linear_combination u*hf+b*he
  · rw [map_mul,hr,hs,map_mul];ring

theorem Ratio.unique [IsDomain A] (hx : x≠0) (h : Ratio ρ x y r)
    (g : Ratio ρ x y s) : r=s := by
  obtain ⟨u,v,hu,he,hr⟩ := h
  obtain ⟨a,b,ha,hf,hs⟩ := g
  have hh : a*v=b*u := mul_right_cancel₀ hx (by linear_combination u*hf-a*he)
  have e := congrArg ρ hh
  rw [map_mul,map_mul,hr,hs] at e
  exact mul_right_cancel₀ (mul_ne_zero hu ha) (by linear_combination e)

theorem Ratio.notzero [IsDomain A] (hx : x≠0) (h : Ratio ρ x y r)
    (g : LocalDiv ρ y x) : r≠0 := by
  intro hr0
  obtain ⟨u,v,hu,he,hr⟩ := h
  obtain ⟨a,b,ha,hf⟩ := g
  have hh : a*u=b*v := mul_right_cancel₀ hx (by linear_combination u*hf+b*he)
  have e := congrArg ρ hh
  rw [map_mul,map_mul,hr,hr0,zero_mul,mul_zero] at e
  exact mul_ne_zero ha hu e

theorem ratio_exists [IsDedekindDomain A] (hf : ∀ u, ρ u≠0 → ρ (f u)≠0)
    (hx : x≠0) {n : ℕ} (hn : f^[n+1] x=x) :
    ∃ r : k, r≠0 ∧ Ratio ρ x (f x) r := by
  rw [Function.iterate_succ_apply'] at hn
  have hh : LocalDiv ρ x (f x) ∧ LocalDiv ρ (f x) x := by
    rcases local_div_total ρ x (f x) with h|h
    · have e := (h.iterate hf n).map hf
      rw [hn] at e
      exact ⟨h,e⟩
    have e := (h.iterate_rev hf n).map hf
    rw [hn] at e
    exact ⟨e,h⟩
  obtain ⟨⟨u,v,hu,he⟩,g⟩ := hh
  have h : Ratio ρ x (f x) (ρ v/ρ u) :=
    ⟨u,v,hu,he,(div_mul_cancel₀ _ hu).symm⟩
  exact ⟨_,h.notzero hx g,h⟩

end ReciprocalSums.TameRamification
