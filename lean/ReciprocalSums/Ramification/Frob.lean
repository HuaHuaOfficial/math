import ReciprocalSums.Ramification.Ratio

/-! Frobenius conjugation on tame local ratios, proved directly
    from the two residue actions. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.TameRamification
variable {A k : Type*} [CommRing A] [Field k] {ρ : A →+* k} {x y : A}
    {f g : A →+* A} {r s : k} {p : ℕ}

theorem Ratio.conjugate (h : Ratio ρ x y r) (hf : ∀ u, ρ (f u)=ρ u^p) :
    Ratio ρ (f x) (f y) (r^p) := by
  obtain ⟨u,v,hu,he,hr⟩ := h
  refine ⟨f u,f v,by rw [hf];exact pow_ne_zero _ hu,?_,?_⟩
  · rw [←map_mul,←map_mul,he]
  · rw [hf,hf,hr,mul_pow]

theorem Ratio.inertia (h : Ratio ρ x y r) (hg : ∀ u, ρ (g u)=ρ u) :
    Ratio ρ (g x) (g y) r := by
  simpa only [pow_one] using h.conjugate (f:=g) (p:=1) (fun u => by rw [hg,pow_one])

theorem tame_power [IsDomain A] (hx : x≠0)
    (hf : ∀ u, ρ (f u)=ρ u^p) (hg : ∀ u, ρ (g u)=ρ u)
    (he : f (g x)=g (f x)) (hu : Ratio ρ x (g x) r)
    (hv : Ratio ρ x (f x) s) (hs : s≠0) : r^p=r := by
  have h₁ := hv.comp (hu.conjugate hf)
  have h₂ := hu.comp (hv.inertia hg)
  rw [he] at h₁
  have hh := h₁.unique hx h₂
  rw [mul_comm r] at hh
  exact mul_left_cancel₀ hs hh

theorem Ratio.power (h : Ratio ρ x (g x) r) (hg : ∀ u, ρ (g u)=ρ u) (n : ℕ) :
    Ratio ρ x (g^[n] x) (r^n) := by
  induction n with
  | zero => rw [pow_zero];exact Ratio.self _ _
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact h.comp (ih.inertia hg)

theorem tame_one [IsDedekindDomain A] (hx : x≠0) (hp : 0<p)
    (hf : ∀ u, ρ (f u)=ρ u^p) (hg : ∀ u, ρ (g u)=ρ u)
    (he : f (g x)=g (f x)) {n m : ℕ}
    (hn : f^[n+1] x=x) (hm : g^[m+1] x=x) (b : ℕ) :
    Ratio ρ x (g^[(p-1)*b] x) 1 := by
  obtain ⟨u,hu,h₁⟩ := ratio_exists (ρ:=ρ) (f:=g) (fun z hz => by rw [hg];exact hz) hx hm
  obtain ⟨v,hv,h₂⟩ := ratio_exists (ρ:=ρ) (f:=f)
    (fun z hz => by rw [hf];exact pow_ne_zero _ hz) hx hn
  have hh := tame_power hx hf hg he h₁ h₂ hv
  have hs : u^(p-1)=1 := mul_right_cancel₀ hu (by
    rw [←pow_succ,Nat.sub_add_cancel hp,one_mul,hh])
  simpa only [pow_mul,hs,one_pow] using h₁.power hg ((p-1)*b)

end ReciprocalSums.TameRamification
