import AstraRayV

/-!
# Two elements with only one possible obstruction exponent
-/
noncomputable section
namespace AstraRay
open NumberField
open scoped Classical

theorem dependent_weights (k a b : ℕ) :
    ∃ u v : ℕ, 2^k ∣ u*a+v*b ∧ (Odd u ∨ Odd v) := by
  induction k generalizing a b with
  | zero => exact ⟨1,0,by simp,Or.inl odd_one⟩
  | succ k ih =>
    let m := 2^(k+1)
    have hm : 1 ≤ m := by change 0 < m;unfold m;positivity
    have hu (x y : ℕ) : m ∣ x*y + ((m-1)*y)*x := by
      refine ⟨y*x,?_⟩
      conv_rhs => lhs;rw [←Nat.sub_add_cancel hm]
      ring
    rcases Nat.even_or_odd a with ha|ha
    · rcases Nat.even_or_odd b with hb|hb
      · obtain ⟨c,hc⟩ := ha
        obtain ⟨d,hd⟩ := hb
        obtain ⟨u,v,h,h'⟩ := ih c d
        refine ⟨u,v,?_,h'⟩
        rw [hc,hd,pow_succ',show u*(c+c)+v*(d+d)=2*(u*c+v*d) by ring]
        exact mul_dvd_mul (dvd_refl _) h
      exact ⟨b,(m-1)*a,hu b a,Or.inl hb⟩
    exact ⟨(m-1)*b,a,by rw [add_comm _ (a*b)];exact hu a b,Or.inr ha⟩

variable {U : Type*} [CommGroup U] {n : ℕ}

theorem odd_red (hn : Odd n) (x : V U) : x^n=x := by
  obtain ⟨k,rfl⟩ := hn
  rw [pow_succ,pow_mul,sq,red_sq,one_pow,one_mul]

theorem even_red (hn : Even n) (x : V U) : x^n=1 := by
  obtain ⟨k,rfl⟩ := hn
  rw [pow_add,red_sq]

theorem dependent_consequence (F : V U →* V U)
    (h : ∀ x y : V U, ∃ u v : ℕ, (Odd u ∨ Odd v) ∧ x^u*y^v ∈ (step F).range) :
    ∃ a : V U, ∀ x, ∃ (e : Fin 2) (z : V U), x=a^e.val*step F z := by
  by_cases hall : ∀ x, x ∈ (step F).range
  · refine ⟨1,fun x => ?_⟩
    obtain ⟨z,hz⟩ := hall x
    exact ⟨0,z,by simp [hz]⟩
  push Not at hall
  obtain ⟨a,ha⟩ := hall
  refine ⟨a,fun x => ?_⟩
  obtain ⟨u,v,ho,z,hz⟩ := h x a
  have hu : Odd u := by
    rcases Nat.even_or_odd u with he|he
    · have hv := ho.resolve_left (by obtain ⟨l,hl⟩ := he;rintro ⟨j,hj⟩;omega)
      rw [even_red he,one_mul,odd_red hv] at hz
      exact (ha ⟨z,hz⟩).elim
    exact he
  rw [odd_red hu] at hz
  rcases Nat.even_or_odd v with he|he
  · refine ⟨0,z,?_⟩
    simp [hz,even_red he]
  refine ⟨1,z,?_⟩
  change x=a^1*step F z
  rw [pow_one,hz,odd_red he,mul_left_comm,red_sq,mul_one]

theorem two_independent {L : Type*} [Field L] [NumberField L]
    (F : (𝓞 L)ˣ →* (𝓞 L)ˣ) {k : ℕ}
    (hL : 2 * 2^k ≤ Module.finrank ℚ L)
    (hn : ∀ x, (∏ i ∈ Finset.range (2^k), F^[i] x)=1) :
    ∃ x y : (𝓞 L)ˣ, ∀ u v : ℕ, (Odd u ∨ Odd v) →
      red (𝓞 L)ˣ (x^u*y^v) ∉ (step (push F)).range := by
  by_contra! h
  apply Exists.elim (dependent_consequence (push F) ?_) (coinvariant_obstruction F hL hn)
  intro X Y
  obtain ⟨x,rfl⟩ := red_surj X
  obtain ⟨y,rfl⟩ := red_surj Y
  obtain ⟨u,v,ho,hu⟩ := h x y
  exact ⟨u,v,ho,by rwa [←map_pow,←map_pow,←map_mul]⟩

end AstraRay
#print axioms AstraRay.dependent_weights
#print axioms AstraRay.two_independent
