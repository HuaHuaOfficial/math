import Mathlib

/-!
# Continuous quadratic characters over a field of characteristic zero

The Galois group here carries Mathlib's Krull topology.  The character
codomain is the discrete group ℤˣ = {1, -1}, fixed by the Galois action.
The proof of surjectivity uses the infinite Galois correspondence for a
closed kernel.  No reciprocity law or finiteness statement is assumed.
-/
noncomputable section
namespace AstraSelmer
open IntermediateField InfiniteGalois Filter
open scoped Topology
abbrev Ω (k : Type*) [Field k] := AlgebraicClosure k
abbrev Γ (k : Type*) [Field k] := Ω k ≃ₐ[k] Ω k
abbrev Quad (k : Type*) [Field k] := Γ k →ₜ* ℤˣ
abbrev ι (k : Type*) [Field k] := algebraMap k (Ω k)

variable {k : Type*} [Field k] [CharZero k] {a b : k} {χ ψ : Quad k}

def sign (K : Type*) [Field K] (u : ℤˣ) : K := ((u : ℤ) : K)

@[simp] lemma sign_one (K : Type*) [Field K] : sign K 1 = 1 := by simp [sign]
@[simp] lemma sign_neg_one (K : Type*) [Field K] : sign K (-1) = -1 := by simp [sign]
@[simp] lemma sign_mul (K : Type*) [Field K] (u v : ℤˣ) :
    sign K (u*v) = sign K u * sign K v := by simp [sign]
@[simp] lemma sign_sq (K : Type*) [Field K] (u : ℤˣ) :
    sign K u ^ 2 = 1 := by rw [pow_two, ←sign_mul, Int.units_mul_self, sign_one]
lemma sign_ne (K : Type*) [Field K] (u : ℤˣ) : sign K u ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp
lemma sign_inj (K : Type*) [Field K] [CharZero K] : Function.Injective (sign K) := by
  intro u v he
  exact Units.ext (Int.cast_injective (α := K) he)
@[simp] lemma map_sign {K L : Type*} [Field K] [Field L] (f : K →+* L) (u : ℤˣ) :
    f (sign K u) = sign L u := by simp [sign]

/-- The Kummer relation, with an actual square root in the algebraic closure. -/
def Cuts (a : k) (χ : Quad k) : Prop :=
  ∃ r : Ω k, r ≠ 0 ∧ r^2 = ι k a ∧ ∀ σ : Γ k, σ r = sign (Ω k) (χ σ) * r

omit [CharZero k] in
theorem Cuts.ne (h : Cuts a χ) : a ≠ 0 := by
  obtain ⟨r,hr,he,_⟩ := h
  exact fun ha => pow_ne_zero 2 hr (by rw [he, ha, map_zero])

omit [CharZero k] in
theorem Cuts.action (h : Cuts a χ) {s : Ω k} (hs : s^2 = ι k a) (σ : Γ k) :
    σ s = sign (Ω k) (χ σ) * s := by
  obtain ⟨r,_,he,ha⟩ := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans he.symm) with rfl | rfl
  · exact ha σ
  rw [map_neg, ha, mul_neg]

theorem cuts_one : Cuts (1 : k) 1 :=
  ⟨1,one_ne_zero,by simp,fun σ => by simp⟩

omit [CharZero k] in
theorem Cuts.mul (h : Cuts a χ) (g : Cuts b ψ) : Cuts (a*b) (χ*ψ) := by
  obtain ⟨r,hr,he,ha⟩ := h
  obtain ⟨s,hs,hf,hb⟩ := g
  refine ⟨r*s,mul_ne_zero hr hs,by rw [mul_pow,he,hf,map_mul],fun σ => ?_⟩
  change σ (r*s) = sign (Ω k) (χ σ * ψ σ) * (r*s)
  rw [map_mul,ha,hb,sign_mul]
  ring

theorem Cuts.eq_iff (h : Cuts a χ) (g : Cuts b ψ) :
    χ = ψ ↔ IsSquare (a/b) := by
  have ha := h.ne
  have hb := g.ne
  obtain ⟨r,hr,he,hσ⟩ := h
  obtain ⟨s,hs,hf,hτ⟩ := g
  constructor
  · rintro rfl
    have hf' : ∀ σ : Γ k, σ (r/s) = r/s := by
      intro σ
      rw [map_div₀,hσ,hτ,mul_div_mul_left _ _ (sign_ne _ _)]
    obtain ⟨c,hc⟩ := (mem_range_algebraMap_iff_fixed (k:=k) (r/s)).mpr hf'
    refine (isSquare_iff_exists_sq _).mpr ⟨c,?_⟩
    apply (ι k).injective
    rw [map_div₀,map_pow,show ι k c = r/s from hc,div_pow,he,hf]
  · intro hsq
    obtain ⟨c,hc⟩ := (isSquare_iff_exists_sq _).mp hsq
    have hcs : (ι k c * s)^2 = ι k a := by
      rw [mul_pow, ←map_pow, ←hc, hf, ←map_mul, div_mul_cancel₀ _ hb]
    have hr' : ι k c * s ≠ 0 := by
      intro hzero
      exact ha ((ι k).injective (by rw [map_zero,←hcs,hzero]; ring))
    apply ContinuousMonoidHom.ext
    intro σ
    apply sign_inj (Ω k)
    apply mul_right_cancel₀ hr'
    have hact := Cuts.action (χ:=χ) (a:=a) ⟨r,hr,he,hσ⟩ hcs σ
    rw [←hact,map_mul,AlgEquiv.commutes,hτ]
    ring

theorem cuts_exists (ha : a ≠ 0) : ∃ χ : Quad k, Cuts a χ := by
  classical
  obtain ⟨r,he⟩ := IsAlgClosed.exists_pow_nat_eq (ι k a) (show 0 < 2 by decide)
  have hr : r ≠ 0 := by
    intro hzero
    exact ha ((ι k).injective (by rw [map_zero,←he,hzero]; ring))
  let f : Γ k → ℤˣ := fun σ => if σ r = r then 1 else -1
  have hf (σ : Γ k) : σ r = sign (Ω k) (f σ) * r := by
    have hsq : (σ r)^2 = r^2 := by rw [←map_pow,he,AlgEquiv.commutes]
    unfold f
    split
    · next ht => simpa using ht
    · next ht => simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left ht
  let F : Γ k →* ℤˣ := {
    toFun := f
    map_one' := by simp [f]
    map_mul' := by
      intro σ τ
      apply sign_inj (Ω k)
      apply mul_right_cancel₀ hr
      rw [←hf,AlgEquiv.mul_apply,hf τ,map_mul,hf σ,sign_mul]
      simp only [sign,map_intCast]
      ring }
  have hcont : Continuous F := by
    apply continuous_of_continuousAt_one F
    rw [ContinuousAt,map_one]
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=(1:ℤˣ)))
    have hu := (stabilizer_isOpen_of_isIntegral (K:=k) r).mem_nhds
      (MulAction.stabilizer (Γ k) r).one_mem
    filter_upwards [hu] with σ hσ
    have hσ' : σ r = r := hσ
    change 1 = f σ
    simp [f,hσ']
  exact ⟨⟨F,hcont⟩,r,hr,he,hf⟩


/-- Closedness of the kernel is where continuity enters the inverse direction. -/
private theorem moved_by (χ : Quad k) (τ : Γ k) (hτ : χ τ ≠ 1) :
    ∃ z : Ω k, (∀ σ : Γ k, χ σ = 1 → σ z = z) ∧ τ z ≠ z := by
  let H : ClosedSubgroup (Γ k) :=
    ⟨χ.toMonoidHom.ker, isClosed_singleton.preimage χ.continuous⟩
  have hn : τ ∉ (fixedField H.toSubgroup).fixingSubgroup := by
    rw [InfiniteGalois.fixingSubgroup_fixedField H]
    exact hτ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨z,hz,he⟩ := hn
  exact ⟨z,(IntermediateField.mem_fixedField_iff H.toSubgroup z).mp hz,he⟩

/-- The eigenvector can be made directly as τ(z) - z in the quadratic
fixed field of the kernel, including the case of an infinite base field. -/
theorem eigenvector (χ : Quad k) :
    ∃ r : Ω k, r ≠ 0 ∧ ∀ σ : Γ k, σ r = sign (Ω k) (χ σ) * r := by
  by_cases he : ∀ σ, χ σ = 1
  · exact ⟨1,one_ne_zero,fun σ => by rw [he,map_one,sign_one,one_mul]⟩
  push Not at he
  obtain ⟨τ,hτ⟩ := he
  obtain ⟨z,hz,hn⟩ := moved_by χ τ hτ
  have ht := (Int.units_eq_one_or (χ τ)).resolve_left hτ
  have hfix (σ ρ : Γ k) (h : χ σ = χ ρ) : σ z = ρ z := by
    have hm : χ (ρ⁻¹ * σ) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
    have hm' := hz _ hm
    simpa only [←AlgEquiv.mul_apply,mul_inv_cancel_left] using congrArg ρ hm'
  refine ⟨τ z-z,sub_ne_zero.mpr hn,fun σ => ?_⟩
  rw [map_sub,←AlgEquiv.mul_apply]
  rcases Int.units_eq_one_or (χ σ) with hs | hs
  · have h := hfix (σ*τ) τ (by rw [map_mul,hs,one_mul])
    rw [h,hz σ hs,hs,sign_one,one_mul]
  have h := hz (σ*τ) (by rw [map_mul,hs,ht,neg_mul_neg,one_mul])
  rw [h,hfix σ τ (hs.trans ht.symm),hs,sign_neg_one]
  ring

theorem character_surjective (χ : Quad k) : ∃ a : k, Cuts a χ := by
  obtain ⟨r,hr,hσ⟩ := eigenvector χ
  have hf : ∀ σ : Γ k, σ (r^2) = r^2 := by
    intro σ
    rw [map_pow,hσ,mul_pow,sign_sq,one_mul]
  obtain ⟨a,ha⟩ := (mem_range_algebraMap_iff_fixed (k:=k) (r^2)).mpr hf
  exact ⟨a,r,hr,ha.symm,hσ⟩

theorem cuts_iff_unique (ha : a ≠ 0) : ∃! χ : Quad k, Cuts a χ := by
  obtain ⟨χ,hχ⟩ := cuts_exists ha
  exact ⟨χ,hχ,fun ψ hψ => (hψ.eq_iff hχ).mpr (by rw [div_self ha]; exact IsSquare.one)⟩

end AstraSelmer
#print axioms AstraSelmer.cuts_exists
#print axioms AstraSelmer.Cuts.eq_iff
#print axioms AstraSelmer.character_surjective
#print axioms AstraSelmer.cuts_iff_unique
