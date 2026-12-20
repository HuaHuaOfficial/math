import ReciprocalSums.DescentCohomology.CTInertia

/-!
# Exactly the same inertia conditions

On the genuine quadratic absolute group, the relative test which rules
out every old inertia at once generates all actual off-support inertia.
This includes the ramified quadratic prime d, without adding d to the bad
set: the square of an absolute involution on sqrt(p) fixes the quadratic
field but still negates a fourth root. The chosen lift is in the given Q.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.ResidualRepresentations ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open NumberField Ideal IntermediateField
open ReciprocalSums.Selmer (Γ Ω)
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA} {r d : ℕ}
    {δ : ZI} {ρ : Γ K →* K.fixingSubgroup} {S : Finset ℕ}

def plain (ρ : Γ K →* K.fixingSubgroup) (r : ℕ) (S : Finset ℕ) : Set (Γ K) :=
  unram ρ r (∏ p ∈ S, p)

theorem subset_plain (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    outside ρ r S ⊆ plain ρ r S := by
  rintro τ ⟨⟨Q,hQ,hw,hg⟩,h⟩
  refine ⟨Q,hQ,fun he => ?_,hg⟩
  have hh := (hQ.mem_or_mem he).resolve_left hw
  rw [Nat.cast_prod,Ideal.IsPrime.prod_mem_iff] at hh
  obtain ⟨p,hp,hh⟩ := hh
  exact h p hp ⟨Q,hQ,prime_char (hS p hp).1 hh,hg⟩

theorem off_generates (hρ : Function.Bijective ρ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ)
    {V : Subgroup (Γ K)} (hs : outside ρ r S ⊆ V) :
    plain ρ r S ⊆ V := by
  intro τ ht
  obtain ⟨Q,hQ,hw,hg⟩ := ht
  have h₂ : (2:ZI)*(r:ZI) ∉ Q := fun hx => hw (Q.mul_mem_right _ hx)
  by_cases h : ∀ p ∈ S, ¬AtInertia p (ρ τ).val
  · exact hs ⟨⟨Q,hQ,h₂,hg⟩,h⟩
  push Not at h
  obtain ⟨l,hl,hg'⟩ := h
  by_cases hz : Q=⊥
  · subst Q
    have hh : τ=1 := hρ.1 (by rw [map_one]; exact Subtype.ext (zero_prime hg))
    rw [hh]
    exact V.one_mem
  obtain ⟨p,hp,hpq⟩ := downstairs hz
  have : CharP (ZI ⧸ Q) p := prime_char hp hpq
  have hm (n : ℕ) (he : p∣n) : (n:ZI)∈Q := by
    obtain ⟨k,rfl⟩ := he
    rw [Nat.cast_mul]
    exact Q.mul_mem_right _ hpq
  have hp₂ : ¬p∣2 := fun he => h₂ (Q.mul_mem_right _ (by simpa using hm 2 he))
  have hnot : p∉S := fun he => hw (Q.mul_mem_left _
    (hm _ (Finset.dvd_prod_of_mem (fun i => i) he)))
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (p:ZI)
  obtain ⟨y,hy⟩ := ZI_pow (p:=2) z
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  have hf : y^(2^2:ℕ)=(p:ZI) := by rw [show 2^2=2*2 by rfl,pow_mul,hy,hz]
  have hn : y ≠ -y := by
    intro hh
    have he : (2:ZI)*y=0 := by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp hh
    have he' := (mul_eq_zero.mp he).resolve_left (by norm_num)
    apply (Nat.cast_ne_zero (R:=ZI)).mpr hp.ne_zero
    rw [←hf,he',zero_pow (by decide : 2^2 ≠ (0:ℕ))]
  have fixed {g : GI} {k : ℕ} (hk : k ∈ S) (hkg : AtInertia k g) : g • y=y := by
    have hne : ¬k∣p := fun ha => hnot ((Nat.prime_dvd_prime_iff_eq (hS k hk).1 hp).mp ha ▸ hk)
    exact hkg.rational (hS k hk).2 hne 2 hf
  have free (g : GI) (he : g • y= -y) : ∀ k ∈ S, ¬AtInertia k g :=
    fun k hk hk' => hn ((fixed hk hk').symm.trans he)
  obtain ⟨u,hu,hu'⟩ := inertia_at_flip hp hz Q
  have ha : AtInertia p u := ⟨Q,hQ,inferInstance,hu⟩
  have hui := ha.cyclotomic (x:=i) hp₂ 2 (by
    rw [show 2^2=2*2 by rfl,pow_mul,hi];norm_num)
  have flip : u^2 • y= -y := inertia_delta_square hi hy hu' hui
  have hb' : u^2 ∈ K.fixingSubgroup := by
    rw [hb]
    change u^2 • δ=δ
    rw [sq,mul_smul]
    rcases neg_sign hδ u with hd|hd
    · rw [hd,hd]
    rw [hd,smul_neg,hd,neg_neg]
  have hQ' : ∀ t : ZI, Ideal.Quotient.mk Q (u^2 • t)=Ideal.Quotient.mk Q t := by
    rw [sq]
    exact atInertia_mul Q hu hu
  obtain ⟨σ,he⟩ := hρ.2 ⟨u^2,hb'⟩
  have hs₁ : σ ∈ outside ρ r S := by
    unfold outside
    simp only [Set.mem_ofPred_eq]
    rw [he]
    exact ⟨⟨Q,hQ,h₂,hQ'⟩,free _ flip⟩
  have hs₂ : σ*τ ∈ outside ρ r S := by
    unfold outside
    simp only [Set.mem_ofPred_eq]
    rw [map_mul,he]
    exact ⟨⟨Q,hQ,h₂,atInertia_mul Q hQ' hg⟩,free (u^2*(ρ τ).val) (by
      rw [mul_smul,fixed hl hg',flip])⟩
  exact (mul_mem_cancel_left (hs hs₁)).mp (hs hs₂)

theorem generated (hρ : Function.Bijective ρ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ) :
    Subgroup.closure (outside ρ r S)=Subgroup.closure (plain ρ r S) := by
  apply le_antisymm (Subgroup.closure_mono (subset_plain hS))
  exact (Subgroup.closure_le _).mpr (off_generates hρ hS hδ hb Subgroup.subset_closure)

end ReciprocalSums.DescentCohomology.Wires
