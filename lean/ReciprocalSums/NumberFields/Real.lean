import ReciprocalSums.NumberFields.Field
open scoped Classical NumberField
open ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice ReciprocalSums.Buchstab Finset ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Rectangle ReciprocalSums.Diophantine.DegreeOne Filter
noncomputable section
namespace ReciprocalSums.PrimesInNumberFields
open G5.RootCompleteSieve G5.RootSubsetMoment
open ReciprocalSums.Transference ReciprocalSums.Count
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E]
variable {K N L A B C a b X M z D P q : ℕ} {t η : ℚ} {H : ℝ}
variable {e : ZBasis (𝓞 E)} {c : Ideal (𝓞 E)} {S : Finset (𝓞 E)}
variable {r : Fin 4 → Plane} {d : Fin 4 → ℕ}
variable {u v : Fin 4 → ℤ → ℝ}

variable {Q R : Finset ℕ} {g : Fin 4 → ℤ → Prop} {ρ V w : ℝ}
variable {Ω : Finset (Ideal (𝓞 E) × 𝓞 E)} {F₀ : ℕ → ℝ}

open G5.RootWeightedFibre G5.RootTransportMoment G5.RootNormEuler G5.RootActualFibre

variable {Z n : ℕ}

open ReciprocalSums.Diophantine.FiveTerm
variable {β : 𝓞 E} {x y : ℕ}

variable {p M₀ j : ℕ}

open ReciprocalSums.ChineseRemainder ReciprocalSums.Lattice ReciprocalSums.Moments ReciprocalSums.Density
attribute [local instance] primeData

variable {α ξ ζ : 𝓞 E} {m k x₀ y₀ : ℕ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Nat.Primes}

variable {ψ : ℝ} {T : Finset ℕ}

open MeasureTheory
variable {r₁ r₂ s₁ s₂ z₁ z₂ δ h : ℝ} {μ : Measure (ℝ × ℝ)}

/-- The actual two real conjugates and the two rectangular coordinates.
All formulas are for the (possibly non-maximal) oriented order. -/
def gap (K : ℕ) : ℝ := Real.sqrt (((K:ℝ)-15)^2-4*K)
def plusRoot (K : ℕ) : ℝ := (15-(K:ℝ)+gap K)/2
def minusRoot (K : ℕ) : ℝ := (15-(K:ℝ)-gap K)/2

theorem gap_pos (hK : 32 ≤ K) : 0 < gap K := by
  apply Real.sqrt_pos.2
  have hk : 32 ≤ (K:ℝ) := by exact_mod_cast hK
  nlinarith

theorem root_pair (hK : 32 ≤ K) :
    plusRoot K - minusRoot K = gap K ∧ plusRoot K + minusRoot K = 15 - K ∧ plusRoot K * minusRoot K = K := by
  have hk : 32 ≤ (K:ℝ) := by exact_mod_cast hK
  have hd : (gap K)^2 = ((K:ℝ)-15)^2-4*K := Real.sq_sqrt (by nlinarith)
  unfold plusRoot minusRoot
  refine ⟨by ring,by ring,?_⟩
  linear_combination -hd/4

def chartReal (e : ZBasis (𝓞 E)) (β : 𝓞 E) (α : 𝓞 E) : ℝ × ℝ :=
  (((dot (dualX e β) (coord e α):ℤ):ℝ) / (orient e β:ℝ),
    ((dot (dualY e) (coord e α):ℤ):ℝ) / (orient e β:ℝ))
def arch (e : ZBasis (𝓞 E)) (β : 𝓞 E) (r : ℝ) (α : 𝓞 E) : ℝ :=
  (chartReal e β α).1 + r * (chartReal e β α).2

theorem orient_decomp (e : ZBasis (𝓞 E)) (β α : 𝓞 E) :
    orient e β • α = dot (dualX e β) (coord e α) • (1:𝓞 E) +
      dot (dualY e) (coord e α) • β := by
  apply coord_injective e
  rw [coord_smul,coord_add,coord_smul,coord_smul]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,dualX,dualY,dot,orient,det] <;> ring

abbrev incl (E : Type) [Field E] [NumberField E] := algebraMap (𝓞 E) E

theorem arch_of_root (ho : 0 < orient e β) {σ : E →+* ℂ}
    (hσ : σ (incl E β) = (s₁:ℂ)) (α : 𝓞 E) :
    σ (incl E α) = (arch e β s₁ α:ℂ) := by
  have hx := congrArg (σ.comp (incl E)) (orient_decomp e β α)
  simp only [RingHom.comp_apply,zsmul_eq_mul,map_add,map_mul,map_intCast,mul_one,hσ] at hx
  have hp : ((orient e β):ℂ) ≠ 0 := by exact_mod_cast ho.ne'
  unfold arch chartReal
  push_cast
  field_simp
  linear_combination hx

theorem arch_pair (hE : Module.finrank ℚ E = 2)
    (hK : 32 ≤ K) (ho : 0 < orient e β) (hβ : rootEq K β) :
    ∃ σ τ : E →+* ℂ, σ ≠ τ ∧ (∀ υ : E →+* ℂ, υ = σ ∨ υ = τ) ∧
      (∀ α : 𝓞 E, σ (incl E α) = (arch e β (plusRoot K) α:ℂ)) ∧
      (∀ α : 𝓞 E, τ (incl E α) = (arch e β (minusRoot K) α:ℂ)) := by
  obtain ⟨σ,τ,hs,hu⟩ := Finset.card_eq_two.mp
    (show #(univ : Finset (E →+* ℂ)) = 2 by rw [card_univ,NumberField.Embeddings.card,hE])
  have hall (υ : E →+* ℂ) : υ = σ ∨ υ = τ := by
    have hv := mem_univ υ
    rwa [hu,mem_insert,mem_singleton] at hv
  have hr (υ : E →+* ℂ) :
      υ (incl E β) = (plusRoot K:ℂ) ∨ υ (incl E β) = (minusRoot K:ℂ) := by
    obtain ⟨-,ha,hb⟩ := root_pair hK
    have rx : (plusRoot K:ℂ) + (minusRoot K:ℂ) = 15 - (K:ℂ) := by exact_mod_cast ha
    have ry : (plusRoot K:ℂ) * (minusRoot K:ℂ) = (K:ℂ) := by exact_mod_cast hb
    have rh := congrArg (υ.comp (incl E)) (show β^2 + ((K:𝓞 E)-15)*β + K = 0 from hβ)
    simp only [RingHom.comp_apply,map_add,map_mul,map_pow,map_sub,map_natCast,map_zero,
      map_ofNat] at rh
    rw [← sub_eq_zero,← sub_eq_zero (a:=υ _),← mul_eq_zero]
    linear_combination rh - (υ (incl E β)) * rx + ry
  have aux (s : ℝ) (h : σ (incl E β) = (s:ℂ)) (h' : τ (incl E β) = (s:ℂ)) : False := by
    refine hs (IsFractionRing.ringHom_ext (A:=𝓞 E) ?_)
    intro α
    exact (arch_of_root ho h α).trans (arch_of_root ho h' α).symm
  rcases hr σ with h|h <;> rcases hr τ with g|g
  · exact (aux _ h g).elim
  · exact ⟨σ,τ,hs,hall,arch_of_root ho h,arch_of_root ho g⟩
  · exact ⟨τ,σ,hs.symm,fun υ => (hall υ).symm,arch_of_root ho g,arch_of_root ho h⟩
  · exact (aux _ h g).elim

theorem folded_arch (hK : 32 ≤ K) (x y : ℝ) :
    (x + plusRoot K * y)*(x + minusRoot K * y) = -RF K x y := by
  obtain ⟨-,hx,hy⟩ := root_pair hK
  unfold RF
  linear_combination x*y*hx + y^2*hy


theorem arch_sign (hK : 32 ≤ K) (ht : Strict K t η) {x y : ℝ} (hi : Inside t η x y) :
    0 < x + plusRoot K * y ∧ x + minusRoot K * y < 0 := by
  obtain ⟨hy,_,_,hF⟩ := ht.2 _ _ hi
  have hdiff : x + minusRoot K * y < x + plusRoot K * y := by
    have hp := (root_pair hK).1
    have hg : minusRoot K < plusRoot K := sub_pos.mp (hp.symm ▸ gap_pos hK)
    exact add_lt_add_right (mul_lt_mul_of_pos_right hg hy) _
  have hneg : (x + plusRoot K * y)*(x + minusRoot K * y) < 0 := by
    rw [folded_arch hK]; exact neg_neg_of_pos hF
  rcases mul_neg_iff.mp hneg with h|h
  · exact h
  · linarith [h.1,h.2]

end ReciprocalSums.PrimesInNumberFields
