import ReciprocalSums.Sieve.RootSignedCRT
import ReciprocalSums.Arithmetic.Euler
import ReciprocalSums.Sieve.RootSubsetMoment

/-! Actual moments remain unchanged under arbitrary invertible local coordinate maps. -/
noncomputable section
open scoped BigOperators Classical
namespace G5.RootTransportMoment
open G5.RootSignedBox G5.RootSignedCRT G5.RootSubsetMoment

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
abbrev PrimePlane (p : Nat.Primes) := ZMod p.val × ZMod p.val
abbrev LocalPerm := ∀ p : Nat.Primes, PrimePlane p ≃ PrimePlane p

def localSet (K : ℤ) (s : Finset (Fin 4)) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) : Finset (PrimePlane p) :=
  (ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p.val) s).map E.symm.toEmbedding

theorem mem_localSet (K : ℤ) (s : Finset (Fin 4)) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) (z : PrimePlane p) :
    z∈localSet K s p E ↔ E z∈ReciprocalSums.Arithmetic.Local.semiBad (K:ZMod p.val) s := by
  rw [localSet,Finset.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩
    rw [← he]
    simpa using hw
  · intro h
    exact ⟨E z,h,E.symm_apply_apply z⟩

theorem local_density (K : ℤ) (s : Finset (Fin 4)) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) :
    ((localSet K s p E).card:ℝ)/(p.val:ℝ)^2 = ReciprocalSums.Arithmetic.Local.semiDensity K s p.val := by
  rw [localSet,Finset.card_map,ReciprocalSums.Arithmetic.Local.semiDensity,dite_eq_left p.property]

def bad (K : ℤ) (s : ℕ → Finset (Fin 4)) (E : LocalPerm) (p : ℕ) (z : ℤ×ℤ) : Prop :=
  ∃ hp : p.Prime, red p z∈localSet K (s p) ⟨p,hp⟩ (E ⟨p,hp⟩)

theorem subset_moment (K : ℤ) (s : ℕ → Finset (Fin 4)) (E : LocalPerm)
    (Y : ℕ) (T : Finset ℕ) (hp : ∀ p∈T,p.Prime) :
    |subsetMoment (square Y) (fun _ ↦ 1) (bad K s E) T -
      (2*(Y:ℝ))^2*(∏ p∈T,ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)| ≤
      4*((Y:ℝ)*(∏ p∈T,p)+((∏ p∈T,p):ℝ)^2) := by
  let r : T → Nat.Primes := fun p ↦ ⟨p.val,hp p.val p.property⟩
  have hi : Function.Injective r := by
    intro x y he
    exact Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) he)
  have he := count_error (fun p : T ↦ (r p).val) (ReciprocalSums.ChineseRemainder.coprime r hi)
    (fun p ↦ (r p).property.pos) Y (fun p ↦ localSet K (s p.val) (r p) (E (r p)))
  have hprod : (∏ p : T,((localSet K (s p.val) (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2) =
      ∏ p∈T,ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p := by
    have hd (p : T) : ((localSet K (s p.val) (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2 =
        ReciprocalSums.Arithmetic.Local.semiDensity K (s p.val) p.val := local_density K _ _ _
    simp_rw [hd]
    exact Finset.prod_coe_sort T (fun p ↦ ReciprocalSums.Arithmetic.Local.semiDensity K (s p) p)
  have hf : (square Y).filter (fun z ↦ ∀ p : T,
      red (r p).val z∈localSet K (s p.val) (r p) (E (r p))) =
      (square Y).filter (fun z ↦ ∀ p∈T,bad K s E p z) := by
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h p hpT
      exact ⟨hp p hpT,h ⟨p,hpT⟩⟩
    · intro h p
      obtain ⟨hp',he'⟩ := h p.val p.property
      exact he'
  have hmod : (∏ p : T,(r p).val)=∏ p∈T,p := Finset.prod_coe_sort T id
  have hmodR : (∏ p : T,((r p).val:ℝ))=∏ p∈T,(p:ℝ) :=
    Finset.prod_coe_sort T (fun p ↦ (p:ℝ))
  change |((((square Y).filter _).card:ℝ))-(2*(Y:ℝ))^2*
      (∏ p : T,((localSet K (s p.val) (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2)| ≤ _ at he
  rw [hprod,hf] at he
  unfold subsetMoment
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [hmod,Nat.cast_prod,hmodR] using he

end G5.RootTransportMoment
