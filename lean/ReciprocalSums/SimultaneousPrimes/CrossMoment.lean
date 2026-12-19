import ReciprocalSums.SimultaneousPrimes.CrossForms
import ReciprocalSums.Sieve.RootTransportMoment
import ReciprocalSums.Arithmetic.Basis

/-! Pull six genuine linear events and the quadratic event through one
coordinate map. The maps need not agree at different primes. -/
noncomputable section
open scoped Classical
namespace ReciprocalSums.CrossPeak
open ReciprocalSums.CrossPrime ReciprocalSums.MeanValues ReciprocalSums.MeanValues.Lattice
open G5.RootSignedBox G5.RootSignedCRT G5.RootSubsetMoment
open G5.RootTransportMoment (LocalPerm PrimePlane)
set_option autoImplicit false
set_option maxHeartbeats 700000

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

def raw (r s : Plane) (p : Nat.Primes) (z : PrimePlane p) : PrimePlane p :=
  (dot (red p.val r) z, dot (red p.val s) z)

theorem raw_bij (r s : Plane) (p : Nat.Primes) (h : ¬(p.val:ℤ)∣det r s) :
    Function.Bijective (raw r s p) := by
  have hm : det (red p.val r) (red p.val s) ≠ 0 := by
    simpa only [det,red,Int.cast_sub,Int.cast_mul] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y hxy
  have h₀ : dot (red p.val r) x = dot (red p.val r) y := congrArg Prod.fst hxy
  have h₁ : dot (red p.val s) x = dot (red p.val s) y := congrArg Prod.snd hxy
  unfold dot at h₀ h₁
  apply Prod.ext
  · apply mul_left_cancel₀ hm
    unfold det
    linear_combination (red p.val s).2 * h₀ - (red p.val r).2 * h₁
  · apply mul_left_cancel₀ hm
    unfold det
    linear_combination (red p.val r).1 * h₁ - (red p.val s).1 * h₀

def matrixPerm (r s : Plane) : LocalPerm :=
  fun p => if h : ¬(p.val:ℤ)∣det r s then Equiv.ofBijective _ (raw_bij r s p h)
    else Equiv.refl _

theorem matrixPerm_red (r s : Plane) (p : Nat.Primes) (h : ¬(p.val:ℤ)∣det r s) (z : Plane) :
    matrixPerm r s p (red p.val z) = red p.val (dot r z,dot s z) := by
  rw [matrixPerm,dite_eq_left h]
  change raw r s p (red p.val z) = _
  simp only [raw,red,dot,Int.cast_add,Int.cast_mul]

def banned (F : Forms 6) (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun z => ∃ j : Slot 6, V F z.1 z.2 j = 0)

def density (F : Forms 6) (p : ℕ) : ℝ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    ((banned F p).card:ℝ)/(p:ℝ)^2
  else 0

def localSet (F : Forms 6) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) : Finset (PrimePlane p) :=
  (banned F p.val).map E.symm.toEmbedding

theorem mem_localSet (F : Forms 6) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) (z : PrimePlane p) :
    z∈localSet F p E ↔ ∃ j : Slot 6, V F (E z).1 (E z).2 j = 0 := by
  rw [localSet,Finset.mem_map]
  constructor
  · rintro ⟨w,hw,he⟩
    change E.symm w = z at he
    rw [← he,E.apply_symm_apply]
    exact (Finset.mem_filter.mp hw).2
  · intro h
    exact ⟨E z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,E.symm_apply_apply z⟩

theorem local_density (F : Forms 6) (p : Nat.Primes)
    (E : PrimePlane p ≃ PrimePlane p) :
    ((localSet F p E).card:ℝ)/(p.val:ℝ)^2 = density F p.val := by
  rw [localSet,Finset.card_map,density,dite_eq_left p.property]

def bad (F : Forms 6) (ρ : LocalPerm) (p : ℕ) (z : Plane) : Prop :=
  ∃ hp : p.Prime, ∃ j : Slot 6,
    V F (ρ ⟨p,hp⟩ (red p z)).1 (ρ ⟨p,hp⟩ (red p z)).2 j = 0

theorem subset_moment (F : Forms 6) (E : LocalPerm)
    (Y : ℕ) (T : Finset ℕ) (hp : ∀ p∈T,p.Prime) :
    |subsetMoment (G5.RootSignedBox.square Y) (fun _ ↦ 1) (bad F E) T -
      (2*(Y:ℝ))^2*(∏ p∈T,density F p)| ≤
      4*((Y:ℝ)*(∏ p∈T,p)+((∏ p∈T,p):ℝ)^2) := by
  let r : T → Nat.Primes := fun p ↦ ⟨p.val,hp p.val p.property⟩
  have hi : Function.Injective r := by
    intro x y he
    exact Subtype.ext (congrArg (fun p : Nat.Primes ↦ p.val) he)
  have he := count_error (fun p : T ↦ (r p).val) (ReciprocalSums.ChineseRemainder.coprime r hi)
    (fun p ↦ (r p).property.pos) Y (fun p ↦ localSet F (r p) (E (r p)))
  have hprod : (∏ p : T,((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2) =
      ∏ p∈T,density F p := by
    have hd (p : T) : ((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2 =
        density F p.val := local_density F _ _
    simp_rw [hd]
    exact Finset.prod_coe_sort T (fun p ↦ density F p)
  have hf : (G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p : T,
      red (r p).val z∈localSet F (r p) (E (r p))) =
      (G5.RootSignedBox.square Y).filter (fun z ↦ ∀ p∈T,bad F E p z) := by
    apply Finset.filter_congr
    intro z _
    constructor
    · intro h p hpT
      exact ⟨hp p hpT,(mem_localSet F (r ⟨p,hpT⟩) (E (r ⟨p,hpT⟩)) (red p z)).mp (h ⟨p,hpT⟩)⟩
    · intro h p
      obtain ⟨hp',he'⟩ := h p.val p.property
      exact (mem_localSet F (r p) (E (r p)) (red p.val z)).mpr he'
  have hmod : (∏ p : T,(r p).val)=∏ p∈T,p := Finset.prod_coe_sort T id
  have hmodR : (∏ p : T,((r p).val:ℝ))=∏ p∈T,(p:ℝ) :=
    Finset.prod_coe_sort T (fun p ↦ (p:ℝ))
  change |((((G5.RootSignedBox.square Y).filter _).card:ℝ))-(2*(Y:ℝ))^2*
      (∏ p : T,((localSet F (r p) (E (r p))).card:ℝ)/(p.val:ℝ)^2)| ≤ _ at he
  rw [hprod,hf] at he
  unfold subsetMoment
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  simpa only [hmod,Nat.cast_prod,hmodR] using he

end ReciprocalSums.CrossPeak
