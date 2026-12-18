import AstraOneReps
import AstraOneResidue

/-! A genuine quadratic extension in every finite layer.  The large
collection of distinct square classes supported on a given element
cannot remain distinct among the unit classes modulo B². -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open NumberField Ideal
open scoped Classical
variable {L : Type*} [Field L] [NumberField L] {B : Ideal (𝓞 L)}
  {u : 𝓞 L}

theorem residue_collision {I : Type*} [Finite I]
    (hB : (2:𝓞 L) ∈ B) (hu : Ideal.Quotient.mk B u=1)
    (hc : ∀ z ∈ B^2, (4:𝓞 L) ∣ u^2*z)
    (hN : absNorm B < Nat.card I)
    (f : I → 𝓞 L) (hf : ∀ i, IsUnit (Ideal.Quotient.mk B (f i))) :
    ∃ i j : I, i ≠ j ∧ ∃ c : 𝓞 L, f i * f j - c^2 ∈ B^2 := by
  have h0 : absNorm B ≠ 0 := by
    intro h
    rw [absNorm_eq_zero_iff] at h
    rw [h,Ideal.mem_bot] at hB
    norm_num at hB
  have : Finite (𝓞 L ⧸ B) := (absNorm_ne_zero_iff B).mp h0
  have : Finite (𝓞 L ⧸ B^2) :=
    (absNorm_ne_zero_iff _).mp (by rw [map_pow];exact pow_ne_zero _ h0)
  let J := (𝓞 L ⧸ B)ˣ
  let g : I × J → 𝓞 L := fun p => f p.1 * (pick (B:=B) p.2.val)^2
  have gu : ∀ t, IsUnit (Ideal.Quotient.mk B (g t)) := by
    rintro ⟨i,v⟩
    simp only [g,map_mul,map_pow,mk_pick]
    exact (hf i).mul (v.isUnit.pow 2)
  by_contra! hn
  have gi : Function.Injective (fun p => Ideal.Quotient.mk (B^2) (g p)) := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    change Ideal.Quotient.mk (B^2) (f i * (pick v.val)^2) =
      Ideal.Quotient.mk (B^2) (f j * (pick w.val)^2) at h
    have hij : i=j := by
      by_contra hne
      have hv : IsUnit (Ideal.Quotient.mk B (pick v.val)) := by
        rw [mk_pick]; exact v.isUnit
      obtain ⟨c,hc⟩ := mod_product_square hB hv h
      exact hn i j hne c hc
    subst j
    rw [map_mul,map_mul,map_pow,map_pow] at h
    have he := mod_square_inj hB hu hc ((lift_unit hB (hf i)).mul_left_cancel h)
    rw [mk_pick,mk_pick] at he
    exact Prod.ext rfl (Units.ext he)
  have hc' := residue_bound g gu gi
  have hq (P : Ideal (𝓞 L)) : Nat.card (𝓞 L ⧸ P) = absNorm P := by rw [absNorm_apply]; rfl
  rw [Nat.card_prod,hq B,hq (B^2),map_pow] at hc'
  have hd : 0 < Nat.card J := Nat.card_pos
  apply not_lt_of_ge hc'
  calc
    Nat.card J * absNorm B ^2 = absNorm B * Nat.card J * absNorm B := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hN hd) (Nat.pos_of_ne_zero h0)

theorem layer_square {a : 𝓞 L} {n : ℕ} (hd : 2*n ≤ Module.finrank ℚ L)
    (hB : (2:𝓞 L) ∈ B) (hu : Ideal.Quotient.mk B u=1)
    (hc : ∀ z ∈ B^2, (4:𝓞 L) ∣ u^2*z) (hN : absNorm B ≤ 2^n)
    (ha : ¬IsUnit a) (ha' : a ≠ 0) (haB : IsUnit (Ideal.Quotient.mk B a)) :
    ∃ θ c : 𝓞 L, ¬IsSquare (θ:L) ∧ θ ∣ a^2 ∧ IsUnit (Ideal.Quotient.mk B θ) ∧
      θ-c^2 ∈ B^2 := by
  obtain ⟨f,hf,hi⟩ := separate_divisors ha ha'
  have hn : absNorm B < Nat.card (Bool × Bits L) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool]
    have hm := card_bits hd
    have hp : 0 < 2^n := by positivity
    omega
  have hf' (i) : IsUnit (Ideal.Quotient.mk B (f i)) := by
    obtain ⟨z,hz⟩ := hf i
    rw [hz,map_mul] at haB
    exact isUnit_of_mul_isUnit_left haB
  obtain ⟨i,j,hij,c,he⟩ := residue_collision hB hu hc hn f hf'
  refine ⟨f i*f j,c,fun h => hij (hi i j h),?_,?_,he⟩
  · rw [sq];exact mul_dvd_mul (hf i) (hf j)
  rw [map_mul]
  exact (hf' i).mul (hf' j)

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.residue_collision
#print axioms G5.AstraOnePlace.layer_square

