import ReciprocalSums.IdealSieve.IdealRetain

/-! A pair of distinct lifts of each eligible prime ideal encodes an ordered
    pair of ideals. Recover each coordinate by restricting the prime factors
    of the output and retaining just the corresponding chosen lift. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField UniqueFactorizationMonoid
open scoped Classical
variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
variable {B : ℕ} {ι : 𝓞 F →+* 𝓞 K}

def IsLift (ι : 𝓞 F →+* 𝓞 K) (P : Ideals F) (Q : Ideals K) : Prop :=
  Prime Q ∧ absNorm Q = absNorm P ∧ Q.comap ι = P

def liftIdeal (L : Ideals F → Ideals K) (I : Ideals F) : Ideals K :=
  ((normalizedFactors I).map L).prod

def encode (L R : Ideals F → Ideals K) (z : Ideals F × Ideals F) : Ideals K :=
  liftIdeal L z.1 * liftIdeal R z.2

def decodePrime (ι : 𝓞 F →+* 𝓞 K) (L : Ideals F → Ideals K)
    (Q : Ideals K) : Ideals F :=
  if L (Q.comap ι) = Q then Q.comap ι else 1

def decode (ι : 𝓞 F →+* 𝓞 K) (L : Ideals F → Ideals K) (J : Ideals K) : Ideals F :=
  ((normalizedFactors J).map (decodePrime ι L)).prod

theorem usable_factor {I : Ideals F} (hi : Good B I)
    {P : Ideals F} (hp : P ∈ normalizedFactors I) : Usable B P :=
  let h := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hi.1).mp hp
  hi.2 P h.1 h.2

private theorem factors_prod (s : Multiset (Ideals K))
    (hs : ∀ Q ∈ s, Prime Q) : normalizedFactors s.prod = s := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero, normalizedFactors_one]
  | @cons Q s ih =>
    have hq := hs Q (Multiset.mem_cons_self _ _)
    have ht : ∀ R ∈ s, Prime R := fun R hr ↦ hs R (Multiset.mem_cons_of_mem hr)
    have h0 : s.prod ≠ 0 := by
      intro he
      exact (ht 0 (Multiset.prod_eq_zero_iff.mp he)).ne_zero rfl
    rw [Multiset.prod_cons, normalizedFactors_mul hq.ne_zero h0,
      normalizedFactors_irreducible hq.irreducible, normalize_eq, ih ht]
    simp

variable {L R : Ideals F → Ideals K} {I J : Ideals F}

theorem norm_lift (hl : ∀ P, Usable B P → IsLift ι P (L P)) (hi : Good B I) :
    absNorm (liftIdeal L I) = absNorm I := by
  unfold liftIdeal
  rw [map_multiset_prod, Multiset.map_map]
  have he : (normalizedFactors I).map (absNorm ∘ L) =
      (normalizedFactors I).map (fun P ↦ absNorm P) :=
    Multiset.map_congr rfl fun P hp ↦ (hl P (usable_factor hi hp)).2.1
  rw [he, ← map_multiset_prod, associated_iff_eq.mp (prod_normalizedFactors hi.1)]

theorem factors_lift (hl : ∀ P, Usable B P → IsLift ι P (L P)) (hi : Good B I) :
    normalizedFactors (liftIdeal L I) = (normalizedFactors I).map L := by
  apply factors_prod
  intro Q hq
  obtain ⟨P,hp,rfl⟩ := Multiset.mem_map.mp hq
  exact (hl P (usable_factor hi hp)).1

theorem lift_ne_zero (hl : ∀ P, Usable B P → IsLift ι P (L P)) (hi : Good B I) :
    liftIdeal L I ≠ 0 := by
  intro hz
  have hn := norm_lift hl hi
  rw [hz,map_zero] at hn
  exact hi.1 (absNorm_eq_zero_iff.mp hn.symm)

theorem decode_encode (hl : ∀ P, Usable B P → IsLift ι P (L P))
    (hr : ∀ P, Usable B P → IsLift ι P (R P))
    (hne : ∀ P, Usable B P → L P ≠ R P) (hi : Good B I) (hj : Good B J) :
    decode ι L (encode L R (I,J)) = I := by
  have h1 : (normalizedFactors I).map (decodePrime ι L ∘ L) =
      (normalizedFactors I).map (fun P ↦ P) := by
    refine Multiset.map_congr rfl ?_
    intro P hp
    simp only [Function.comp_apply, decodePrime, (hl P (usable_factor hi hp)).2.2, ite_true]
  have h2 : (normalizedFactors J).map (decodePrime ι L ∘ R) =
      (normalizedFactors J).map (fun _ ↦ (1:Ideals F)) := by
    refine Multiset.map_congr rfl ?_
    intro P hp
    have hu := usable_factor hj hp
    simp only [Function.comp_apply, decodePrime, (hr P hu).2.2, ite_eq_right (hne P hu)]
  change ((normalizedFactors (liftIdeal L I * liftIdeal R J)).map (decodePrime ι L)).prod = I
  rw [normalizedFactors_mul (lift_ne_zero hl hi) (lift_ne_zero hr hj),
    factors_lift hl hi, factors_lift hr hj, Multiset.map_add, Multiset.map_map,
    Multiset.map_map, Multiset.prod_add, h1, h2, Multiset.map_id', Multiset.prod_map_one,
    mul_one, associated_iff_eq.mp (prod_normalizedFactors hi.1)]

end ReciprocalSums.Frobenius
