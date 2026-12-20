import ReciprocalSums.IdealSieve.IdealPairs
import ReciprocalSums.Frobenius.FrobResidue

/-! A fixed residue Frobenius would yield two prime lifts unless
    the involution already agrees with it. -/
noncomputable section
namespace ReciprocalSums.Frobenius
open Ideal NumberField
open scoped Classical
variable {F K k : Type*} [Field F] [NumberField F] [Field K] [NumberField K] [Field k]
variable {ι : 𝓞 F →+* 𝓞 K} {P : Ideals F}

theorem quotient_card (I : Ideals K) : Nat.card (𝓞 K ⧸ I) = absNorm I := by
  rw [absNorm_apply]
  rfl

theorem kernel_isLift [Fintype k] (hp : (absNorm P).Prime)
    (hc : Fintype.card k = absNorm P) (f : 𝓞 K →+* k)
    (hf : Function.Surjective f)
    (hker : ∀ y : 𝓞 F, f (ι y) = 0 ↔ y ∈ P) :
    IsLift ι P (RingHom.ker f) := by
  have hn : absNorm (RingHom.ker f) = absNorm P := by
    rw [← quotient_card,Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv,
      Nat.card_eq_fintype_card,hc]
  have hne : RingHom.ker f ≠ ⊥ := fun h ↦
    hp.ne_zero (hn.symm.trans (absNorm_eq_zero_iff.mpr h))
  refine ⟨prime_of_isPrime hne (RingHom.ker_isPrime f),hn,?_⟩
  ext y
  exact (RingHom.mem_ker (f := f)).trans (hker y)

theorem unsplit_forces_frob [Fintype k] (hp : (absNorm P).Prime) [CharP k (absNorm P)]
    (hu : ¬ ∃ Q R, IsLift ι P Q ∧ IsLift ι P R ∧ Q ≠ R)
    (σ : 𝓞 K ≃+* 𝓞 K)
    (hfix : ∀ y, σ (ι y) = ι y)
    (x : 𝓞 K) (hx : σ x ≠ x)
    (hb : absNorm (Ideal.span {σ x - x}) < absNorm P)
    (f : 𝓞 K →+* k) (hf : Function.Surjective f)
    (hker : ∀ y : 𝓞 F, f (ι y) = 0 ↔ y ∈ P)
    (ha : ∀ z, (f z + f (σ z))^(absNorm P) = f z + f (σ z))
    (hm : ∀ z, (f z * f (σ z))^(absNorm P) = f z * f (σ z)) :
    ∀ z, f (σ z) = (f z)^(absNorm P) := by
  have : Fact (absNorm P).Prime := ⟨hp⟩
  let g := f.comp σ.toRingHom
  rcases frob_alternatives f g ha hm with h|h
  · exfalso
    have hc := card_of_fixed (k := k) hp (fun y ↦ by
      obtain ⟨z,rfl⟩ := hf y
      exact h z)
    have hl := kernel_isLift hp hc f hf hker
    have hker' : ∀ y : 𝓞 F, g (ι y) = 0 ↔ y ∈ P := by
      intro y
      change f (σ (ι y)) = 0 ↔ _
      rw [hfix,hker]
    have hr := kernel_isLift hp hc g (hf.comp σ.surjective) hker'
    refine hu ⟨_,_,hl,hr,?_⟩
    intro he
    have he' : f x = f (σ x) := DFunLike.congr_fun (prime_card_ker_ext hp hc he) x
    have hs : Ideal.span {σ x - x} ≤ RingHom.ker f := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero]
      exact he'.symm
    have hd := absNorm_dvd_absNorm_of_le hs
    rw [hl.2.1] at hd
    have hn : 0 < absNorm (Ideal.span {σ x - x}) :=
      Nat.pos_of_ne_zero fun h0 ↦ hx (sub_eq_zero.mp (span_singleton_eq_bot.mp
        (absNorm_eq_zero_iff.mp h0)))
    exact (not_le_of_gt hb) (Nat.le_of_dvd hn hd)
  · exact fun z ↦ (h z).symm

end ReciprocalSums.Frobenius
