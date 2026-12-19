import ReciprocalSums.Sieve.RootJointInertia
import ReciprocalSums.Arithmetic.CycloConj

/-! Independent Pell packets.  There is no auxiliary elliptic curve or
sample: flip sqrt 2 by its own inertia, preserving the cyclotomic data
and all quadratic marks by a commutator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace ReciprocalSums.CrossPrime.Pell
open ReciprocalSums.Selmer ReciprocalSums.Frobenius G5.RootJoint

theorem flip_one {z : AA} (hz : z^2=2) (p : ℕ) (hp : p.Prime) (hp2 : ¬p∣2) :
    ∃ ρ : GI,
      (∀ (a : ℚ) (x : AA), x^2=ι ℚ a → ρ x=x) ∧
      (∀ ξ : AA, IsOfFinOrder ξ → ρ ξ=ξ) ∧
      ∀ (q : ℕ), q.Prime → ∀ (c e : ℤ) (u : AA),
        c^2-2*e^2=(q:ℤ) → u^2=(c:AA)+(e:AA)*z →
        ρ u=if q=p then -u else u := by
  obtain ⟨σ,-,hσ⟩ := prime_flip 2 Nat.prime_two
  have hσz : σ z= -z := hσ z (by simpa using hz)
  obtain ⟨τ,hτ,hτp⟩ := prime_flip p hp
  have hτz : τ z=z := inertia_rational hτ hp2 hp2 hz
  refine ⟨switch σ τ,fun a x hx => switch_radical σ τ hx,
    fun ξ hξ => switch_root_of_unity σ τ hξ,?_⟩
  intro q hq c e u hn hu
  have hP := norm_product σ hz hσz hn hu
  have hu0 : u≠0 := by
    intro h
    rw [h,zero_mul,zero_pow (by decide)] at hP
    exact (Nat.cast_ne_zero.mpr hq.ne_zero : (q:AA)≠0) hP.symm
  have htu : τ u=u ∨ τ u= -u := sq_eq_sq_iff_eq_or_eq_neg.mp (by
    rw [←map_pow,hu,map_add,map_intCast,map_mul,map_intCast,hτz])
  by_cases hqp : q=p
  · rw [ite_eq_left hqp]
    apply switch_product_negated σ τ hu0 htu
    exact hτp _ (hqp ▸ hP)
  · rw [ite_eq_right hqp]
    apply switch_product_fixed σ τ hu0 htu
    exact inertia_rational hτ hp2
      ((Nat.prime_dvd_prime_iff_eq hp hq).not.mpr (Ne.symm hqp)) hP


theorem prescribe {I : Type*} [Finite I] {j : ℕ}
    (q : I→ℕ) (hinj : Function.Injective q)
    (hq : ∀ i, (q i).Prime) (ho : ∀ i, Odd (q i)) (c e χ : I→ℤ)
    (hn : ∀ i, (c i)^2-2*(e i)^2=(q i:ℤ)) (hχ : ∀ i, χ i=1 ∨ χ i= -1)
    {ζ z : AA} {u : I→AA}
    (hζ : IsOfFinOrder ζ) (hz : z^2=2) (hu : ∀ i, (u i)^2=(c i:AA)+(e i:AA)*z)
    (γ : GI) (hγ : FixPositive γ) (hγζ : γ ζ=ζ^j) :
    ∃ σ : GI, FixPositive σ ∧ σ ζ=ζ^j ∧
      ∀ i, σ (u i)=(χ i:AA)*u i := by
  classical
  letI := Fintype.ofFinite I
  have go : ∀ J : Finset I, ∃ σ : GI, FixPositive σ ∧ σ ζ=ζ^j ∧
      ∀ i∈J, σ (u i)=(χ i:AA)*u i := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨γ,hγ,hγζ,by simp⟩
    | @insert i J hi ih =>
      obtain ⟨σ,hP,hZ,hU⟩ := ih
      by_cases hnew : σ (u i)=(χ i:AA)*u i
      · refine ⟨σ,hP,hZ,?_⟩
        intro l hl
        rcases Finset.mem_insert.mp hl with h|h
        · subst l; exact hnew
        exact hU l h
      have hq2 : ¬q i∣2 := (Nat.prime_dvd_prime_iff_eq (hq i) Nat.prime_two).not.mpr
        (fun h => by have hodd := Nat.odd_iff.mp (ho i); omega)
      obtain ⟨ρ,hR,hUnity,hA⟩ := flip_one hz (q i) (hq i) hq2
      have hχsq : (χ i:AA)^2=1 := by rcases hχ i with h|h <;> rw [h] <;> norm_num
      have hsz : σ z=z := hP 2 z (by norm_num) (by simpa using hz)
      have hsq : (σ (u i))^2=((χ i:AA)*u i)^2 := by
        rw [←map_pow,hu i,map_add,map_intCast,map_mul,map_intCast,hsz,
          mul_pow,hχsq,one_mul,hu i]
      have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hnew
      refine ⟨σ*ρ,?_,?_,?_⟩
      · intro a x ha hx
        rw [AlgEquiv.mul_apply,hR a x hx,hP a x ha hx]
      · rw [AlgEquiv.mul_apply,hUnity ζ hζ,hZ]
      intro l hl
      rcases Finset.mem_insert.mp hl with h|hl
      · subst l
        have hh := hA (q i) (hq i) (c i) (e i) (u i) (hn i) (hu i)
        rw [ite_eq_left rfl] at hh
        rw [AlgEquiv.mul_apply,hh,map_neg,hneg,neg_neg]
      have hli : l≠i := fun h => hi (h ▸ hl)
      have hqi : q l≠q i := fun h => hli (hinj h)
      have hh := hA (q l) (hq l) (c l) (e l) (u l) (hn l) (hu l)
      rw [ite_eq_right hqi] at hh
      rw [AlgEquiv.mul_apply,hh,hU l hl]
  obtain ⟨σ,hP,hZ,hU⟩ := go Finset.univ
  exact ⟨σ,hP,hZ,fun i => hU i (Finset.mem_univ i)⟩

theorem initial {I : Type} [Finite I] {M : ℕ} (hM : 0<M) (q : I→ℕ)
    (hinj : Function.Injective q) (hq : ∀ i, (q i).Prime) (ho : ∀ i, Odd (q i))
    (c e χ : I→ℤ) (hn : ∀ i, (c i)^2-2*(e i)^2=(q i:ℤ))
    (hχ : ∀ i, χ i=1 ∨ χ i= -1) :
    ∃ (ρ : Γ ℚ) (ζ z : Ω ℚ) (u : I→Ω ℚ), FixPositive ρ ∧
      IsPrimitiveRoot ζ (16*M) ∧ ρ ζ=ζ^(8*M-1) ∧ z^2=2 ∧ ρ z=z ∧
      (∀ i, (u i)^2=(c i:Ω ℚ)+(e i:Ω ℚ)*z) ∧
      ∀ i, ρ (u i)=(χ i:Ω ℚ)*u i := by
  have : NeZero (16*M) := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (Ω ℚ) (16*M)
  obtain ⟨γ,hγ,gγ⟩ := cyclo_lift hM hζ
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (2:AA) (show 0<2 by decide)
  choose u hu using (fun i : I => IsAlgClosed.exists_pow_nat_eq
    ((c i:AA)+(e i:AA)*z) (show 0<2 by decide))
  obtain ⟨ρ,hP,hZ,hU⟩ := prescribe q hinj hq ho c e χ hn hχ
    (hζ.isOfFinOrder (by omega : 16*M≠0)) hz hu γ hγ gγ
  exact ⟨ρ,ζ,z,u,hP,hζ,hZ,hz,hP 2 z (by norm_num) (by simpa using hz),hu,hU⟩

end ReciprocalSums.CrossPrime.Pell
