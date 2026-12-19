import ReciprocalSums.LocalFields.OneBase

/-!
# A cyclic quotient doubled by adjoining one geometric square root

A subgroup M of the original kernel of index two is normal as soon as
conjugation by a lift of 1 preserves it.  If the full turn of that lift
reverses the chosen root, the larger quotient is cyclic of twice the order.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.OnePlace Subgroup
open scoped Classical Topology

variable {G : Type*} [Group G] {n : ℕ} {s : G} {φ : G →* Digit n} {M : Subgroup G}

theorem digit_power (hs : φ s=Multiplicative.ofAdd 1) (i : ℕ) :
    (φ (s^i)).toAdd=(i:ZMod (2^n)) := by
  rw [map_pow,hs]
  change i • (1:ZMod (2^n))=_
  rw [nsmul_eq_mul,mul_one]

theorem digit_full (hs : φ s=Multiplicative.ofAdd 1) : φ (s^(2^n:ℕ))=1 := by
  apply Multiplicative.toAdd.injective
  rw [digit_power hs,ZMod.natCast_self]
  rfl

theorem digit_spans (hs : φ s=Multiplicative.ofAdd 1) (x : Digit n) :
    ∃ j : ℕ, φ (s^j)=x := by
  refine ⟨x.toAdd.val,Multiplicative.toAdd.injective ?_⟩
  rw [digit_power hs,ZMod.natCast_zmod_val]

theorem decompose (hs : φ s=Multiplicative.ofAdd 1)
    (hh : ∀ x : G, φ x=1 → x∈M ∨ (s^(2^n:ℕ))⁻¹*x∈M) (x : G) :
    ∃ j : ℕ, (s^j)⁻¹*x∈M := by
  obtain ⟨i,hi⟩ := digit_spans hs (φ x)
  rcases hh ((s^i)⁻¹*x) (by rw [map_mul,map_inv,hi,inv_mul_cancel]) with hx | hx
  · exact ⟨i,hx⟩
  exact ⟨i+2^n,by rw [pow_add,mul_inv_rev,mul_assoc];exact hx⟩

theorem doubled_normal (hs : φ s=Multiplicative.ofAdd 1)
    (hh : ∀ x : G, φ x=1 → x∈M ∨ (s^(2^n:ℕ))⁻¹*x∈M)
    (hc : ∀ x ∈ M, s⁻¹*x*s∈M) : M.Normal := by
  constructor
  intro x hx y
  obtain ⟨j,hj⟩ := decompose hs hh y⁻¹
  have hp (i : ℕ) : (s^i)⁻¹*x*s^i ∈ M := by
    induction i with
    | zero => simpa
    | succ i ih =>
      rw [pow_succ,mul_inv_rev]
      convert hc _ ih using 1
      group
  have h := M.mul_mem (M.mul_mem (M.inv_mem hj) (hp j)) hj
  convert h using 1
  group

theorem doubled_generator [M.Normal] (hs : φ s=Multiplicative.ofAdd 1)
    (hh : ∀ x : G, φ x=1 → x∈M ∨ (s^(2^n:ℕ))⁻¹*x∈M) :
    ∀ x : G ⧸ M, x ∈ zpowers (s : G ⧸ M) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  obtain ⟨j,hj⟩ := decompose hs hh a
  have h : QuotientGroup.mk' M (s^j)=QuotientGroup.mk' M a := QuotientGroup.eq.mpr hj
  rw [←h,map_pow]
  exact (zpowers (s : G ⧸ M)).pow_mem (mem_zpowers _) j

theorem order_next {x : G} (hh : x^(2^(n+1):ℕ)=1) (hn : x^(2^n:ℕ)≠1) :
    orderOf x=2^(n+1) := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hh)
  have hnj : ¬j≤n := fun h => hn (orderOf_dvd_iff_pow_eq_one.mp
    (he.symm ▸ pow_dvd_pow 2 h))
  rw [he,show j=n+1 by omega]

theorem doubled_digit [TopologicalSpace G] [IsTopologicalGroup G]
    (hs : φ s=Multiplicative.ofAdd 1)
    (hh : ∀ x : G, φ x=1 → x∈M ∨ (s^(2^n:ℕ))⁻¹*x∈M)
    (hc : ∀ x ∈ M, s⁻¹*x*s∈M) (ho : IsOpen (M:Set G))
    (ht : s^(2^(n+1):ℕ)∈M) (hn : s^(2^n:ℕ)∉M) :
    ∃ ψ : G →* Digit (n+1), Continuous ψ ∧ ψ s=Multiplicative.ofAdd 1 ∧
      ∀ x : G, ψ x=1 ↔ x∈M := by
  let : M.Normal := doubled_normal hs hh hc
  have hg := doubled_generator hs hh
  have eq (j : ℕ) : (s : G ⧸ M)^j=1 ↔ s^j∈M := by
    rw [←show QuotientGroup.mk' M (s^j)=(s:G ⧸ M)^j from map_pow _ _ _]
    exact QuotientGroup.eq_one_iff _
  have he : Nat.card (G ⧸ M)=2^(n+1) :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).symm.trans
      (order_next ((eq _).mpr ht) (mt (eq _).mp hn))
  let e := (zmodMulEquivOfGenerator hg he).symm
  let ψ := e.toMonoidHom.comp (QuotientGroup.mk' M)
  have hm (x : G) : ψ x=1 ↔ x∈M := by
    change e (x : G ⧸ M)=1 ↔ _
    rw [←map_one e,e.injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  exact ⟨ψ,continuous_of_open_subgroup ψ ho (fun {x} hx => (hm x).mpr hx),
    zmodMulEquivOfGenerator_symm_apply_generator hg he,hm⟩

end ReciprocalSums.RayClassGroups
