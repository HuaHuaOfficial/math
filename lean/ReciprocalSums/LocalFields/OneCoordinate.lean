import ReciprocalSums.LocalFields.OneDigits

/-! A normalized procyclic test determines every finite
two-power quotient, with no preferred target generator. -/

set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.OnePlace
open Subgroup ReciprocalSums.TateModule
open scoped Classical

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group B] [TopologicalSpace B] [Finite B] [DiscreteTopology B]
    {s : G} {I : Set G} {n : ℕ}

theorem TestAt.coordinate (hs : TestAt I s) (φ : G →* Digit n)
    (hc : Continuous φ) (hi : ∀ u ∈ I, φ u=1) (he : φ s=Multiplicative.ofAdd 1)
    (ψ : G →* B) (hd : Continuous ψ) (hj : ∀ u ∈ I, ψ u=1)
    (hp : ∀ x, ψ x^(2^n:ℕ)=1) (x : G) :
    ψ x=ψ s^(φ x).toAdd.val := by
  let F := φ.prod ψ
  have hF : Continuous F := hc.prodMk hd
  have hn : IsOpen (F.ker : Set G) :=
    (isOpen_discrete ({1} : Set (Digit n × B))).preimage hF
  have hi' : I ⊆ F.ker := by
    intro u hu
    exact Prod.ext (hi u hu) (hj u hu)
  have : Finite (G ⧸ F.ker) :=
    Finite.of_injective _ (QuotientGroup.quotientKerEquivRange F).injective
  have hpow (y : G ⧸ F.ker) : y^(2^n:ℕ)=1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ y
    rw [←map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    change (φ (g^(2^n:ℕ)),ψ (g^(2^n:ℕ)))=(1,1)
    rw [map_pow,map_pow,hp]
    have hcard : Nat.card (Digit n)=2^n := by
      rw [Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]
    have hh : (φ g)^Nat.card (Digit n)=1 := pow_card_eq_one'
    rw [hcard] at hh
    rw [hh]
  have hmem : (x : G ⧸ F.ker) ∈ Submonoid.powers (s : G ⧸ F.ker) := by
    rw [mem_powers_iff_mem_zpowers]
    exact hs.generator hn hi' (power_group hpow) _
  obtain ⟨k,hk⟩ := hmem
  have hh : F (s^k)=F x :=
    congrArg Subtype.val (congrArg (QuotientGroup.quotientKerEquivRange F)
      ((map_pow (QuotientGroup.mk' _) _ _).trans hk))
  have ha : φ (s^k)=φ x := congrArg Prod.fst hh
  have hb : ψ (s^k)=ψ x := congrArg Prod.snd hh
  rw [map_pow,he] at ha
  rw [map_pow] at hb
  have hv : (φ x).toAdd=(k:ZMod (2^n)) := by
    rw [←ha]
    change k • (1:ZMod (2^n))=_
    rw [nsmul_eq_mul,mul_one]
  rw [←hb,hv,ZMod.val_natCast]
  have ho := isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n,by positivity,hp s⟩
  exact ho.pow_eq_pow_iff_modEq.mpr ((Nat.mod_modEq k (2^n)).symm.of_dvd
    (orderOf_dvd_of_pow_eq_one (hp s)))

end ReciprocalSums.OnePlace
