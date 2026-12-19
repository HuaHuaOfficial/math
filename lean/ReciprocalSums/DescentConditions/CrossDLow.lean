import ReciprocalSums.DescentConditions.CrossDEight
import ReciprocalSums.DescentCohomology.CTLogLine

/-! The genuine point-line as a rank one module for a split multiplicative
dyadic curve; the old quotient at v(1-m)=4 is not used. -/
noncomputable section
namespace ReciprocalSums.CrossDyad
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer AddCommGroup AddSubgroup Module Filter
open ReciprocalSums.DescentCohomology.LocalTwo
open scoped Classical ReciprocalSums.DescentCohomology.LocalTwo TensorProduct Topology
set_option autoImplicit false
set_option maxHeartbeats 610000
local notation "F" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:F} {L:Points m →+ F}

theorem Stiff.term (h₀:Stiff m) {n:ℕ} {P:Points m} {x:image m} (h:Term n P x) :
    x=0 ↔ ∃ Q:Points m, (4:ℕ) • (P- (2:ℕ)^n • Q)=0 := by
  obtain ⟨R,f,hR,hf,hx⟩ := h
  rw [Subtype.ext_iff]
  change x.val=0 ↔ _
  rw [←hx,primaryClass_zero]
  constructor
  · rintro ⟨T,hT,hb⟩
    obtain ⟨Q,hQ⟩ := emb_of_boundary (R:=R-T) (by rw [map_sub,hb,hf,sub_self])
    obtain ⟨k,hk⟩ := mem_primaryComponent.mp hT
    refine ⟨Q,h₀.bound k _ ?_⟩
    apply emb_inj
    rw [map_nsmul,map_sub,map_nsmul,hQ,smul_sub _ R T,hR,sub_sub_cancel,
      ←mul_smul,mul_comm,mul_smul,hk,smul_zero,map_zero]
  rintro ⟨Q,hQ⟩
  refine ⟨R-emb m Q,mem_primaryComponent.mpr ⟨2+n,?_⟩,?_⟩
  · rw [pow_add,mul_smul,smul_sub,hR,←map_nsmul,←map_sub,←map_nsmul,
      show (2:ℕ)^2=4 by decide,hQ,map_zero]
  rw [map_sub,emb_zero,sub_zero,hf]

theorem Stiff.kernel (h₀:Stiff m) (hm:m≠0) (hl:m≠1) :
    (pull hm hl).ker=layer (Points m) 2 ⊔ (byTwo (Points m)).range := by
  ext P
  rw [AddMonoidHom.mem_ker,←one_term hm hl P,h₀.term (line_term hm hl P 1),pow_one]
  constructor
  · rintro ⟨Q,hQ⟩
    exact AddSubgroup.mem_sup.mpr ⟨P-(2:ℕ) • Q,hQ,_,⟨Q,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨T,hT,_,⟨Q,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp h
  exact ⟨Q,by rw [show byTwo (Points m) Q=(2:ℕ) • Q from rfl,add_sub_cancel_right];exact hT⟩

theorem Stiff.two_class (hm:m≠0) (hl:m≠1) (h₀:Stiff m) :
    Nat.card (byTwo (image m)).ker=2 := by
  have hk : Nat.card (byTwo (Points m)).ker=4 := by
    let e : (byTwo (Points m)).ker ≃ {P:Points m // P+P=0} :=
      { toFun := fun x => ⟨x.val, (two_smul ℕ x.val).symm.trans x.property⟩
        invFun := fun x => ⟨x.val, (two_smul ℕ x.val).trans x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Nat.card_congr e).trans (ReciprocalSums.Selmer.torsion_card hm hl)
  rw [←pull_range hm hl,←index_ker,h₀.kernel hm hl]
  exact local_index h₀.stop hk h₀.eight

theorem Stiff.dyadic_image (hm:m≠0) (hl:m≠1) (h₀:Stiff m) :
    Nonempty (image m ≃+ ReciprocalSums.EllipticCurves.Dyadic) := by
  have h₂ := Stiff.two_class hm hl h₀
  let _ : Finite (byTwo (image m)).ker := Nat.finite_of_card_ne_zero (h₂.trans_ne (by decide))
  have hp : TwoPrimary (image m) := by
    intro x
    obtain ⟨n,hn⟩ := primary_member x.val
    exact ⟨n,Subtype.ext hn⟩
  rcases dyadic_dichotomy hp h₂.le with h|h
  · have hi := Finite.injective_iff_surjective.mpr (halves hm hl)
    have hz : (byTwo (image m)).ker=⊥ := AddMonoidHom.ker_eq_bot _ hi
    rw [hz] at h₂
    simp at h₂
  exact h


theorem Stiff.local_tate (hm:m≠0) (hl:m≠1) (h₀:Stiff m) :
    Module.Finite ℤ_[2] (Tate (image m)) ∧ finrank ℤ_[2] (Tate (image m))=1 := by
  have h₂ := Stiff.two_class hm hl h₀
  let _ : Finite (byTwo (image m)).ker := Nat.finite_of_card_ne_zero (h₂.trans_ne (by decide))
  have hb (n:ℕ) : Finite (layer (image m) n) ∧ Nat.card (layer (image m) n)≤2^n := by
    simpa only [h₂] using layer_growth (image m) n
  obtain ⟨hf,hr⟩ := dual_two_corank (is_primary m) hb
  obtain ⟨e⟩ := Stiff.dyadic_image hm hl h₀
  obtain ⟨hfin,hR⟩ := tate_rank (S:=image m) (Or.inr ⟨e⟩)
  exact ⟨hfin,hR.trans (le_antisymm hr (dual_rank_infinite e))⟩

theorem Stiff.exists_odd (hm:m≠0) (hl:m≠1) (h₀:Stiff m) :
    ∃ P:Points m, pull hm hl P≠0 := by
  by_contra h
  have he : (pull hm hl).range=⊥ := by
    refine bot_unique ?_
    rintro _ ⟨P,rfl⟩
    exact not_not.mp (fun hn => h ⟨P,hn⟩)
  have h₂ := Stiff.two_class hm hl h₀
  rw [←pull_range hm hl,he] at h₂
  simp at h₂

theorem Stiff.line_integral (hm:m≠0) (hl:m≠1) (h₀:Stiff m)
    {P:Points m} (hp:pull hm hl P≠0) :
    ∃ e:Tate (image m) ≃ₗ[O] O, e (linePoint hm hl P)=1 := by
  obtain ⟨hf,hr⟩ := Stiff.local_tate hm hl h₀
  let _ := tate_regular (S:=image m)
  let e : Tate (image m) ≃ₗ[O] O :=
    LinearEquiv.ofFinrankEq _ _ (hr.trans (finrank_self O).symm)
  have hu : IsUnit (e (linePoint hm hl P)) := by
    by_contra hn
    obtain ⟨b,hb⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp hn)
    have he : linePoint hm hl P=(2:ℕ) • e.symm b := by
      apply e.injective
      rw [map_nsmul,e.apply_symm_apply,nsmul_eq_mul]
      exact hb
    apply hp
    rw [←one_term hm hl,he]
    change (2:ℕ) • e.symm b (dyadicModuleEquiv (denominator 1))=0
    have h₂ := denominator_killed 1
    rw [pow_one] at h₂
    rw [←map_nsmul,←map_nsmul,h₂,map_zero,map_zero]
  obtain ⟨u,hu⟩ := hu
  refine ⟨e.trans (LinearEquiv.smulOfUnit u⁻¹),?_⟩
  change (↑u⁻¹:O) * e (linePoint hm hl P)=1
  rw [←hu,Units.inv_mul]

end ReciprocalSums.CrossDyad
