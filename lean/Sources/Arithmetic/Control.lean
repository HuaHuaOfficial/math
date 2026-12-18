import AstraDotsBridge
import AstraPower
import DotsLayer

/-!
# The precise two-power Selmer bound for the selected curves

The map from locally soluble pairs lands in the continuous two-power
Selmer group. Its image is the two-torsion. Its kernel comes from the
rational two-primary torsion.
-/
noncomputable section
namespace AstraSelmer
open DotsCover DotsCurve AddCommGroup
open scoped Classical
variable {m a b : ℚ} (hm : m≠0) (hl : m≠1)

theorem primary_half_iff {P : Points m} {R : Geom m} (hR : R+R=base m P) :
    R ∈ primaryComponent (Geom m) 2 ↔ ∃ n : ℕ, (2:ℕ)^n • P=0 := by
  let i : Points m →+ Geom m := pointHom (ι ℚ) rfl
  have hi : Function.Injective i := onPoints_injective (ι ℚ) rfl
  have h : R+R=i P := hR
  rw [mem_primaryComponent]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,hi (by rw [map_nsmul,map_zero,←h,smul_add,hn,zero_add])⟩
  rintro ⟨n,hn⟩
  exact ⟨n+1,by rw [pow_succ,mul_smul,two_smul,h,←map_nsmul,hn,map_zero]⟩

theorem boundary_sign_iff {χ ψ : Quad ℚ} (hχ : Cuts a χ) (hψ : Cuts b ψ) (R : Geom m) :
    boundary m R = signZ hm hl (χ,ψ) ↔
      ∃ P : Points m, R+R=base m P ∧ Represents P a b := by
  have hact : boundary m R = signZ hm hl (χ,ψ) ↔
      ∀ σ, act m σ R = R + geomTor hm hl (χ σ) (ψ σ) := by
    rw [Subtype.ext_iff,funext_iff]
    exact forall_congr' fun σ => by rw [boundary_apply,signZ_apply,sub_eq_iff_eq_add,add_comm]
  rw [hact]
  constructor
  · intro h
    have hf : ∀ σ : Γ ℚ, act m σ (R+R)=R+R := by
      intro σ
      rw [act_add,h,add_add_add_comm,geomTor_double,add_zero]
    obtain ⟨P,hP⟩ := (act_fixed _).mp hf
    exact ⟨P,hP.symm,(represents_iff hm hl hχ hψ hP.symm).mpr h⟩
  rintro ⟨P,hP,h⟩
  exact (represents_iff hm hl hχ hψ hP).mp h

def powerMap : LocalClasses m hm hl →+ SelInf m :=
  (toSelInf hm hl).comp (localSelmerEquiv hm hl).toAddMonoidHom

theorem powerMap_range : (powerMap hm hl).range = (byTwo (SelInf m)).ker := by
  ext x
  change (∃ z, toSelInf hm hl (localSelmerEquiv hm hl z)=x) ↔ (2:ℕ) • x=0
  rw [two_smul,←toSelInf_exact hm hl]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,hz⟩
  rintro ⟨z,hz⟩
  obtain ⟨w,rfl⟩ := (localSelmerEquiv hm hl).surjective z
  exact ⟨w,hz⟩

theorem powerMap_zero (u : PairRep m) :
    powerMap hm hl (loc hm hl u) = 0 ↔
    ∃ P : Points m, (∃ n : ℕ, (2:ℕ)^n • P=0) ∧ Represents P u.val.1 u.val.2 := by
  change toSelInf hm hl (Additive.ofMul (ofRep hm hl u)) = 0 ↔ _
  rw [toSelInf_kernel]
  have h (R : Geom m) :
      boundary m R = signZ hm hl (ofRep hm hl u).val ↔
        ∃ P : Points m, R+R=base m P ∧ Represents P u.val.1 u.val.2 :=
    boundary_sign_iff hm hl (cuts_character (Units.mk0 u.val.1 u.property.1))
      (cuts_character (Units.mk0 u.val.2 u.property.2.1)) R
  constructor
  · rintro ⟨R,hr,hz⟩
    obtain ⟨P,hP,hrep⟩ := (h R).mp hz
    exact ⟨P,(primary_half_iff hP).mp hr,hrep⟩
  rintro ⟨P,hP,hrep⟩
  obtain ⟨R,hR⟩ := geometric_half hm hl (base m P)
  exact ⟨R,(primary_half_iff hR).mpr hP,(h R).mpr ⟨P,hR,hrep⟩⟩

theorem powerMap_ker (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) :
    (powerMap hm hl).ker = (torsionKummer hm hl).range := by
  ext x
  refine Quotient.inductionOn x ?_
  intro u
  change loc hm hl u ∈ (powerMap hm hl).ker ↔ loc hm hl u ∈ (torsionKummer hm hl).range
  rw [AddMonoidHom.mem_ker,powerMap_zero]
  constructor
  · rintro ⟨P,hP,h⟩
    refine ⟨⟨P,(primary_torsion hm hl hms hls P).mp hP⟩,?_⟩
    change descent hm hl (P : ModTwo m)=Quotient.mk (relation m) u
    rw [descent_mk]
    exact Quotient.sound h
  rintro ⟨P,hP⟩
  change descent hm hl (P.val : ModTwo m)=Quotient.mk (relation m) u at hP
  rw [descent_mk] at hP
  exact ⟨P.val,(primary_torsion hm hl hms hls P.val).mpr P.property,Quotient.exact hP⟩

theorem powerTwoEquiv (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m)) :
    Nonempty (ModBranch hm hl ≃+ (byTwo (SelInf m)).ker) := by
  rw [←powerMap_range hm hl]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq (powerMap_ker hm hl hms hls).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (powerMap hm hl))⟩

include hm hl in
theorem powerTwoCount (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (h8 : Nat.card (Classes m)=8) :
    Nat.card (byTwo (SelInf m)).ker=2 := by
  obtain ⟨e⟩ := powerTwoEquiv hm hl hms hls
  rw [←Nat.card_congr e.toEquiv]
  exact mod_branch_card hm hl hms hls h8

include hm hl in
theorem powerLayerBound (hms : ¬IsSquare m) (hls : ¬IsSquare (1-m))
    (h8 : Nat.card (Classes m)=8) (n : ℕ) :
    Finite (layer (SelInf m) n) ∧ Nat.card (layer (SelInf m) n)≤2^n := by
  have hfin := Nat.finite_of_card_ne_zero (h8.trans_ne (by decide))
  exact control_layers h8.le hms hls (powerMap hm hl) (powerMap_ker hm hl hms hls).ge
    (powerMap_range hm hl) n

theorem sample_power_control {K : ℕ} {ε : ℚ} (s : Sample K ε m) :
    Nat.card (byTwo (SelInf m)).ker=2 ∧
    (∀ n : ℕ, Finite (layer (SelInf m) n) ∧ Nat.card (layer (SelInf m) n)≤2^n) ∧
    Finite (ShaTwo m) ∧ Nat.card (ShaTwo m)≤2 ∧
    (HasNegativeX m ↔ Subsingleton (ShaTwo m)) := by
  obtain ⟨hp,hq,-,hms,hls,-,⟨b,hb,he⟩,hf,h8,-⟩ := s.gates
  exact ⟨powerTwoCount hp.ne' hq.ne hms hls h8,
    powerLayerBound hp.ne' hq.ne hms hls h8,shaTwo_finite hp.ne' hq.ne h8,
    actual_two_bound hp.ne' hq.ne h8.le,negative_iff_sha hp.ne' hq hms hls h8 hb he⟩

end AstraSelmer
#print axioms AstraSelmer.powerMap_range
#print axioms AstraSelmer.powerMap_ker
#print axioms AstraSelmer.powerTwoCount
#print axioms AstraSelmer.powerLayerBound
#print axioms AstraSelmer.sample_power_control
