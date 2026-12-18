import DotsTorsionSigns

/-! The intermediate fields are cut out by the actual 2-power
cocycle.  At each exponent there are at most two quadratic steps,
the two coordinates corresponding to roots 1 and 0. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer Filter
open scoped Classical Topology
variable {m : ℚ} (hm : m≠0) (hl : m≠1) (f : ZOne m)

theorem f_one : f.val 1=0 := (continuous_near_one f).self_of_nhds

def level (n : ℕ) : Subgroup G where
  carrier := {σ | (2:ℕ)^n • f.val σ=0}
  one_mem' := by change (2:ℕ)^n • f.val 1=0;rw [f_one,smul_zero]
  mul_mem' := by
    intro σ τ hσ hτ
    change (2:ℕ)^n • f.val σ=0 at hσ
    change (2:ℕ)^n • f.val τ=0 at hτ
    change (2:ℕ)^n • f.val (σ*τ)=0
    have ht : (2:ℕ)^n • act m σ (f.val τ)=0 := by
      change (2:ℕ)^n • actHom m σ (f.val τ)=0
      rw [←map_nsmul,hτ,map_zero]
    rw [cocycle,smul_add,ht,hσ,zero_add]
  inv_mem' := by
    intro σ hσ
    change (2:ℕ)^n • f.val σ=0 at hσ
    have h := cocycle f σ⁻¹ σ
    rw [inv_mul_cancel,f_one] at h
    have ht : (2:ℕ)^n • act m σ⁻¹ (f.val σ)=0 := by
      change (2:ℕ)^n • actHom m σ⁻¹ (f.val σ)=0
      rw [←map_nsmul,hσ,map_zero]
    have he := congrArg (fun P => (2:ℕ)^n • P) h
    rw [smul_zero,smul_add,ht,zero_add] at he
    exact he.symm

theorem level_open (n : ℕ) : IsOpen (level f n : Set G) := by
  apply isOpen_iff_mem_nhds.mpr
  intro σ hσ
  filter_upwards [cocycle_locally_constant f σ] with τ hτ
  change (2:ℕ)^n • f.val τ=0
  rw [hτ]
  exact hσ

def project (P : Geom m) : GeomTwo m :=
  if h : (2:ℕ) • P=0 then ⟨P,h⟩ else 0

def topPoint (n : ℕ) (σ : G) : GeomTwo m := project ((2:ℕ)^n • f.val σ)

theorem top_val (n : ℕ) {σ : G} (hσ : σ∈level f (n+1)) :
    (topPoint f n σ).val=(2:ℕ)^n • f.val σ := by
  have he : (2:ℕ) • ((2:ℕ)^n • f.val σ)=0 := by
    rw [←mul_smul,←pow_succ']
    exact hσ
  unfold topPoint project
  simp only [he,dite_true]

theorem top_lc (n : ℕ) : Loc (topPoint f n) := by
  intro σ
  filter_upwards [cocycle_locally_constant f σ] with τ hτ
  unfold topPoint
  rw [hτ]

include hm hl in
theorem top_mul (n : ℕ) {σ τ : G}
    (hσ : σ∈level f (n+1)) (hτ : τ∈level f (n+1)) :
    topPoint f n (σ*τ)=topPoint f n σ+topPoint f n τ := by
  apply Subtype.ext
  change (topPoint f n (σ*τ)).val=(topPoint f n σ).val+(topPoint f n τ).val
  have ht := geom_two_fixed hm hl (topPoint f n τ) σ
  rw [top_val f n hτ] at ht
  rw [top_val f n ((level f (n+1)).mul_mem hσ hτ),top_val f n hσ,top_val f n hτ,
    cocycle,smul_add,add_comm]
  congr 1
  change (2:ℕ)^n • actHom m σ (f.val τ)=_
  rw [←map_nsmul]
  exact ht

def lead (n : ℕ) (σ : G) : Scalar := (signs hm hl (topPoint f n σ)).1
def trail (n : ℕ) (σ : G) : Scalar := (signs hm hl (topPoint f n σ)).2

theorem lead_bit (n : ℕ) : IsBit (level f (n+1)) (lead hm hl f n) := by
  constructor
  · intro σ
    filter_upwards [top_lc f n σ] with τ hτ
    unfold lead
    rw [hτ]
  intro σ hσ τ hτ
  unfold lead
  rw [top_mul hm hl f n hσ hτ,map_add,Prod.fst_add]

theorem trail_bit (n : ℕ) : IsBit (cut (lead_bit hm hl f n)) (trail hm hl f n) := by
  constructor
  · intro σ
    filter_upwards [top_lc f n σ] with τ hτ
    unfold trail
    rw [hτ]
  intro σ hσ τ hτ
  unfold trail
  rw [top_mul hm hl f n hσ.1 hτ.1,map_add,Prod.snd_add]

theorem cut_trail (n : ℕ) : cut (trail_bit hm hl f n)=level f n := by
  ext σ
  constructor
  · rintro ⟨⟨hσ,h₁⟩,h₂⟩
    have he : signs hm hl (topPoint f n σ)=0 := Prod.ext h₁ h₂
    have hz := (map_eq_zero_iff _ (signs hm hl).injective).mp he
    change (2:ℕ)^n • f.val σ=0
    rw [←top_val f n hσ,hz]
    rfl
  intro h
  have hσ : σ∈level f (n+1) := killed_later (Nat.le_succ n) (show (2:ℕ)^n • f.val σ=0 from h)
  have he : topPoint f n σ=0 := Subtype.ext ((top_val f n hσ).trans h)
  have hz : signs hm hl (topPoint f n σ)=0 := by rw [he,map_zero]
  exact ⟨⟨hσ,congrArg Prod.fst hz⟩,congrArg Prod.snd hz⟩

end DotsCurve.Tower
#print axioms DotsCurve.Tower.level_open
#print axioms DotsCurve.Tower.lead_bit
#print axioms DotsCurve.Tower.trail_bit
#print axioms DotsCurve.Tower.cut_trail
