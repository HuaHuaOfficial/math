import DotsRestricted
import DotsPairPrimitive

/-! CP121. The first-component restriction maps every genuine paired
Selmer cycle into the restricted cycles with all their local conditions.
A conjugation of the embedding changes the primitive by a cochain value. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter AddCommGroup
open scoped Classical Topology

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def slot (a : ℤˣ) : X × X →+ X :=
  if a = 1 then AddMonoidHom.fst X X else AddMonoidHom.snd X X

theorem slot_pair (a : ℤˣ) (f : X →+ X) (P : X × X) :
    slot a (pairOp a f P) = f P.1 := by
  by_cases h : a = 1 <;> simp [h,pairOp,slot]

theorem slot_map (a : ℤˣ) (f : X →+ Y) (P : X × X) :
    slot a (f.prodMap f P) = f (slot a P) := by
  by_cases h : a = 1 <;> simp [h,slot]
end

variable (D : System) (χ : Quad ℚ)

theorem paired_conj (f : (D.paired χ).cycles) (a σ : Γ ℚ) (h : χ σ = 1) :
    D.ρ a (f.val (a⁻¹ * σ * a)).1 =
      D.ρ σ (slot (χ a) (f.val a)) + slot (χ a) (f.val σ) - slot (χ a) (f.val a) := by
  have hh : (D.paired χ).ρ a (f.val (a⁻¹ * σ * a)) + f.val a =
      (D.paired χ).ρ σ (f.val a) + f.val σ := by
    rw [←f.property.1,←f.property.1,←mul_assoc,mul_inv_cancel_left]
  change pairOp (χ a) (D.ρ a) (f.val (a⁻¹*σ*a)) + (show D.A × D.A from f.val a) =
    pairOp (χ σ) (D.ρ σ) (f.val a) + (show D.A × D.A from f.val σ) at hh
  rw [show pairOp (χ σ) (D.ρ σ) = (D.ρ σ).prodMap (D.ρ σ) from ite_eq_left h] at hh
  have h' := congrArg (slot (χ a)) hh
  erw [map_add,map_add,slot_pair,slot_map] at h'
  exact eq_sub_iff_add_eq.mpr h'

def projected (f : (D.paired χ).cycles) (σ : Γ ℚ) : D.A :=
  if χ σ = 1 then (f.val σ).1 else 0

theorem projected_local (f : (D.paired χ).cycles) :
    D.restrictedLocal χ (D.projected χ f) := by
  intro v a
  obtain ⟨P,hP⟩ := f.property.2.2.2 v
  refine ⟨slot (χ a) P + D.r v (slot (χ a) (f.val a)),fun σ h => ?_⟩
  have hh := hP σ
  change pairOp (χ (resGal (placeMap v) σ)) (D.ρv v σ) P - (show D.B v × D.B v from P) =
    (D.r v).prodMap (D.r v) (f.val _) at hh
  rw [pairOp,ite_eq_left h] at hh
  have hg := congrArg (slot (χ a)) hh
  erw [map_sub,slot_map,slot_map] at hg
  rw [projected,ite_eq_left ((conj_sign _ _ _).trans h),D.paired_conj χ f _ _ h,
    map_sub,map_add,map_add,D.equiv,←hg]
  abel

theorem projected_cycle (f : (D.paired χ).cycles) : D.projected χ f ∈ D.hcycles χ := by
  refine ⟨fun σ h => by rw [projected,ite_eq_right h],?_,?_,?_,D.projected_local χ f⟩
  · intro σ τ hs ht
    have h := f.property.1 σ τ
    change (show D.A × D.A from f.val (σ*τ)) =
      pairOp (χ σ) (D.ρ σ) (f.val τ) + (show D.A × D.A from f.val σ) at h
    rw [pairOp,ite_eq_left hs] at h
    rw [projected,projected,projected,ite_eq_left hs,ite_eq_left ht,
      ite_eq_left (by rw [map_mul,hs,ht,one_mul])]
    exact congrArg Prod.fst h
  · filter_upwards [f.property.2.1] with σ h
    simp [projected,h]
    exact fun _ => rfl
  obtain ⟨n,hn⟩ := mem_primaryComponent.mp f.property.2.2.1
  apply mem_primaryComponent.mpr
  refine ⟨n,funext fun σ => ?_⟩
  rw [Pi.smul_apply,projected,Pi.zero_apply]
  by_cases h : χ σ = 1
  · rw [ite_eq_left h]
    exact congrArg Prod.fst (show (2:ℕ)^n • f.val σ = 0 from congrFun hn σ)
  rw [ite_eq_right h,smul_zero]

def restrictHalf : (D.paired χ).cycles →+ D.hcycles χ where
  toFun f := ⟨_,D.projected_cycle χ f⟩
  map_zero' := Subtype.ext (funext fun σ => by simp [projected];exact fun _ => rfl)
  map_add' f g := Subtype.ext (funext fun σ => by
    change D.projected χ (f+g) σ = D.projected χ f σ + D.projected χ g σ
    by_cases h : χ σ = 1 <;> simp [projected,h]
    rfl)

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.paired_conj
#print axioms DotsCurve.Center.System.projected_local
#print axioms DotsCurve.Center.System.restrictHalf
