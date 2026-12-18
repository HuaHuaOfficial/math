import AstraOneHalf

/-! A direct counting argument for units modulo B², including the case
that B is not radical.  This will be used in an arbitrary finite layer. -/

set_option autoImplicit false
noncomputable section
namespace G5.AstraOnePlace
open Ideal
open scoped Classical
variable {A : Type*} [CommRing A] {B : Ideal A}

def pick (z : A ⧸ B) : A := (Ideal.Quotient.mk_surjective z).choose

@[simp] theorem mk_pick (z : A ⧸ B) : Ideal.Quotient.mk B (pick z)=z :=
  (Ideal.Quotient.mk_surjective z).choose_spec

theorem residue_bound {X : Type*} [Finite (A ⧸ B)] [Finite (A ⧸ B^2)]
    (f : X → A) (hu : ∀ i, IsUnit (Ideal.Quotient.mk B (f i)))
    (hi : Function.Injective (fun i => Ideal.Quotient.mk (B^2) (f i))) :
    Nat.card X * Nat.card (A ⧸ B) ≤
      Nat.card (A ⧸ B)ˣ * Nat.card (A ⧸ B^2) := by
  let F : (X × (A ⧸ B)) → (A ⧸ B)ˣ × (A ⧸ B^2) := fun p =>
    ((hu p.1).unit,Ideal.Quotient.mk (B^2) (f p.1 + pick p.2))
  have hf : Function.Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have he : Ideal.Quotient.mk B (f i) = Ideal.Quotient.mk B (f j) :=
      congrArg Units.val (congrArg Prod.fst h)
    have h₂ : Ideal.Quotient.mk (B^2) (f i + pick a) =
        Ideal.Quotient.mk (B^2) (f j + pick b) := congrArg Prod.snd h
    have h₁ : Ideal.Quotient.mk B (f i + pick a) =
        Ideal.Quotient.mk B (f j + pick b) :=
      Ideal.Quotient.eq.mpr (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)
        (Ideal.Quotient.eq.mp h₂))
    rw [map_add,map_add,he,mk_pick,mk_pick,add_right_inj] at h₁
    subst b
    rw [map_add,map_add,add_left_inj] at h₂
    exact Prod.ext (hi h₂) rfl
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective F hf

theorem lift_unit (hB : (2:A) ∈ B) {x : A} (h : IsUnit (Ideal.Quotient.mk B x)) :
    IsUnit (Ideal.Quotient.mk (B^2) x) := by
  obtain ⟨u,hu⟩ := h
  let y := pick (B:=B) (↑(u⁻¹))
  have hh : Ideal.Quotient.mk B (x*y)=1 := by
    rw [map_mul,←hu,show Ideal.Quotient.mk B y=↑(u⁻¹) from mk_pick _,Units.mul_inv]
  have he := mod_square_one hB hh
  rw [map_mul,sq (Ideal.Quotient.mk (B^2) x * _)] at he
  let q := Ideal.Quotient.mk (B^2)
  have hq : IsUnit (q x * q y * (q x * q y)) := by
    change q x * q y * (q x * q y)=1 at he
    rw [he]
    exact isUnit_one
  exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hq)

theorem mod_product_square (hB : (2:A) ∈ B) {a b x y : A}
    (hx : IsUnit (Ideal.Quotient.mk B x))
    (he : Ideal.Quotient.mk (B^2) (a*x^2)=Ideal.Quotient.mk (B^2) (b*y^2)) :
    ∃ c : A, a*b-c^2 ∈ B^2 := by
  obtain ⟨u,hu⟩ := hx
  let z := pick (B:=B) (↑(u⁻¹))
  have hh : Ideal.Quotient.mk B (x*z)=1 := by
    rw [map_mul,←hu,show Ideal.Quotient.mk B z=↑(u⁻¹) from mk_pick _,Units.mul_inv]
  have hz := mod_square_one hB hh
  let p := Ideal.Quotient.mk (B^2)
  refine ⟨b*y*z,Ideal.Quotient.eq.mp ?_⟩
  calc
    p (a*b) = p (a*b) * p (x*z)^2 := by rw [show p (x*z)^2=1 from hz,mul_one]
    _ = p (a*x^2)*p b*p z^2 := by simp only [map_mul,map_pow]; ring
    _ = p ((b*y*z)^2) := by
      rw [show p (a*x^2)=p (b*y^2) from he]
      simp only [map_mul,map_pow]
      ring

end G5.AstraOnePlace
#print axioms G5.AstraOnePlace.residue_bound
#print axioms G5.AstraOnePlace.mod_product_square

