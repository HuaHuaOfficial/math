import DotsProductDescent

/-! CP227. A finite-group substitute for a full endomorphism
calculation: if H[2] has four points and H[4] at most eight, then
H[r] has size ≤ 2r when r or the cofactor of r is a power of two.
No assumption on cyclicity of odd-primary subgroups is made. -/
noncomputable section
namespace DotsCurve.Inert
open scoped Classical
open AddSubgroup

variable {H : Type*} [AddCommGroup H]

def tors (H : Type*) [AddCommGroup H] (r : ℕ) : AddSubgroup H :=
  (nsmulAddMonoidHom r).ker

theorem in_tors {x : H} {r : ℕ} : x ∈ tors H r ↔ r • x=0 := Iff.rfl

def highest (H : Type*) [AddCommGroup H] (r : ℕ) : tors H (2*r) →+ H :=
  (nsmulAddMonoidHom r).comp (tors H (2*r)).subtype

theorem growth (H : Type*) [AddCommGroup H] (r : ℕ) :
    Nat.card (tors H (2*r))=Nat.card (highest H r).range*Nat.card (tors H r) := by
  let e : (highest H r).ker ≃ tors H r :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,by
        rw [in_tors,mul_smul,in_tors.mp x.property,smul_zero]⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [←Nat.card_congr e,←index_ker,index_mul_card]

theorem highest_le (H : Type*) [AddCommGroup H] (r : ℕ) :
    (highest H r).range ≤ tors H 2 := by
  rintro _ ⟨x,rfl⟩
  change (2:ℕ) • r • x.val=0
  rw [←mul_smul]
  exact x.property

theorem highest_even_le (H : Type*) [AddCommGroup H] (r : ℕ) (hr : Even r) :
    (highest H r).range ≤ (highest H 2).range := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨b,hb⟩ := hr.two_dvd
  refine ⟨⟨b • x.val,?_⟩,show (2:ℕ) • b • x.val=r • x.val by rw [←mul_smul,←hb]⟩
  rw [in_tors,←mul_smul,mul_assoc,←hb]
  exact x.property

structure Thin (H : Type*) [AddCommGroup H] : Prop where
  two : Nat.card (tors H 2)=4
  four : Nat.card (tors H 4)≤8

variable [Finite H]

theorem Thin.double (h : Thin H) (r : ℕ) (he : Even r) :
    Nat.card (tors H (2*r))≤2*Nat.card (tors H r) := by
  have ht : Nat.card (highest H 2).range ≤ 2 := by
    have h₀ := growth H 2
    change Nat.card (tors H 4)=Nat.card (highest H 2).range*Nat.card (tors H 2) at h₀
    rw [h.two] at h₀
    have h₁ := h.four
    omega
  rw [growth]
  exact Nat.mul_le_mul_right _ ((card_le_of_le (highest_even_le H r he)).trans ht)

theorem Thin.dyadic (h : Thin H) (a : ℕ) : Nat.card (tors H (2^a)) ≤ 2*2^a := by
  induction a with
  | zero =>
    have hs : Subsingleton (tors H 1) := by
      constructor
      intro x y
      apply Subtype.ext
      exact (one_smul ℕ x.val).symm.trans ((in_tors.mp x.property).trans
        ((in_tors.mp y.property).symm.trans (one_smul ℕ y.val)))
    rw [pow_zero,Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩]
    decide
  | succ a ih =>
    rw [pow_succ']
    by_cases ha : a=0
    · subst a
      simp only [pow_zero,mul_one,h.two]
      decide
    · exact (h.double _ (even_two.pow_of_ne_zero ha)).trans
        (Nat.mul_le_mul_left 2 ih)

theorem odd_card (H : Type*) [AddCommGroup H] [Finite H] {r : ℕ} (hr : Odd r) :
    Odd (Nat.card (tors H r)) := by
  by_contra he
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' 2
    (Nat.not_odd_iff_even.mp he).two_dvd
  have hd : addOrderOf x ∣ r := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Subtype.ext
    exact x.property
  exact (Nat.not_even_iff_odd.mpr hr) (even_iff_two_dvd.mpr (hx ▸ hd))

theorem odd_bound {r a : ℕ} (hr : Odd r) (hsize : Nat.card H=2^a*r) :
    Nat.card (tors H r) ≤ r := by
  have h := card_addSubgroup_dvd_card (tors H r)
  rw [hsize] at h
  exact Nat.le_of_dvd (by obtain ⟨b,hb⟩ := hr;omega)
    (((Nat.coprime_two_right.mpr (odd_card H hr)).pow_right a).dvd_of_dvd_mul_left h)

theorem Thin.cofactor (h : Thin H) (r a : ℕ) (hsize : Nat.card H=2^a*r) :
    Nat.card (tors H r) ≤ 2*r := by
  induction r using Nat.strong_induction_on generalizing a with
  | ind r ih =>
    rcases Nat.even_or_odd r with he|ho
    · have hp : 0<r := Nat.pos_of_ne_zero (by
        intro hz
        have h0 : 0<Nat.card H := Nat.card_pos
        rw [hsize,hz,mul_zero] at h0
        exact lt_irrefl _ h0)
      obtain ⟨b,rfl⟩ := he.two_dvd
      have hb : Nat.card H=2^(a+1)*b := by rw [hsize,pow_succ,mul_assoc]
      rcases Nat.even_or_odd b with he'|ho'
      · exact (h.double b he').trans (Nat.mul_le_mul_left 2 (ih b (by omega) _ hb))
      · rw [growth,←mul_assoc]
        exact Nat.mul_le_mul
          ((card_le_of_le (highest_le H b)).trans h.two.le) (odd_bound ho' hb)
    · exact (odd_bound ho hsize).trans (by omega)

end DotsCurve.Inert
#print axioms DotsCurve.Inert.Thin.dyadic
#print axioms DotsCurve.Inert.Thin.cofactor