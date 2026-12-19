import ReciprocalSums.Diophantine.ThinTorsion

/-! Kernel of the scaled cardinality operation, with a
uniform multiplier 4. H is one of the two signs at an inert prime. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Inert
open scoped Classical
open AddSubgroup
variable {H : Type*} [AddCommGroup H] [Finite H] {a r : ℕ}

theorem Thin.small (h : Thin H) (hsize : Nat.card H=2^a*r) :
    ((nsmulAddMonoidHom (α:=H) (2^a)).range).relIndex (tors H r) ≤ 4 := by
  let d := nsmulAddMonoidHom (α:=H) (2^a)
  have he : d.range ≤ tors H r := by
    rintro _ ⟨x,rfl⟩
    change r • (2^a:ℕ) • x=0
    rw [←mul_smul,mul_comm,←hsize]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)
  have hr := relIndex_mul_card d.range (tors H r)
  rw [inf_eq_left.mpr he] at hr
  have hd : Nat.card d.range*Nat.card (tors H (2^a))=Nat.card H := by
    change Nat.card d.range*Nat.card d.ker=_
    rw [←index_ker,index_mul_card]
  apply le_of_mul_le_mul_right _ (Nat.card_pos (α:=H))
  calc
    d.range.relIndex (tors H r)*Nat.card H =
        Nat.card (tors H r)*Nat.card (tors H (2^a)) := by rw [←hd,←mul_assoc,hr]
    _ ≤ 2*r*(2*2^a) := Nat.mul_le_mul (h.cofactor _ _ hsize) (h.dyadic a)
    _ = 4*Nat.card H := by rw [hsize];ring

theorem Thin.divide (h : Thin H) (hsize : Nat.card H=2^a*r)
    {X : H} (hX : r • X=0) : ∃ Y : H, (2^a:ℕ) • Y=(4:ℕ) • X := by
  let d := nsmulAddMonoidHom (α:=H) (2^a)
  let K := d.range.addSubgroupOf (tors H r)
  let x : tors H r := ⟨X,hX⟩
  let y := (x : (tors H r) ⧸ K)
  have hc : Nat.card ((tors H r) ⧸ K) ≤ 4 := by
    rw [←index_eq_card]
    exact h.small hsize
  have hd : (2^a:ℕ) • y=0 := by
    unfold y
    rw [←QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff]
    exact ⟨X,rfl⟩
  have ho := (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard y)).trans hc
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd)
  have he : (4:ℕ) • y=0 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [hk] at ho ⊢
    have ht : k ≤ 2 := by
      by_contra! hn
      have hh := Nat.pow_le_pow_right (by decide : 0<2) hn
      omega
    exact Nat.pow_dvd_pow 2 ht
  unfold y at he
  rw [←QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff] at he
  exact he

end ReciprocalSums.EllipticCurves.Inert
