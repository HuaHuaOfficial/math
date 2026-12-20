import ReciprocalSums.TraceDivisibility.Growth

/-! On the entire dyadic family, a torsion point killed by an odd
integer would have a strictly increasing doubling orbit of finite
cardinality. This does not assume any bound on the order. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

open WeierstrassCurve

lemma double_ne {G : Type*} [AddCommGroup G] {d : ℕ} (hd : Odd d)
    {P : G} (ht : d • P=0) (hp : P≠0) : (2:ℕ) • P≠0 := by
  intro hh
  obtain ⟨k,hk⟩ := hd
  rw [hk,add_smul,one_smul,mul_smul,smul_comm (2:ℕ) k,hh,smul_zero,zero_add] at ht
  exact hp ht

lemma mag_lt_double {m : ℚ_[2]} (hm : ‖1-m‖=(1:ℝ)/16)
    (hn : m≠0) (hl : m≠1) {d : ℕ} (hd : Odd d)
    (P : Points m) (ht : d • P=0) (hp : P≠0) :
    magnitude P < magnitude ((2:ℕ) • P) := by
  have hne := double_ne hd ht hp
  have hc : P ∈ doubled m := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    rw [odd_mod_two P hd,ht]
    rfl
  have hk := (doubled_iff hn hl P).mp hc
  cases P with
  | zero => exact (hp rfl).elim
  | some x y hxy =>
    have hy : y ≠ (E m).negY x y := by
      intro hh
      apply hne
      rw [two_nsmul,Affine.Point.add_self_of_Y_eq hh]
    have hy' : y≠0 := by
      intro hh
      exact hy (by rw [neg_y,hh,neg_zero])
    have hx : x*(x-1)*(x-m)≠0 := by
      rw [←equation.mp hxy.1]
      exact pow_ne_zero _ hy'
    have hh := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hx).1
    simp only [pair_some,adjusted,ite_eq_right hh.1,ite_eq_right hh.2] at hk
    rw [two_nsmul,Affine.Point.add_self_of_Y_ne hy,magnitude,magnitude,
      affine_formula hxy.1 hy]
    exact dyadic_growth hm hx hk.1 hk.2

lemma dyadic_no_odd {m : ℚ_[2]} (hm : ‖1-m‖=(1:ℝ)/16)
    (hn : m≠0) (hl : m≠1) {d : ℕ} (hd : Odd d)
    (P : Points m) (ht : d • P=0) : P=0 := by
  by_contra hp
  let V : ℕ → Points m := fun n => (2:ℕ)^n • P
  have van (n : ℕ) : d • V n=0 := by
    dsimp [V]
    rw [smul_comm,ht,smul_zero]
  have dbl (n : ℕ) : V (n+1)=(2:ℕ) • V n := by
    dsimp [V]
    rw [pow_succ',mul_smul]
  have ne (n : ℕ) : V n≠0 := by
    induction n with
    | zero => simpa [V] using hp
    | succ n ih => rw [dbl]; exact double_ne hd (van n) ih
  have mono : StrictMono (fun n => magnitude (V n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [dbl]
    exact mag_lt_double hm hn hl hd _ (van n) (ne n)
  have hd0 : 0<d := by obtain ⟨z,hz⟩ := hd;omega
  let r : ℕ → Fin d := fun n => ⟨(2:ℕ)^n%d, Nat.mod_lt _ hd0⟩
  have red (n : ℕ) : V n=(r n).val • P := by
    unfold V
    conv_lhs => rw [←Nat.mod_add_div ((2:ℕ)^n) d]
    rw [add_smul,mul_smul,smul_comm d,ht,smul_zero,add_zero]
  have inj : Function.Injective r := by
    intro n k h
    exact mono.injective (by rw [red n,red k,h])
  have hfin := Fintype.card_le_of_injective (fun i : Fin (d+1) => r i.val)
    (inj.comp Fin.val_injective)
  simpa using hfin

end ReciprocalSums.TraceDivisibility
