import ReciprocalSums.TraceDivisibility.Total

/-! An arbitrary nonbranch Kummer class over the *chosen* imaginary
quadratic companion forces positive rank over the ground field. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceDivisibility
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer ReciprocalSums.Diophantine.Cover ReciprocalSums.IntegerRepresentation
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

lemma odd_mod_two {k : Type*} [Field k] [CharZero k] [DecidableEq k]
    {m : k} (P : Points m) {d : ℕ} (hd : Odd d) :
    (P : ModTwo m) = ((d • P : Points m) : ModTwo m) := by
  apply QuotientAddGroup.eq.mpr
  obtain ⟨u,hu⟩ := hd
  refine ⟨u • P,?_⟩
  change (2:ℕ) • (u • P) = -P + d • P
  rw [hu,add_smul,one_smul,mul_smul]
  abel

theorem relative_rank (s : Sample K ε m) (h : ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (hd : Cuts (-(p:ℚ)) χ) {x y : cutField χ} (hx : x≠0) (hy : y≠0)
    (hc : Cover (fieldParam χ m) x y) (hb : ¬ Branch (fieldParam χ m) x y) :
    RankHere m := by
  obtain ⟨T,hT⟩ := (over_cover s h hd hx hy).mp hc
  obtain ⟨h₀,h₁,-,hs,ht,-,-,-,-,-,-,-,-,he,-⟩ := s.gates
  obtain ⟨hn,hl,-⟩ := geom_values s hd hP.out
  have hnt : ¬IsOfFinAddOrder T := by
    intro htor
    obtain ⟨k,hk,hkT⟩ := htor.exists_nsmul_eq_zero
    obtain ⟨j,d,hodd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk.ne'
    rw [mul_smul] at hkT
    have ht2 := primary_two h₀.ne' h₁.ne hs ht hkT
    have hT2 : (2:ℕ) • (d • extend χ m T)=0 := by
      rw [←map_nsmul,←map_nsmul,ht2,map_zero]
    exact hb (branch_of_two _ hT2 (represents_of_mod hn hl (odd_mod_two _ hodd) hT))
  unfold RankHere
  rw [he.mpr ⟨T,hnt⟩]
  exact Nat.zero_lt_one

end ReciprocalSums.TraceDivisibility
