import ReciprocalSums.Diophantine.Choice
import ReciprocalSums.PrimeEstimates.PrimeCRT

/-! One joint natural congruence class, including all prescribed old signs.
    The local congruences below work for every representative of the class. -/

namespace ReciprocalSums.Diophantine.Residue
open ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Signs ReciprocalSums.Diophantine.Choice ReciprocalSums.Diophantine.Probe ReciprocalSums.Diophantine.FiveTerm
open scoped NumberTheorySymbols Function
variable {K R p q Y M d Q N u v e : ℕ}

/-- Uniform gluing with the coarse modulus N³. The support is unchanged. -/
theorem glue (hn : N≠0) (P : ℕ → ℕ → Prop)
    (h : ∀ r : ℕ, r.Prime → r∣N → ∃ a : ℕ, ∀ x : ℕ, x ≡ a [MOD r^3] → P r x) :
    ∃ a : ℕ, ∀ x : ℕ, x ≡ a [MOD N^3] → ∀ r : ℕ, r.Prime → r∣N → P r x := by
  classical
  have hl (r : ℕ) (hr : r ∈ N.primeFactors) :
      ∃ a, ∀ x : ℕ, x ≡ a [MOD r^3] → P r x :=
    h r (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1
  choose a ha using hl
  let b (r : ℕ) := if hr : r ∈ N.primeFactors then a r hr else 0
  have nz (r : ℕ) (hr : r ∈ N.primeFactors) : r^3≠0 :=
    pow_ne_zero _ (Nat.mem_primeFactors.mp hr).1.ne_zero
  have cp : Set.Pairwise (↑N.primeFactors : Set ℕ) (Nat.Coprime on (fun r : ℕ => r^3)) := by
    intro i hi j hj he
    exact ((Nat.coprime_primes (Nat.mem_primeFactors.mp hi).1
      (Nat.mem_primeFactors.mp hj).1).mpr he).pow 3 3
  obtain ⟨a₀,ha₀⟩ := Nat.chineseRemainderOfFinset b (fun r : ℕ => r^3) N.primeFactors nz cp
  refine ⟨a₀,?_⟩
  intro x hx r hr hd
  have hm := Nat.mem_primeFactors.mpr ⟨hr,hd,hn⟩
  apply ha r hm x
  exact (hx.of_dvd (pow_dvd_pow_of_dvd hd 3)).trans (by simpa only [b,dite_eq_left hm] using ha₀ r hm)

theorem unit_cancel (hc : u.Coprime N) (hn : N≠0) (v : ℕ) :
    ∃ a : ℕ, u*a ≡ v [MOD N] := by
  let _ : NeZero N := ⟨hn⟩
  obtain ⟨w,hw⟩ := (ZMod.isUnit_iff_coprime u N).mpr hc
  refine ⟨((↑(w⁻¹):ZMod N)*v).val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,← hw,
      ← mul_assoc,Units.mul_inv,one_mul]

theorem reduce_cube (h : u ≡ v [MOD p^3]) : (u:ZMod p)=v := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  exact h.of_dvd (dvd_pow_self _ (by decide : 3≠0))

theorem unit_of_cube (h : u ≡ v [MOD p^3]) (hv : ¬p∣v) : ¬p∣u :=
  fun he => hv ((h.dvd_iff (dvd_pow_self _ (by decide : 3≠0))).mp he)

structure YData (K R M d N Y p : ℕ) : Prop where
  cop : N.Coprime Y
  y8 : Y%8=5
  yM : J(Y | M)=1
  yH : J(Y | R*(K-1))= -1
  only : ∀ u : ℕ, u.Prime → u∣N → u≠2 → u≠p → Y ≡ 1 [MOD u^3]

theorem y_class (s : Shift K R q p) (hn : N≠0) (he : 2∣N)
    (hm0 : M≠0) (hMK : M∣K) (hm : M∣d) (hh : R*(K-1)∣d)
    (hd : d∣N) (ho : ¬2∣d) :
    ∃ y : ℕ, ∀ Y : ℕ, Y ≡ y [MOD N^3] → YData K R M d N Y p := by
  let _ : Fact p.Prime := ⟨s.pp⟩
  have hpd := dvd_trans s.pd hh
  have hp2 : p≠2 := fun h => ho (h ▸ hpd)
  obtain ⟨b,hb,hbj⟩ := prime_unit_residue p hp2 (-1) (.inr rfl)
  let a (u : ℕ) := if u=2 then 5 else if u=p then b else 1
  obtain ⟨y,hy⟩ := glue hn (fun u t => t ≡ a u [MOD u^3])
    (fun u _ _ => ⟨a u,fun _ h => h⟩)
  refine ⟨y,?_⟩
  intro Y hyg
  have hpu : Y ≡ b [MOD p^3] := by simpa [a,hp2] using hy Y hyg p s.pp (dvd_trans hpd hd)
  have hpy : J(Y | p)= -1 := by
    rw [← hbj]
    apply jcongr s.pp
    push_cast
    exact reduce_cube hpu
  have h1 (u : ℕ) (hu : u.Prime) (hud : u∣N) (hu2 : u≠2) (hup : u≠p) :
      Y ≡ 1 [MOD u^3] := by simpa [a,hu2,hup] using hy Y hyg u hu hud
  have hj := s.symbols hm0 hMK hm hh hpy (fun u hu hud hup => by
    have hu2 : u≠2 := fun h => ho (h ▸ hud)
    simpa using reduce_cube (h1 u hu (dvd_trans hud hd) hu2 hup))
  have h5 : Y ≡ 5 [MOD 2^3] := by simpa [a] using hy Y hyg 2 Nat.prime_two he
  refine ⟨Nat.coprime_of_dvd ?_,h5,hj.1,hj.2,h1⟩
  intro u hu hud
  by_cases hu2 : u=2
  · subst u
    exact unit_of_cube h5 (by decide)
  by_cases hup : u=p
  · subst u
    exact unit_of_cube hpu (s.pp.coprime_iff_not_dvd.mp hb.symm)
  exact unit_of_cube (h1 u hu hud hu2 hup) hu.not_dvd_one


/-- Multiplication by a fixed unit and reduction to p² are compatible
with the same cubic modulus used to prepare y. -/
theorem scaled_cell (hp : p.Prime) (h : ¬p∣u) (v : ℕ) :
    ∃ a : ℕ, ∀ X : ℕ, X ≡ a [MOD p^3] → u*X ≡ v [MOD p^2] := by
  obtain ⟨a,ha⟩ := unit_cancel ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right 2)
    (pow_ne_zero _ hp.ne_zero) v
  exact ⟨a,fun X hx => ((hx.of_dvd (Nat.pow_dvd_pow p (by decide : 2≤3))).mul_left u).trans ha⟩

end ReciprocalSums.Diophantine.Residue
