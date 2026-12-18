import ReceiverEisReindex

/-! A coherent table of *all* finite dyadic values, including
imprimitive indices. Doubling lowers the conductor, while adding
the unique order-two shift inverts each value. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical nonZeroDivisors
open _root_.DotsCurve.Center.Receiver.CM.Dyadic AstraQuadraticOrder
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Fintype (ClassGroup A)] {p N : ℕ} {π : A →+* ZMod N} {f : Form p N}
    (S : DyadicAt p π) (o : Oriented A f) (I : Ideal A)

def oddValue : ℕ → ℤ_[2] → ℂ
  | 0, _ => first S o I
  | n+1, x => E o S.e I n x

def table : ℕ → ℤ_[2] → ℂ
  | 0, _ => S.eis o (I*dyadic S.ω)
  | n+1, x => if h : (2:ℤ_[2]) ∣ x then table n h.choose else oddValue S o I n x

theorem twice (n : ℕ) (x : ℤ_[2]) :
    table S o I (n+1) (2*x) = table S o I n x := by
  rw [table,dite_eq_left (dvd_mul_right _ _)]
  exact congrArg _ (mul_left_cancel₀ (by norm_num : (2:ℤ_[2])≠0)
    (dvd_mul_right (2:ℤ_[2]) x).choose_spec.symm)

theorem oddValue_at {x : ℤ_[2]} (hx : IsUnit x) (n : ℕ) :
    table S o I (n+1) x = oddValue S o I n x := by
  rw [table,dite_eq_right]
  intro h
  exact one_ne_zero ((red_one hx).symm.trans ((red_zero 1 _).mpr (by simpa using h)))

theorem zero_at (n : ℕ) : table S o I n 0 = S.eis o (I*dyadic S.ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih,← twice S o I n 0,mul_zero]

theorem even_or_unit (x : ℤ_[2]) : (2:ℤ_[2])∣ x ∨ IsUnit x := by
  rcases (by decide : ∀ z : ZMod 2, z=0 ∨ z=1) (red 1 x) with h|h
  · exact .inl (by simpa using (red_zero 1 x).mp h)
  exact .inr (unit_at_top (n:=1) le_rfl (h.symm ▸ isUnit_one))

theorem even_iff' {x y : ℤ_[2]} (h : red 1 x = red 1 y) :
    (2:ℤ_[2]) ∣ x ↔ (2:ℤ_[2]) ∣ y := by
  simpa using (show (2:ℤ_[2])^1∣x ↔ (2:ℤ_[2])^1∣y by rw [← red_zero,← red_zero,h])

theorem by_residue (n : ℕ) {x y : ℤ_[2]} (h : red n x = red n y) :
    table S o I n x = table S o I n y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have h₁ : red 1 x=red 1 y := by
      let r := ZMod.castHom (pow_dvd_pow 2 (show 1≤n+1 by omega)) (ZMod (2^1))
      exact (red_compat (show 1≤n+1 by omega) x).symm.trans
        ((congrArg r h).trans (red_compat (show 1≤n+1 by omega) y))
    rcases even_or_unit x with he|hu
    · obtain ⟨a,rfl⟩ := he
      obtain ⟨b,rfl⟩ := (even_iff' h₁).mp (dvd_mul_right _ _)
      rw [twice,twice]
      apply ih
      rw [← sub_eq_zero,← map_sub,red_zero,pow_succ',← mul_sub,
        mul_dvd_mul_iff_left (by norm_num : (2:ℤ_[2])≠0)] at h
      rwa [← sub_eq_zero,← map_sub,red_zero]
    have hv := unit_at_top (n:=1) (x:=y) le_rfl (h₁ ▸ hu.map (red 1))
    rw [oddValue_at S o I hu,oddValue_at S o I hv]
    cases n with
    | zero => rfl
    | succ n =>
      change E o S.e I n x = E o S.e I n y
      unfold E V D
      rw [H_eq o S.e I h le_rfl,H_eq o S.e I h (show n≤n+2 by omega),
        H_eq o S.e I h (show n+1≤n+2 by omega)]

def finite (n : ℕ) (j : ZMod (2^n)) := table S o I n (red_onto n j).choose

theorem finite_red (n : ℕ) (x : ℤ_[2]) :
    finite S o I n (red n x) = table S o I n x :=
  by_residue S o I n (red_onto n (red n x)).choose_spec

theorem primitive (n : ℕ) (u : U n) :
    finite S o I (n+2) u = etaF o S.e I u := by
  obtain ⟨x,rfl⟩ := redU_onto (show 1≤n+2 by omega) u
  change finite S o I (n+2) (red (n+2) x) = _
  rw [finite_red,oddValue_at S o I x.isUnit,etaF_red];rfl

variable [Ring.HasFiniteQuotients A] [Fact p.Prime]

theorem table_pair (hd : 2∣N) (hm : p%8=7) (J : (Ideal A)⁰) (hi : Clean J.val 2)
    (n : ℕ) (x : ℤ_[2]) :
    table S o J.val (n+1) x * table S o J.val (n+1) (x+2^n) = 1 := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    rcases even_or_unit x with he|hu
    · obtain ⟨u,rfl⟩ := he
      rw [twice,oddValue_at S o J.val (odd_unit
        (show (2:ℤ_[2]) ∣ 2*u+1-1 by simpa using dvd_mul_right (2:ℤ_[2]) u))]
      exact (mul_comm _ _).trans (first_norm S o hd hm J hi)
    have he : (2:ℤ_[2])∣x+1 := by
      obtain ⟨y,hy⟩ := unit_odd hu
      exact ⟨y+1,by linear_combination hy⟩
    obtain ⟨y,hy⟩ := he
    rw [hy,twice,oddValue_at S o J.val hu]
    exact first_norm S o hd hm J hi
  | succ n ih =>
    rcases even_or_unit x with he|hu
    · obtain ⟨y,rfl⟩ := he
      rw [pow_succ',← mul_add,twice,twice]
      exact ih y
    rw [oddValue_at S o J.val hu,oddValue_at S o J.val (shift_unit hu n)]
    exact norm o S.e hd J hi hu n

theorem finite_pair (hd : 2∣N) (hm : p%8=7) (J : (Ideal A)⁰) (hi : Clean J.val 2)
    (n : ℕ) (j : ZMod (2^(n+1))) :
    finite S o J.val (n+1) j * finite S o J.val (n+1) (j+2^n) = 1 := by
  obtain ⟨x,rfl⟩ := red_onto (n+1) j
  have h := table_pair S o hd hm J hi n x
  rwa [← finite_red,← finite_red S o J.val _ (x+_),map_add,map_pow,map_ofNat] at h

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.by_residue
#print axioms DotsCurve.Center.Receiver.CM.Tate.primitive
#print axioms DotsCurve.Center.Receiver.CM.Tate.finite_pair