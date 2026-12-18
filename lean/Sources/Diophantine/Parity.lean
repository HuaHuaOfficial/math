import DotsCover
import DotsOdd
import DotsTwo

/-! Rational squareclass arithmetic and genuine local tests for the split
descent. Every occurrence of a completion in the tests is an actual ℚ_[p]. -/

namespace DotsParity
open scoped NumberTheorySymbols
open DotsCover

variable {p d n : ℕ} {a b m : ℚ}

def E (p : ℕ) (x : ℚ) : Prop := Even (padicValRat p x)

theorem E.neg (p : ℕ) (x : ℚ) : E p (-x) ↔ E p x := by
  simp [E,padicValRat.neg]

theorem E.one (p : ℕ) : E p 1 := by simp [E]

theorem E.square (hp : p.Prime) (hs : IsSquare a) : E p a :=
  (Rat.isSquare_iff_even_factorization.mp hs).2 p hp

theorem E.mul_iff (hp : p.Prime) (ha : a≠0) (hb : b≠0) :
    E p (a*b) ↔ (E p a ↔ E p b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [E,Int.even_iff,padicValRat.mul ha hb]
  omega

theorem E.div_iff (hp : p.Prime) (ha : a≠0) (hb : b≠0) :
    E p (a/b) ↔ (E p a ↔ E p b) := by
  let _ : Fact p.Prime := ⟨hp⟩
  simp only [E,Int.even_iff,padicValRat.div ha hb]
  omega

theorem E.squarefree (hp : p.Prime) (hd : Squarefree d) : E p d ↔ ¬p ∣ d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : padicValRat p d = (d.factorization p:ℤ) := by
    rw [Nat.factorization_def _ hp,← Padic.valuation_natCast]
    simp
  unfold E
  rw [he]
  by_cases h : p ∣ d
  · simp [Nat.factorization_eq_one_of_squarefree hd hp h,h]
  · simp [Nat.factorization_eq_zero_of_not_dvd h,h]

theorem E.of_free (hp : p.Prime) (h : ¬p ∣ n) : E p n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : padicValRat p n = (n.factorization p:ℤ) := by
    rw [Nat.factorization_def _ hp,← Padic.valuation_natCast]
    simp
  simp [E,he,Nat.factorization_eq_zero_of_not_dvd h]

theorem E.prime (hp : p.Prime) (hd : d.Prime) : E p d ↔ p ≠ d := by
  rw [E.squarefree hp hd.squarefree,Nat.prime_dvd_prime_iff_eq hp hd]

theorem E.of_ratio (hp : p.Prime) (ha : a≠0) (hb : b≠0)
    (h : IsSquare (a/b)) : E p a ↔ E p b :=
  (E.div_iff hp ha hb).mp (E.square hp h)

/-- The squarefree positive representative of a positive rational, including
a formula identifying its prime divisors with the valuation support. -/
theorem positive_rep (ha : 0<a) : ∃ d : ℕ, 0<d ∧ Squarefree d ∧
    IsSquare (a/d) ∧ ∀ p : ℕ, p.Prime → (p∣d ↔ ¬E p a) := by
  have an := Rat.num_pos.mpr ha
  have ad := a.den_pos
  have hpos : 0<a.num.toNat*a.den := Nat.mul_pos (by omega) ad
  obtain ⟨d,r,hd,hr,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hpos
  have e : (r:ℚ)^2*d=(a.num:ℚ)*a.den := by
    have hj := congrArg (fun n : ℕ => (n:ℚ)) he
    push_cast at hj
    rwa [show (a.num.toNat:ℚ)=(a.num:ℚ) by exact_mod_cast Int.toNat_of_nonneg an.le] at hj
  have d0 : (d:ℚ)≠0 := by positivity
  have den : (a.den:ℚ)≠0 := by positivity
  have hsq : IsSquare (a/d) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨(r:ℚ)/a.den,?_⟩
    conv => lhs;rw [← Rat.num_div_den a]
    field_simp
    linear_combination -e
  refine ⟨d,hd,hs,hsq,fun p hp => ?_⟩
  rw [E.of_ratio hp ha.ne' d0 hsq,E.squarefree hp hs,not_not]

theorem signed_rep (ha : a≠0) : ∃ z : ℤ, z≠0 ∧ Squarefree z.natAbs ∧
    IsSquare (a/z) ∧ ∀ p : ℕ, p.Prime → ((p:ℤ)∣z ↔ ¬E p a) := by
  obtain ⟨d,hd,hs,hq,he⟩ := positive_rep (abs_pos.mpr ha)
  rcases lt_or_gt_of_ne ha with h|h
  · rw [abs_of_neg h] at hq he
    refine ⟨-(d:ℤ),by omega,by simpa using hs,by simpa [div_neg,neg_div] using hq,fun p hp => ?_⟩
    rw [dvd_neg,Int.natCast_dvd_natCast]
    simpa [E.neg] using he p hp
  · rw [abs_of_pos h] at hq he
    refine ⟨d,by omega,by simpa using hs,by simpa using hq,fun p hp => ?_⟩
    exact_mod_cast he p hp

def Sq (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop := IsSquare (x:ℚ_[p])

section Local
variable [hp : Fact p.Prime]

theorem Sq.of_rat (p : ℕ) [Fact p.Prime] (hs : IsSquare a) : Sq p a :=
  IsSquare.map (Rat.castHom ℚ_[p]) hs

theorem Sq.one (p : ℕ) [Fact p.Prime] : Sq p 1 := Sq.of_rat p IsSquare.one

theorem Sq.mul (ha : Sq p a) (hb : Sq p b) : Sq p (a*b) := by
  unfold Sq at *
  rw [Rat.cast_mul]
  exact ha.mul hb

theorem Sq.div (ha : Sq p a) (hb : Sq p b) : Sq p (a/b) := by
  unfold Sq at *
  rw [Rat.cast_div]
  exact ha.div hb

theorem Sq.even (h : Sq p a) : E p a := by
  unfold E
  rw [← Padic.valuation_ratCast]
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp h
  rw [ht,Padic.valuation_pow]
  exact ⟨t.valuation,by simp [two_mul]⟩

theorem Sq.of_ratio (hb : b≠0) (h : Sq p (a/b)) (hv : Sq p b) : Sq p a := by
  simpa only [div_mul_cancel₀ _ hb] using h.mul hv

theorem Sq.cancel (hb : b≠0) (h : Sq p (a*b)) (hv : Sq p b) : Sq p a := by
  simpa only [mul_div_cancel_right₀ _ hb] using h.div hv

theorem Sq.mod_zero (x : ℤ_[p]) :
    PadicInt.toZMod x=0 ↔ ‖x‖<1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,← PadicInt.norm_lt_one_iff_dvd]

theorem Sq.mod_unit (x : ℤ_[p]) :
    PadicInt.toZMod x≠0 ↔ ‖x‖=1 := by
  rw [Ne,Sq.mod_zero,not_lt]
  exact ⟨fun h => le_antisymm (PadicInt.norm_le_one x) h,fun h => h.ge⟩

theorem Sq.of_residue (hodd : p≠2) {x : ℤ_[p]} (hx : PadicInt.toZMod x≠0)
    (hsq : IsSquare (PadicInt.toZMod x)) : IsSquare (x:ℚ_[p]) := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  let u : ℤ_[p] := r.val
  have hu : PadicInt.toZMod (u^2)=PadicInt.toZMod x := by
    unfold u
    rw [map_pow,map_natCast,ZMod.natCast_zmod_val,hr]
  have hbd : ‖x-u^2‖<1 := (Sq.mod_zero _).mp (by rw [map_sub,hu,sub_self])
  have hu' : ‖u^2‖=1 := (Sq.mod_unit _).mp (hu ▸ hx)
  rw [PadicInt.norm_def,PadicInt.coe_pow] at hu'
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_pow] at hbd
  have hne : (u:ℚ_[p])^2≠0 := norm_ne_zero_iff.mp (by rw [hu'];norm_num)
  have hs : IsSquare ((x:ℚ_[p])/(u:ℚ_[p])^2) := by
    apply FiveTermLocal.odd_square_ball hodd
    rw [div_sub_one hne,norm_div,hu',div_one]
    exact hbd
  simpa only [div_mul_cancel₀ _ hne] using hs.mul (IsSquare.sq (u:ℚ_[p]))

theorem Sq.padic_integer {z : ℤ} (h : Sq p z) : IsSquare (z:ℤ_[p]) := by
  unfold Sq at h
  rw [Rat.cast_intCast] at h
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp h
  have hn : ‖t‖≤1 := by
    have hu := PadicInt.norm_le_one (z:ℤ_[p])
    rw [PadicInt.norm_def,PadicInt.coe_intCast,ht,norm_pow] at hu
    nlinarith [norm_nonneg t]
  let u : ℤ_[p] := ⟨t,hn⟩
  have he : (z:ℤ_[p])=u^2 := by
    apply PadicInt.ext
    rw [PadicInt.coe_intCast,PadicInt.coe_pow]
    exact ht
  exact (isSquare_iff_exists_sq _).mpr ⟨_,he⟩

theorem Sq.int_residue {z : ℤ} (h : Sq p z) : IsSquare (z:ZMod p) := by
  simpa only [map_intCast] using (Sq.padic_integer h).map PadicInt.toZMod

theorem Sq.iff_jacobi {z : ℤ} (hodd : p≠2) (hunit : ¬(p:ℤ)∣z) :
    Sq p z ↔ J(z | p)=1 := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).not.mpr hunit
  rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym.eq_one_iff p hz]
  refine ⟨Sq.int_residue,fun h => ?_⟩
  unfold Sq
  rw [Rat.cast_intCast,← PadicInt.coe_intCast]
  exact Sq.of_residue hodd (by rwa [map_intCast]) (by rwa [map_intCast])

theorem Sq.iff_jacobi_nat (hodd : p≠2) (hunit : ¬p∣n) :
    Sq p n ↔ J(n | p)=1 := by
  simpa using Sq.iff_jacobi (z:=n) hodd (by exact_mod_cast hunit)

end Local


def Two (a : ℚ) : Prop := Sq 2 a ∨ Sq 2 (5*a)

theorem Two.even (ha : a≠0) (h : Two a) : E 2 a := by
  rcases h with h|h
  · exact h.even
  · have he := (E.mul_iff Nat.prime_two (by norm_num : (5:ℚ)≠0) ha).mp h.even
    exact he.mp (by simpa using E.of_free (n:=5) Nat.prime_two (by decide))

theorem Two.div (h : Two a) (hb : Sq 2 b) : Two (a/b) := by
  rcases h with h|h
  · exact .inl (h.div hb)
  · exact .inr (by rw [← mul_div_assoc];exact h.div hb)

theorem Two.mod_four (hd : Squarefree d) (h : Two d) : d % 4 = 1 := by
  have d0 : (d:ℚ)≠0 := by exact_mod_cast hd.ne_zero
  have ho : ¬2∣d := (E.squarefree Nat.prime_two hd).mp (h.even d0)
  have aux (n : ℕ) (hn : Sq 2 n) : IsSquare (n:ZMod 4) := by
    have h₁ : Sq 2 (n:ℤ) := by simpa using hn
    have h₂ := (Sq.padic_integer h₁).map (PadicInt.toZModPow 2)
    norm_num at h₂
    exact h₂
  have hsq : IsSquare (d:ZMod 4) := by
    rcases h with h|h
    · exact aux _ h
    · have ht := aux (5*d) (by simpa using h)
      rw [Nat.cast_mul,show ((5:ℕ):ZMod 4)=1 by decide,one_mul] at ht
      exact ht
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  have hc : r^2=0 ∨ r^2=1 := (show ∀ u : ZMod 4, u^2=0 ∨ u^2=1 by decide) r
  rcases hc with hc|hc
  · have hzero := (ZMod.natCast_eq_zero_iff d 4).mp (hr.trans hc)
    exact (ho (dvd_trans (by decide : 2∣4) hzero)).elim
  · rw [← ZMod.val_natCast,hr,hc]
    decide

theorem allD_two (h4 : padicValRat 2 (1-m)=4) (ha : a≠0) (h : AllD m a) : Two a := by
  let l : ℚ_[2] := 1-(m:ℚ_[2])
  have hl : l.valuation=4 := by
    rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at h4
    exact h4
  have ht := (FiveTermTwo.D_v4_iff (l:=l) (m:=m) (by unfold l;ring)
    hl (Rat.cast_ne_zero.mpr ha)).mp (h.2 2)
  rcases ht with ⟨t,ht⟩|⟨t,ht⟩
  · exact .inl ((isSquare_iff_exists_sq _).mpr ⟨t,ht.symm⟩)
  · right
    unfold Sq
    rw [Rat.cast_mul,← ht]
    refine (isSquare_iff_exists_sq _).mpr ⟨5*t,?_⟩
    norm_num
    ring

theorem allB_two (h4 : padicValRat 2 (1-m)=4) (hb : b≠0) :
    B (m:ℚ_[2]) (b:ℚ_[2]) ↔ E 2 b := by
  let l : ℚ_[2] := 1-(m:ℚ_[2])
  have hl : l.valuation=4 := by
    rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at h4
    exact h4
  have ht := FiveTermTwo.B_v4_iff (l:=l) (m:=m) (by unfold l;ring)
    hl (Rat.cast_ne_zero.mpr hb)
  rw [Padic.valuation_ratCast] at ht
  exact ⟨fun h => h.elim (fun hs => Sq.even (p:=2) (a:=b) hs) ht.mp,
    fun h => Or.inr (ht.mpr h)⟩

theorem allD_positive (hm : 0 < m) (ha : a≠0) (h : AllD m a) : 0<a := by
  have hv := (FiveTermLocal.real_D_iff (m:=(m:ℝ)) (by exact_mod_cast hm)
    (Rat.cast_ne_zero.mpr ha)).mp h.1
  exact_mod_cast hv


def Coset (p : ℕ) [Fact p.Prime] (c a : ℚ) : Prop := Sq p a ∨ Sq p (c/a)

theorem Sq.div_cancel {p : ℕ} [Fact p.Prime] (ha : a≠0)
    (hs : Sq p (a/b)) (ht : Sq p a) : Sq p b := by
  simpa only [div_div_cancel₀ ha] using ht.div hs

theorem Coset.div {p : ℕ} [Fact p.Prime] {c : ℚ} (hc : c≠0) (ha : a≠0) (hb : b≠0)
    (hs : Coset p c a) (ht : Coset p c b) : Coset p c (a/b) := by
  rcases hs with h|h <;> rcases ht with g|g
  · exact .inl (h.div g)
  · right
    rw [show c/(a/b)=c/b*b^2/a by field_simp]
    exact (g.mul (Sq.of_rat p (IsSquare.sq b))).div h
  · right
    rw [show c/(a/b)=c/a*b by field_simp]
    exact h.mul g
  · left
    rw [show a/b=(c/b)/(c/a) by field_simp]
    exact g.div h

theorem Coset.even_sq {p : ℕ} [hp : Fact p.Prime] {c : ℚ}
    (hc : c≠0) (ha : a≠0) (hv : ¬E p c) (h : Coset p c a) (he : E p a) : Sq p a := by
  exact h.resolve_right (fun h' => hv (((E.div_iff hp.out hc ha).mp h'.even).mpr he))

theorem Coset.odd_ratio {p : ℕ} [Fact p.Prime] {c : ℚ}
    (h : Coset p c a) (he : ¬E p a) : Sq p (c/a) :=
  h.resolve_left (fun h' => he h'.even)

/-- Outside the unrestricted and pole places: even valuation. At restricted
places: a square. At poles: one of two given square classes. -/
structure Test (S T U V : ℕ) (c a : ℚ) : Prop where
  support : ∀ p : ℕ, p.Prime → ¬p∣S → p≠U → p≠V → E p a
  square : ∀ p : ℕ, ∀ [Fact p.Prime], p∣T → Sq p a
  pole : ∀ p : ℕ, ∀ [Fact p.Prime], p=U ∨ p=V → Coset p c a

variable {S T U V : ℕ} {c : ℚ}

theorem Test.div (hc : c≠0) (ha : a≠0) (hb : b≠0)
    (h : Test S T U V c a) (g : Test S T U V c b) :
    Test S T U V c (a/b) where
  support := fun p hp hs hu hv => (E.div_iff hp ha hb).mpr
    (iff_of_true (h.support p hp hs hu hv) (g.support p hp hs hu hv))
  square := fun p _ ht => (h.square p ht).div (g.square p ht)
  pole := fun p _ ht => (h.pole p ht).div hc ha hb (g.pole p ht)

theorem Test.rational_square (c : ℚ) (hs : IsSquare a) :
    Test S T U V c a where
  support := fun _ hp _ _ _ => E.square hp hs
  square := fun p _ _ => Sq.of_rat p hs
  pole := fun p _ _ => Or.inl (Sq.of_rat p hs)

theorem Test.rescale (hc : c≠0) (ha : a≠0) (hb : b≠0)
    (hs : IsSquare (a/b)) (h : Test S T U V c a) : Test S T U V c b := by
  simpa only [div_div_cancel₀ ha] using
    h.div hc ha (div_ne_zero ha hb) (Test.rational_square c hs)

/-- Valuations only; the conclusions about points or square classes are
not fields of this structure. S,T may have many prime factors. -/
structure Places (S T U V : ℕ) (m : ℚ) : Prop where
  pos : 0 < m
  lt : m<1
  Sodd : ¬2∣S
  Todd : ¬2∣T
  Uodd : U≠2
  Vodd : V≠2
  two : padicValRat 2 (1-m)=4
  small : ∀ p : ℕ, ∀ [Fact p.Prime], p∣S → ‖1-(m:ℚ_[p])‖<1
  zero : ∀ p : ℕ, ∀ [Fact p.Prime], p∣T → padicValRat p m=1
  pole : ∀ p : ℕ, ∀ [Fact p.Prime], p=U ∨ p=V → padicValRat p m= -1
  good : ∀ p : ℕ, ∀ [Fact p.Prime], p≠2 → ¬p∣S → ¬p∣T → p≠U → p≠V →
    ‖1-(m:ℚ_[p])‖=1 ∧ ‖(m:ℚ_[p])‖=1

theorem Places.poleNorm (h : Places S T U V m) {p : ℕ} [hp : Fact p.Prime]
    (hv : p=U ∨ p=V) : 1<‖1-(m:ℚ_[p])‖ := by
  have he : (m:ℚ_[p]).valuation = -1 := by rw [Padic.valuation_ratCast];exact h.pole p hv
  have hm : (m:ℚ_[p])≠0 := Rat.cast_ne_zero.mpr h.pos.ne'
  have hn : 1<‖(m:ℚ_[p])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hm,he,neg_neg,zpow_one]
    exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_of_norm_add_lt_right (z1:=1-(m:ℚ_[p])) (z2:=m)
    (by rw [sub_add_cancel,norm_one];exact hn)]
  exact hn

theorem Places.poleOdd (h : Places S T U V m) (hv : p=U ∨ p=V) : p≠2 :=
  hv.elim (fun he => he.symm ▸ h.Uodd) (fun he => he.symm ▸ h.Vodd)

theorem Places.Sne (h : Places S T U V m) (hs : p∣S) : p≠2 :=
  fun he => h.Sodd (he ▸ hs)

theorem Places.Tne (h : Places S T U V m) (hs : p∣T) : p≠2 :=
  fun he => h.Todd (he ▸ hs)


theorem Places.D (h : Places S T U V m) (ha : a≠0) (hx : AllD m a) :
    0<a ∧ Two a ∧ Test T S U V m a := by
  have hv : Two a := allD_two h.two ha hx
  refine ⟨allD_positive h.pos ha hx,hv,?_,?_,?_⟩
  · intro p hp ht hu hw
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p=2
    · subst p;exact hv.even ha
    by_cases hs : p∣S
    · have hq := (FiveTermLocal.DRep_small_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
        (h.small p hs) (Rat.cast_ne_zero.mpr ha)).mp (hx.2 p)
      exact Sq.even (a:=a) (p:=p) hq
    obtain ⟨hl,hm⟩ := h.good p h2 hs ht hu hw
    have he := (FiveTermLocal.DRep_good_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
      hl hm (Rat.cast_ne_zero.mpr ha)).mp (hx.2 p)
    rwa [Padic.valuation_ratCast] at he
  · intro p hp hs
    exact (FiveTermLocal.DRep_small_iff (h.Sne hs) (by ring : 1-(m:ℚ_[p])+m=1)
      (h.small p hs) (Rat.cast_ne_zero.mpr ha)).mp (hx.2 p)
  · intro p hp ht
    have he : (m:ℚ_[p]).valuation= -1 := by rw [Padic.valuation_ratCast];exact h.pole p ht
    have hv' := (FiveTermLocal.DRep_pole_iff (h.poleOdd ht) he
      (Rat.cast_ne_zero.mpr ha)).mp (hx.2 p)
    simpa only [Coset,Sq,Rat.cast_div] using hv'

theorem Places.mu (h : Places S T U V m) : Test T S U V m m := by
  have hx : AllD m m := by
    constructor
    · exact ⟨1,0,one_ne_zero,by ring⟩
    · exact fun _ _ => ⟨1,0,one_ne_zero,by ring⟩
  exact (h.D h.pos.ne' hx).2.2

theorem Places.mu2 (h : Places S T U V m) : Sq 2 m := by
  have he : (1-(m:ℚ_[2])).valuation=4 := by
    simpa only [Rat.cast_sub,Rat.cast_one,Padic.valuation_ratCast] using
      ((Padic.valuation_ratCast (p:=2) (1-m)).trans h.two)
  obtain ⟨r,hr⟩ := FiveTermTwo.mu_square (by ring : 1-(m:ℚ_[2])+m=1) he.ge
  exact (isSquare_iff_exists_sq _).mpr ⟨r,hr.symm⟩

theorem Places.B (h : Places S T U V m) (hb : b≠0) :
    AllB m b ↔ Test S T U V (1-m) b := by
  constructor
  · intro hx
    constructor
    · intro p hp hs hu hw
      let _ : Fact p.Prime := ⟨hp⟩
      by_cases h2 : p=2
      · subst p;exact (allB_two h.two hb).mp (hx.2 2)
      rcases hx.2 p with hsq|hpt
      · exact Sq.even (a:=b) (p:=p) hsq
      by_cases ht : p∣T
      · have hz : (m:ℚ_[p]).valuation=1 := by rw [Padic.valuation_ratCast];exact h.zero p ht
        have hq := (FiveTermLocal.BRep_simple_mu_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
          hz (Rat.cast_ne_zero.mpr hb)).mp hpt
        exact Sq.even (a:=b) (p:=p) hq
      obtain ⟨hl,hm⟩ := h.good p h2 hs ht hu hw
      have he := (FiveTermLocal.BRep_good_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
        hl hm (Rat.cast_ne_zero.mpr hb)).mp hpt
      rwa [Padic.valuation_ratCast] at he
    · intro p hp ht
      rcases hx.2 p with hsq|hpt
      · exact hsq
      have hz : (m:ℚ_[p]).valuation=1 := by rw [Padic.valuation_ratCast];exact h.zero p ht
      exact (FiveTermLocal.BRep_simple_mu_iff (h.Tne ht) (by ring : 1-(m:ℚ_[p])+m=1)
        hz (Rat.cast_ne_zero.mpr hb)).mp hpt
    · intro p hp ht
      rcases hx.2 p with hsq|hpt
      · exact .inl hsq
      have hv := (FiveTermLocal.BRep_pole_iff (h.poleOdd ht) (by ring : 1-(m:ℚ_[p])+m=1)
        (h.poleNorm ht) (Rat.cast_ne_zero.mpr hb)).mp hpt
      simpa only [Coset,Sq,Rat.cast_div,Rat.cast_sub,Rat.cast_one] using hv
  · intro hx
    constructor
    · exact Or.inr (FiveTermLocal.real_B_all (by ring : 1-(m:ℝ)+m=1)
        (sub_pos.mpr (by exact_mod_cast h.lt)) (by exact_mod_cast h.pos)
        (Rat.cast_ne_zero.mpr hb))
    intro p hp
    by_cases h2 : p=2
    · subst p
      exact (allB_two h.two hb).mpr
        (hx.support 2 Nat.prime_two h.Sodd h.Uodd.symm h.Vodd.symm)
    by_cases hs : p∣S
    · exact Or.inr (FiveTermLocal.BRep_small h2 (by ring : 1-(m:ℚ_[p])+m=1)
        (h.small p hs) (Rat.cast_ne_zero.mpr hb))
    by_cases ht : p∣T
    · exact Or.inl (hx.square p ht)
    by_cases huv : p=U ∨ p=V
    · right
      apply (FiveTermLocal.BRep_pole_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
        (h.poleNorm huv) (Rat.cast_ne_zero.mpr hb)).mpr
      simpa only [Coset,Sq,Rat.cast_div,Rat.cast_sub,Rat.cast_one] using hx.pole p huv
    obtain ⟨hu,hv⟩ := not_or.mp huv
    obtain ⟨hl,hm⟩ := h.good p h2 hs ht hu hv
    right
    apply (FiveTermLocal.BRep_good_iff h2 (by ring : 1-(m:ℚ_[p])+m=1)
      hl hm (Rat.cast_ne_zero.mpr hb)).mpr
    rw [Padic.valuation_ratCast]
    exact hx.support p hp.out hs hu hv


/-- Natural-input interface for the unified construction. In its intended
application T=QW, d contains all old odd factors, S=dXY. -/
structure Frame (d X Y T U V : ℕ) (m : ℚ) : Prop where
  up : U.Prime
  vp : V.Prime
  uodd : U≠2
  vodd : V≠2
  sold : ¬2∣d*X*Y
  todd : ¬2∣T
  tsq : Squarefree T
  zsq : Squarefree (U*V)
  cp : (d*X*Y).Coprime (U*V)
  cpt : T.Coprime (U*V)
  mval : m=(T:ℚ)/((U*V:ℕ):ℚ)
  lval : 1-m=((16*d^2*X*Y:ℕ):ℚ)/((U*V:ℕ):ℚ)

variable {X Y : ℕ}

theorem vp_nat (hp : p.Prime) (n : ℕ) : padicValRat p n = (n.factorization p : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp,← Padic.valuation_natCast]
  simp

theorem vp_zero (hp : p.Prime) (h : ¬p∣n) : padicValRat p n=0 := by
  simp [vp_nat hp,Nat.factorization_eq_zero_of_not_dvd h]

theorem vp_one (hp : p.Prime) (hs : Squarefree n) (h : p∣n) : padicValRat p n=1 := by
  simp [vp_nat hp,Nat.factorization_eq_one_of_squarefree hs hp h]

theorem coprime_free (hp : p.Prime) (hc : d.Coprime n) (hd : p∣d) : ¬p∣n :=
  hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)

theorem Frame.zodd (h : Frame d X Y T U V m) : ¬2∣U*V := by
  rw [Nat.prime_two.dvd_mul,Nat.prime_dvd_prime_iff_eq Nat.prime_two h.up,
    Nat.prime_dvd_prime_iff_eq Nat.prime_two h.vp]
  exact not_or.mpr ⟨h.uodd.symm,h.vodd.symm⟩

theorem Frame.positive (h : Frame d X Y T U V m) : 0 < m ∧ m<1 := by
  have hd : d*X*Y≠0 := fun e => h.sold (by rw [e];exact dvd_zero _)
  obtain ⟨hdx,hy⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨hd,hx⟩ := mul_ne_zero_iff.mp hdx
  have ht := h.tsq.ne_zero
  have hz := h.zsq.ne_zero
  constructor
  · rw [h.mval];positivity
  · rw [← sub_pos,h.lval];positivity

theorem Frame.dvdl (hp : p.Prime) (hp2 : p≠2) :
    p∣16*d^2*X*Y ↔ p∣d*X*Y := by
  have ha : ¬p∣16 := by
    rw [show (16:ℕ)=2^4 by rfl]
    exact fun he => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow he))
  simp only [hp.dvd_mul,ha,false_or]
  exact or_congr (or_congr ⟨hp.dvd_of_dvd_pow,fun h => dvd_pow h (by decide)⟩ Iff.rfl) Iff.rfl

theorem Frame.two (h : Frame d X Y T U V m) : padicValRat 2 (1-m)=4 := by
  have he : ¬2∣d^2*X*Y := by
    simp only [Nat.prime_two.dvd_mul] at *
    have hs := h.sold
    simp only [Nat.prime_two.dvd_mul] at hs
    rintro ((he|he)|he)
    · exact hs (.inl (.inl (Nat.prime_two.dvd_of_dvd_pow he)))
    · exact hs (.inl (.inr he))
    · exact hs (.inr he)
  have hd : d^2*X*Y≠0 := fun e => he (by rw [e];exact dvd_zero _)
  have hz := h.zsq.ne_zero
  rw [h.lval,show 16*d^2*X*Y=16*(d^2*X*Y) by ring,Nat.cast_mul,
    padicValRat.div (by positivity) (by positivity),padicValRat.mul (by norm_num) (by positivity),
    vp_zero Nat.prime_two he,vp_zero Nat.prime_two h.zodd]
  rw [show ((16:ℕ):ℚ) = ((2:ℕ):ℚ)^4 by norm_num,padicValRat.pow,
    vp_one Nat.prime_two Nat.prime_two.squarefree (dvd_refl _)]
  norm_num

theorem Frame.places (h : Frame d X Y T U V m) : Places (d*X*Y) T U V m := by
  have hz := h.zsq.ne_zero
  have ht0 := h.tsq.ne_zero
  refine ⟨h.positive.1,h.positive.2,h.sold,h.todd,h.uodd,h.vodd,h.two,?_,?_,?_,?_⟩
  · intro p hp hs
    have hn : ¬p∣U*V := coprime_free hp.out h.cp hs
    have h2 : p≠2 := fun e => h.sold (e ▸ hs)
    rw [← Rat.cast_one (α:=ℚ_[p]),← Rat.cast_sub,h.lval,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,norm_div,
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hn),
      div_one,Padic.norm_natCast_lt_one_iff,Frame.dvdl hp.out h2]
    exact hs
  · intro p hp ht
    rw [h.mval,padicValRat.div (by positivity) (by positivity),
      vp_one hp.out h.tsq ht,vp_zero hp.out (coprime_free hp.out h.cpt ht),sub_zero]
  · intro p hp huv
    have hv : p∣U*V := by
      rcases huv with rfl|rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    rw [h.mval,padicValRat.div (by positivity) (by positivity),
      vp_zero hp.out (coprime_free hp.out h.cpt.symm hv),vp_one hp.out h.zsq hv,zero_sub]
  · intro p hp h2 hs ht hu hv
    have hz' : ¬p∣U*V := by
      rw [hp.out.dvd_mul,Nat.prime_dvd_prime_iff_eq hp.out h.up,Nat.prime_dvd_prime_iff_eq hp.out h.vp]
      exact not_or.mpr ⟨hu,hv⟩
    have hl : ¬p∣16*d^2*X*Y := (Frame.dvdl hp.out h2).not.mpr hs
    have unit (n : ℕ) (hn : ¬p∣n) : ‖(n:ℚ_[p])‖=1 :=
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hn)
    rw [← Rat.cast_one (α:=ℚ_[p]),← Rat.cast_sub,h.lval,h.mval]
    simp only [Rat.cast_div,Rat.cast_natCast,norm_div,unit _ hl,unit _ ht,unit _ hz',div_one,
      and_self]

theorem dvd_support (hs : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p∣d → p∣n) : d∣n := by
  by_cases hn : n=0
  · rw [hn];exact dvd_zero _
  have hi : d.primeFactors ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨ha,hb,-⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨ha,h _ ha hb,hn⟩
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hi) (Nat.prod_primeFactors_dvd n)


theorem Places.muOdd (h : Places S T U V m) (hp : p.Prime) (hv : p=U ∨ p=V) :
    ¬E p m := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [E,h.pole p hv,Int.even_iff]
  decide

theorem Frame.lambdaOdd (h : Frame d X Y T U V m) (hp : p.Prime) (hv : p=U ∨ p=V) :
    ¬E p (1-m) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := h.zsq.ne_zero
  have hz' : p∣U*V := by
    rcases hv with rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hn := coprime_free hp h.cp.symm hz'
  have hl : ¬p∣16*d^2*X*Y := (Frame.dvdl hp (h.places.poleOdd hv)).not.mpr hn
  have hl' : 16*d^2*X*Y≠0 := fun e => hl (e ▸ dvd_zero _)
  rw [E,h.lval,padicValRat.div (by positivity) (by positivity),
    vp_zero hp hl,vp_one hp h.zsq hz',Int.even_iff]
  decide

theorem Frame.nonsquare (h : Frame d X Y T U V m) : ¬IsSquare m ∧ ¬IsSquare (1-m) :=
  ⟨fun e => h.places.muOdd h.up (.inl rfl) (E.square h.up e),
    fun e => h.lambdaOdd h.up (.inl rfl) (E.square h.up e)⟩

/-- Clear the V parity by m if necessary and choose one squarefree positive
representative; this is done for *every* locally represented rational. -/
theorem Places.D_reduce (h : Places S T U V m) (hp : V.Prime) (ha : a≠0)
    (hx : AllD m a) : ∃ n : ℕ, 0<n ∧ Squarefree n ∧ n∣U*T ∧ n%4=1 ∧
      Test T S U V m n ∧ (IsSquare (a/n) ∨ IsSquare ((a/m)/n)) := by
  obtain ⟨hpos,h2,ht⟩ := h.D ha hx
  have haux (w : ℚ) (hw : 0<w) (he : E V w) (htw : Two w) (hw' : Test T S U V m w) :
      ∃ n : ℕ, 0<n ∧ Squarefree n ∧ n∣U*T ∧ n%4=1 ∧ Test T S U V m n ∧ IsSquare (w/n) := by
    obtain ⟨n,hn,hs,hr,hn'⟩ := positive_rep hw
    have hn₀ : (n:ℚ)≠0 := by positivity
    have htest := hw'.rescale h.pos.ne' hw.ne' hn₀ hr
    have ht2 : Two n := by
      simpa only [div_div_cancel₀ hw.ne'] using htw.div (Sq.of_rat 2 hr)
    refine ⟨n,hn,hs,dvd_support hs ?_,ht2.mod_four hs,htest,hr⟩
    intro p hp' hd
    have he' := (hn' p hp').mp hd
    by_contra hf
    have huv := not_or.mp (hp'.dvd_mul.not.mp hf)
    have hu : p≠U := fun e => huv.1 (by rw [e])
    have hv : p≠V := fun e => he' (e.symm ▸ he)
    exact he' (hw'.support p hp' huv.2 hu hv)
  by_cases he : E V a
  · obtain ⟨n,hn,hs,hd,ho,hq,hr⟩ := haux a hpos he h2 ht
    exact ⟨n,hn,hs,hd,ho,hq,Or.inl hr⟩
  · have he' : E V (a/m) := (E.div_iff hp ha h.pos.ne').mpr
      (iff_of_false he (h.muOdd hp (.inr rfl)))
    obtain ⟨n,hn,hs,hd,ho,hq,hr⟩ := haux _ (div_pos hpos h.pos) he'
      (h2.div h.mu2) (ht.div h.pos.ne' ha h.pos.ne' h.mu)
    exact ⟨n,hn,hs,hd,ho,hq,Or.inr hr⟩

end DotsParity
#print axioms DotsParity.positive_rep
#print axioms DotsParity.signed_rep
#print axioms DotsParity.Sq.iff_jacobi
#print axioms DotsParity.Two.mod_four
#print axioms DotsParity.Places.B
#print axioms DotsParity.Places.D
#print axioms DotsParity.Frame.places
#print axioms DotsParity.Frame.nonsquare
#print axioms DotsParity.Places.D_reduce

