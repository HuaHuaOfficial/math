import DotsProbe

/-! The sign identities for the five-prime construction and the two
unrestricted eliminations; all arithmetic reasons are made explicit. -/

namespace DotsSigns
open DotsParity DotsProbe DotsCover
open scoped NumberTheorySymbols

variable {p n d X Y Q W U V R T S : ℕ} {m a b : ℚ} {z w : ℤ} {G : ℕ → Prop}

theorem jpm (hp : p.Prime) (hu : ¬(p:ℤ)∣z) : J(z | p)=1 ∨ J(z | p)= -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact legendreSym.eq_one_or_neg_one p ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).not.mpr hu)

theorem jpm_nat (hp : p.Prime) (hu : ¬p∣n) : J(n | p)=1 ∨ J(n | p)= -1 :=
  jpm hp (by exact_mod_cast hu)

theorem jsq_nat (hp : p.Prime) (hu : ¬p∣n) : J(n | p)^2=1 := by
  rcases jpm_nat hp hu with h|h <;> rw [h] <;> norm_num

theorem jcongr (hp : p.Prime) (he : (z:ZMod p)=(w:ZMod p)) : J(z | p)=J(w | p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym,← jacobiSym.legendreSym.to_jacobiSym]
  unfold legendreSym
  rw [he]

theorem j_unit [hp : Fact p.Prime] (h2 : p≠2) (h : J(z | p)=1) : Sq p z := by
  have hu : ¬(p:ℤ)∣z := by
    intro he
    have hh := (legendreSym.eq_zero_iff p z).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd z p).mpr he)
    rw [jacobiSym.legendreSym.to_jacobiSym,h] at hh
    contradiction
  exact (Sq.iff_jacobi h2 hu).mpr h

theorem j_unit_nat [Fact p.Prime] (h2 : p≠2) (h : J(n | p)=1) : Sq p n := by
  simpa using j_unit h2 h

theorem Pass_mul (h : Pass Q z) (g : Pass Q w) : Pass Q (z*w) := by
  intro q hq hd
  rw [jacobiSym.mul_left,h _ hq hd,g _ hq hd,mul_one]

open scoped Classical in
theorem sign_bit (h : a≠0) (g : b≠0) (p : ℕ) (hp : p.Prime)
    (he : decide (E p a)=decide (E p b)) : E p (a/b) :=
  (E.div_iff hp h g).mpr (by simpa using he)

theorem nat_nonzero (h : ¬2∣n) : n≠0 := fun e => h (by rw [e];exact dvd_zero _)

section Frame
variable (f : Frame d X Y T U V m)

include f

theorem nat_eq : 16*d^2*X*Y+T=U*V := by
  have hz : ((U*V:ℕ):ℚ)≠0 := by exact_mod_cast f.zsq.ne_zero
  have he : ((16*d^2*X*Y:ℕ):ℚ)/((U*V:ℕ):ℚ)+(T:ℚ)/((U*V:ℕ):ℚ)=1 := by
    rw [← f.lval,← f.mval];ring
  rw [← add_div,div_eq_iff hz,one_mul] at he
  exact_mod_cast he

theorem S_T : (d*X*Y).Coprime T := by
  apply Nat.coprime_of_dvd
  intro p hp hs ht
  have hl := (Frame.dvdl (d:=d) (X:=X) (Y:=Y) hp (f.places.Sne hs)).mpr hs
  have hh := Nat.dvd_add hl ht
  rw [nat_eq f] at hh
  exact (coprime_free hp f.cp hs) hh

theorem discr_sq : Squarefree (U*(T*V)) := by
  rw [show U*(T*V)=T*(U*V) by ring]
  exact Nat.squarefree_mul_iff.mpr ⟨f.cpt,f.tsq,f.zsq⟩

theorem pole_free : ¬U∣T*V :=
  f.up.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul (discr_sq f))

theorem mu_equiv : IsSquare ((m:ℚ)/((U*(T*V):ℕ):ℚ)) := by
  have hu := f.up.ne_zero
  have hv := f.vp.ne_zero
  have ht := f.tsq.ne_zero
  rw [f.mval]
  refine (isSquare_iff_exists_sq _).mpr ⟨1/((U:ℚ)*V),?_⟩
  push_cast
  field_simp

theorem discr_mod : (U*(T*V))%4=1 := by
  have hs : Sq 2 (U*(T*V):ℕ) := Sq.div_cancel f.positive.1.ne'
    (Sq.of_rat _ (mu_equiv f)) f.places.mu2
  exact Two.mod_four (discr_sq f) (.inl hs)

theorem QR_discr (hz : z.natAbs∣d*X*Y) : J(z | U*(T*V))=1 := by
  refine QR_signed (discr_mod f) (discr_sq f) f.sold ?_ hz
  intro p hp hs
  exact Sq.div_cancel f.positive.1.ne' (Sq.of_rat _ (mu_equiv f)) (f.places.mu.square p hs)

theorem mu_pole_equiv (hr : a≠0) : IsSquare ((m/(U*a))/(((T*V:ℕ):ℚ)*a)) := by
  have hu := f.up.ne_zero
  have hv := f.vp.ne_zero
  have ht := f.tsq.ne_zero
  rw [f.mval]
  refine (isSquare_iff_exists_sq _).mpr ⟨1/((U:ℚ)*V*a),?_⟩
  push_cast
  field_simp

theorem lambda_pole_equiv [Fact U.Prime] (hr : a≠0) :
    Sq U ((1-m)/(U*a)) ↔ Sq U (-((T*V:ℕ):ℚ)*a) := by
  have hm := f.positive.1.ne'
  have hu : (U:ℚ)≠0 := by exact_mod_cast f.up.ne_zero
  have hl : (1-m:ℚ)≠0 := sub_ne_zero.mpr f.positive.2.ne.symm
  have hv := f.vp.ne_zero
  have ht := f.tsq.ne_zero
  have hn : 1<‖(m:ℚ_[U])‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hm),
      Padic.valuation_ratCast,f.places.pole U (.inl rfl),neg_neg,zpow_one]
    exact_mod_cast f.up.one_lt
  have hs : Sq U ((1-m)/(-m)) := by
    unfold Sq
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_sub,Rat.cast_one]
    apply FiveTermLocal.odd_square_ball f.uodd
    rw [div_sub_one (neg_ne_zero.mpr (Rat.cast_ne_zero.mpr hm)),sub_neg_eq_add,
      sub_add_cancel,norm_div,norm_one,norm_neg]
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ hn
  have hsq : Sq U (((1-m)/(U*a))/(-((T*V:ℕ):ℚ)*a)) := by
    rw [show ((1-m)/(U*a))/(-((T*V:ℕ):ℚ)*a)=
        ((1-m)/(-m))*((m/(U*a))/(((T*V:ℕ):ℚ)*a)) by push_cast;field_simp]
    exact hs.mul (Sq.of_rat U (mu_pole_equiv f hr))
  exact ⟨fun h => Sq.div_cancel (div_ne_zero hl (mul_ne_zero hu hr)) hsq h,
    fun h => Sq.of_ratio (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast mul_ne_zero ht hv)) hr) hsq h⟩

end Frame

/-- Finite Jacobi data only, no assertions of any p-adic or rational point. -/
structure Table (d X Y Q W U V R : ℕ) (m : ℚ) : Prop where
  f : Frame d X Y (Q*W) U V m
  xp : X.Prime
  yp : Y.Prime
  wp : W.Prime
  rd : R∣d
  gamma : Pass Q Y
  delta : Pass (Q*W) (U*(R*Y):ℕ)
  seed : Pass Q (-((X*Y:ℕ):ℤ))
  signW : J(Y | W)= -1
  signU : J((R*Y:ℕ) | U)= -J(-((Q*W*V:ℕ):ℤ) | U)

namespace Table
variable (h : Table d X Y Q W U V R m)
include h

theorem Dfree : d≠0 :=
  (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (nat_nonzero h.f.sold)).1).1

theorem R0 : R≠0 := ne_zero_of_dvd_ne_zero h.Dfree h.rd

theorem RYdvd : R*Y∣d*X*Y := mul_dvd_mul (dvd_mul_of_dvd_left h.rd _) (dvd_refl _)

theorem Ufree : ¬U∣d*X*Y := coprime_free h.f.up h.f.cp.symm (dvd_mul_right _ _)

theorem Vfree : ¬V∣d*X*Y := coprime_free h.f.vp h.f.cp.symm (dvd_mul_left _ _)

theorem Tfree (hp : p.Prime) (hd : p∣Q*W) : ¬p∣d*X*Y :=
  coprime_free hp (S_T h.f).symm hd

theorem gamma_bad [Fact W.Prime] : ¬Sq W Y := by
  have hu : ¬W∣Y := fun e => h.Tfree h.wp (dvd_mul_left _ _) (dvd_mul_of_dvd_right e _)
  intro he
  have hj := (Sq.iff_jacobi_nat (h.f.places.Tne (dvd_mul_left _ _)) hu).mp he
  rw [h.signW] at hj
  contradiction

theorem gamma_good {p : ℕ} [hp : Fact p.Prime] (hq : p∣Q) : Sq p Y :=
  j_unit_nat (h.f.places.Tne (dvd_mul_of_dvd_left hq _)) (h.gamma _ hp.out hq)

theorem delta_good {p : ℕ} [hp : Fact p.Prime] (hq : p∣Q*W) : Sq p (U*(R*Y):ℕ) :=
  j_unit_nat (h.f.places.Tne hq) (h.delta _ hp.out hq)

theorem delta_bad [Fact U.Prime] : ¬Coset U (1-m) (U*(R*Y):ℕ) := by
  have hn : ¬U∣R*Y := fun he => h.Ufree (dvd_trans he h.RYdvd)
  have hp := h.f.up
  have hu : (U:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have hv : ((R*Y:ℕ):ℚ)≠0 := by exact_mod_cast mul_ne_zero h.R0 h.yp.ne_zero
  intro hx
  rw [Nat.cast_mul] at hx
  have he : ¬E U ((U:ℚ)*((R*Y:ℕ):ℚ)) := by
    rw [E.mul_iff hp hu hv,E.prime hp hp]
    exact fun h' => (h'.mpr (E.of_free hp hn)) rfl
  have hs := (lambda_pole_equiv h.f hv).mp (hx.odd_ratio he)
  have hj : J((-((Q*W*V:ℕ):ℤ))*((R*Y:ℕ):ℤ) | U)=1 := by
    refine (Sq.iff_jacobi h.f.uodd ?_).mp (by simpa only [Int.cast_mul,Int.cast_neg,
      Int.cast_natCast] using hs)
    rw [neg_mul,dvd_neg,← Nat.cast_mul,Int.natCast_dvd_natCast,hp.dvd_mul]
    exact not_or.mpr ⟨pole_free h.f,hn⟩
  rw [jacobiSym.mul_left,h.signU] at hj
  nlinarith [sq_nonneg J(-((Q*W*V:ℕ):ℤ) | U)]

theorem D_noU (hf : Squarefree n) (hd : n∣U*(Q*W)) (ho : n%4=1)
    (ht : Test (Q*W) (d*X*Y) U V m n) : ¬U∣n := by
  let _ : Fact U.Prime := ⟨h.f.up⟩
  rintro ⟨r,rfl⟩
  have hr : r∣Q*W := (Nat.mul_dvd_mul_iff_left h.f.up.pos).mp hd
  have hr₀ : r≠0 := ne_zero_of_dvd_ne_zero h.f.tsq.ne_zero hr
  have hnr : ¬U∣r := h.f.up.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hf)
  have he : ¬E U (U*r : ℕ) := fun he =>
    ((E.squarefree h.f.up hf).mp he) (dvd_mul_right _ _)
  have hs := (ht.pole U (.inl rfl)).odd_ratio he
  have hr' : (r:ℚ)≠0 := by exact_mod_cast hr₀
  have hu' : (U:ℚ)≠0 := by exact_mod_cast h.f.up.ne_zero
  rw [Nat.cast_mul] at hs
  have hsq := Sq.div_cancel (div_ne_zero h.f.positive.1.ne' (mul_ne_zero hu' hr'))
    (Sq.of_rat U (mu_pole_equiv h.f hr')) hs
  have hj : J((Q*W*V*r:ℕ) | U)=1 := by
    refine (Sq.iff_jacobi_nat h.f.uodd ?_).mp (by simpa only [Nat.cast_mul] using hsq)
    rw [h.f.up.dvd_mul]
    exact not_or.mpr ⟨pole_free h.f,hnr⟩
  rw [Nat.cast_mul,jacobiSym.mul_left] at hj
  have hsq' := jsq_nat h.f.up (pole_free h.f)
  have heq : J(r | U)=J((Q*W*V:ℕ) | U) := by
    linear_combination J((Q*W*V:ℕ) | U)*hj - J(r | U)*hsq'
  have heq' : J(U | r)=J(-((Q*W*V:ℕ):ℤ) | U) := by
    rw [QRpole ho,jacobiSym.neg _ (h.f.up.odd_of_ne_two h.f.uodd),heq,
      jacobiSym.neg _ (h.f.up.odd_of_ne_two h.f.uodd)]
  have hdelt : J((U*(R*Y):ℕ) | r)=1 := all_jacobi _ _ hr₀ (h.delta.shrink hr)
  rw [Nat.cast_mul,jacobiSym.mul_left,heq'] at hdelt
  have hqr' : J((R*Y:ℕ) | U*r)=1 :=
    QR_square ho hf (fun e => h.f.sold (dvd_trans e h.RYdvd))
      (fun p _ e => ht.square p (dvd_trans e h.RYdvd))
  rw [jacobiSym.mul_right' _ h.f.up.ne_zero hr₀,h.signU,neg_mul,hdelt] at hqr'
  contradiction

theorem D_noW (hf : Squarefree n) (hd : n∣Q*W) (ho : n%4=1)
    (ht : Test (Q*W) (d*X*Y) U V m n) : ¬W∣n := by
  rintro ⟨r,rfl⟩
  rw [mul_comm Q W] at hd
  have hr : r∣Q := (Nat.mul_dvd_mul_iff_left h.wp.pos).mp hd
  have hr₀ : r≠0 := (mul_ne_zero_iff.mp hf.ne_zero).2
  have hj := all_jacobi _ _ hr₀ (h.gamma.shrink hr)
  have hqr : J(Y | W*r)=1 :=
    QR_square ho hf (fun e => h.f.sold (dvd_mul_of_dvd_right e _))
      (fun p _ e => ht.square p (dvd_mul_of_dvd_right e _))
  rw [jacobiSym.mul_right' _ h.wp.ne_zero hr₀,h.signW,hj,mul_one] at hqr
  contradiction

theorem smallD (probes : Probes d Q G) : SmallD m := by
  intro a ha hx
  obtain ⟨n,-,hf,hd,ho,ht,hr⟩ := h.f.places.D_reduce h.f.vp ha hx
  have hw := (h.f.up.coprime_iff_not_dvd.mpr (h.D_noU hf hd ho ht)).symm.dvd_of_dvd_mul_left hd
  have hq := (h.wp.coprime_iff_not_dvd.mpr (h.D_noW hf hw ho ht)).symm.dvd_of_dvd_mul_right hw
  have he := probes.column (fun e => h.f.sold (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _))
    ho hf hq (fun p _ e => ht.square p (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _))
  simpa [he] using hr

end Table


def Away (S : ℕ) (a : ℚ) : Prop := ∀ p : ℕ, p.Prime → ¬p∣S → E p a

theorem Away.of_dvd (hn : n∣S) : Away S n :=
  fun _ hp hx => E.of_free hp (fun e => hx (dvd_trans e hn))

theorem Away.clear (hp : p.Prime) (ha : a≠0) (hb : b≠0)
    (hs : Away (p*S) a) (ht : Away (p*S) b) (he : ¬E p b) :
    Away S a ∨ Away S (a/b) := by
  have help (w : ℚ) (h : Away (p*S) w) (hw : E p w) : Away S w := by
    intro q hq hd
    by_cases hh : q=p
    · rwa [hh]
    exact h q hq (by rw [hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq hp];exact not_or.mpr ⟨hh,hd⟩)
  by_cases hu : E p a
  · exact Or.inl (help _ hs hu)
  right
  apply help _ _ ((E.div_iff hp ha hb).mpr (iff_of_false hu he))
  exact fun q hq hd => (E.div_iff hq ha hb).mpr (iff_of_true (hs q hq hd) (ht q hq hd))

namespace Table
variable (h : Table d X Y Q W U V R m)
include h

theorem after_Y (probes : Probes d Q G) (ha : a≠0) (hs : Away (Y*d) a)
    (ht : ∀ p : ℕ, ∀ [Fact p.Prime], p∣Q*W → Sq p a) :
    IsSquare a := by
  let _ : Fact W.Prime := ⟨h.wp⟩
  have hy : (Y:ℚ)≠0 := by exact_mod_cast h.yp.ne_zero
  have he : ¬E Y Y := by rw [E.prime h.yp h.yp];simp
  rcases hs.clear h.yp ha hy (Away.of_dvd (dvd_mul_right _ _)) he with hs'|hs'
  · exact probes.rational ha hs' (fun p _ hp => ht p (dvd_mul_of_dvd_left hp _))
  have hsq := probes.rational (div_ne_zero ha hy) hs'
    (fun p _ hp => (ht p (dvd_mul_of_dvd_left hp _)).div (h.gamma_good hp))
  exact (h.gamma_bad (Sq.div_cancel ha (Sq.of_rat W hsq) (ht W (dvd_mul_left _ _)))).elim

theorem clear_B (probes : Probes d Q G) (ha : a≠0) (ht : Test (d*X*Y) (Q*W) U V (1-m) a)
    (hX : E X a) (hV : E V a) : IsSquare a := by
  let _ : Fact U.Prime := ⟨h.f.up⟩
  have hs : Away (U*(Y*d)) a := by
    intro p hp hp'
    rw [hp.dvd_mul,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp h.f.up] at hp'
    obtain ⟨hu,hy,hd⟩ := And.imp_right not_or.mp (not_or.mp hp')
    by_cases hv : p=V
    · rwa [hv]
    by_cases hx : p=X
    · rwa [hx]
    exact ht.support p hp (by
      rw [hp.dvd_mul,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp h.xp]
      exact not_or.mpr ⟨not_or.mpr ⟨hd,hx⟩,hy⟩) hu hv
  let delta : ℕ := U*(R*Y)
  have hdlt : (delta:ℚ)≠0 := by
    exact_mod_cast mul_ne_zero h.f.up.ne_zero (mul_ne_zero h.R0 h.yp.ne_zero)
  have hd : Away (U*(Y*d)) delta := Away.of_dvd (mul_dvd_mul (dvd_refl _)
    (by rw [mul_comm R Y];exact mul_dvd_mul (dvd_refl _) h.rd))
  have hodd : ¬E U delta := by
    unfold delta
    rw [Nat.cast_mul,E.mul_iff h.f.up (by exact_mod_cast h.f.up.ne_zero)
      (by exact_mod_cast mul_ne_zero h.R0 h.yp.ne_zero),E.prime h.f.up h.f.up]
    have hn := E.of_free h.f.up (n:=R*Y) (fun e => h.Ufree (dvd_trans e h.RYdvd))
    exact fun he => (he.mpr hn) rfl
  rcases hs.clear h.f.up ha hdlt hd hodd with hs'|hs'
  · exact h.after_Y probes ha hs' ht.square
  have hsq := h.after_Y probes (div_ne_zero ha hdlt) hs'
    (fun p _ hp => (ht.square p hp).div (h.delta_good hp))
  have hnew := ht.rescale (sub_ne_zero.mpr h.f.positive.2.ne.symm) ha hdlt hsq
  exact (h.delta_bad (hnew.pole U (.inl rfl))).elim

theorem smallB (probes : Probes d Q G) : SmallB m := by
  classical
  refine ⟨fun a => (decide (E X a),decide (E V a)),?_⟩
  intro a b ha hb hA hB he
  have ht := ((h.f.places.B ha).mp hA).div (sub_ne_zero.mpr h.f.positive.2.ne.symm)
    ha hb ((h.f.places.B hb).mp hB)
  exact h.clear_B probes (div_ne_zero ha hb) ht
    (sign_bit ha hb X h.xp (congrArg Prod.fst he)) (sign_bit ha hb V h.f.vp (congrArg Prod.snd he))

end Table


/-- A multiplicatively stable supply of signs from the old support.
The integer need not be squarefree: the W correction may introduce Y². -/
structure Root (S n : ℕ) (z : ℤ) : Prop where
  away : ∀ p : ℕ, p.Prime → ¬p∣S → ¬(p:ℤ)∣z
  sign : J(z | n)=1

theorem Root.mul (ha : Root S n z) (hb : Root S n w) : Root S n (z*w) := by
  constructor
  · intro p hp hd
    rw [(Nat.prime_iff_prime_int.mp hp).dvd_mul]
    exact not_or.mpr ⟨ha.away _ hp hd,hb.away _ hp hd⟩
  rw [jacobiSym.mul_left,ha.sign,hb.sign,mul_one]

theorem Root.of_divisor (f : Frame d X Y T U V m) (hz : z.natAbs∣d*X*Y) :
    Root (d*X*Y) (U*(T*V)) z := by
  refine ⟨?_,QR_discr f hz⟩
  intro p _ hn he
  have hh : p∣z.natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs]
    exact he
  exact hn (dvd_trans hh hz)

theorem Root.even (h : Root S n z) (hp : p.Prime) (hs : ¬p∣S) : E p z := by
  have hv := h.away _ hp hs
  have ht : ¬p∣z.natAbs := by
    rw [← Int.natCast_dvd_natCast,Int.natCast_natAbs,dvd_abs]
    exact hv
  have he := E.of_free hp ht
  have hh : E p ((z.natAbs:ℤ):ℚ) := by simpa using he
  rw [Int.natCast_natAbs] at hh
  rcases le_total 0 z with h'|h'
  · rwa [abs_of_nonneg h'] at hh
  · rwa [abs_of_nonpos h',Int.cast_neg,E.neg] at hh

namespace Table
variable (h : Table d X Y Q W U V R m)
include h

theorem choose_W :
    ∃ z : ℤ, z<0 ∧ Root (d*X*Y) (U*(Q*W*V)) z ∧ Pass (Q*W) z := by
  let c : ℤ := -((X*Y:ℕ):ℤ)
  have hc : c<0 := neg_neg_of_pos (by exact_mod_cast Nat.mul_pos h.xp.pos h.yp.pos)
  have hr : Root (d*X*Y) (U*(Q*W*V)) c := by
    apply Root.of_divisor h.f
    simp only [c,Int.natAbs_neg,Int.natAbs_natCast]
    rw [mul_assoc]
    exact dvd_mul_left _ _
  have hy : Root (d*X*Y) (U*(Q*W*V)) (Y:ℤ) :=
    Root.of_divisor h.f (by rw [Int.natAbs_natCast];exact dvd_mul_left _ _)
  have aux (z : ℤ) (ht : Pass Q z) (hs : J(z | W)=1) : Pass (Q*W) z := by
    intro p hp hd
    rcases hp.dvd_mul.mp hd with hq|hw
    · exact ht _ hp hq
    · rwa [(Nat.prime_dvd_prime_iff_eq hp h.wp).mp hw]
  rcases jpm h.wp (hr.away W h.wp (h.Tfree h.wp (dvd_mul_left _ _))) with hj|hj
  · exact ⟨c,hc,hr,aux c h.seed hj⟩
  refine ⟨c*Y,mul_neg_of_neg_of_pos hc (by exact_mod_cast h.yp.pos),
    hr.mul hy,aux _ (Pass_mul h.seed h.gamma) ?_⟩
  rw [jacobiSym.mul_left,hj,h.signW]
  norm_num

theorem finish [Fact U.Prime] (hz : z<0)
    (hs : ∀ p : ℕ, p.Prime → ¬p∣d*X*Y → p≠U → p≠V → E p z)
    (ht : Pass (Q*W) z) (hu : Coset U (1-m) z) (hv : J(z | V)=1) :
    ∃ b : ℚ, b<0 ∧ AllB m b := by
  have hneg : (z:ℚ)<0 := by exact_mod_cast hz
  refine ⟨z,hneg,(h.f.places.B hneg.ne).mpr ⟨hs,?_,?_⟩⟩
  · intro p hp hd
    exact j_unit (h.f.places.Tne hd) (ht _ hp.out hd)
  · intro p hp hloc
    rcases hloc with rfl|rfl
    · exact hu
    · exact Or.inl (j_unit h.f.vodd hv)

theorem negative : ∃ b : ℚ, b<0 ∧ AllB m b := by
  let _ : Fact U.Prime := ⟨h.f.up⟩
  obtain ⟨z,hz,hr,ht⟩ := h.choose_W
  have hn := mul_ne_zero h.f.tsq.ne_zero h.f.vp.ne_zero
  have end_step (w : ℤ) (hh : Pass (Q*W) w) (he : J(w | Q*W*V)=1) : J(w | V)=1 := by
    rwa [jacobiSym.mul_right' _ h.f.tsq.ne_zero h.f.vp.ne_zero,
      all_jacobi _ _ h.f.tsq.ne_zero hh,one_mul] at he
  rcases jpm h.f.up (hr.away U h.f.up h.Ufree) with hj|hj
  · refine h.finish hz (fun p hp hs _ _ => hr.even hp hs) ht
      (.inl (j_unit h.f.uodd hj)) (end_step _ ht ?_)
    have hg := hr.sign
    rwa [jacobiSym.mul_right' _ h.f.up.ne_zero hn,hj,one_mul] at hg
  let w : ℤ := z*((R*Y:ℕ):ℤ)
  have hw : Root (d*X*Y) (U*(Q*W*V)) w :=
    hr.mul (Root.of_divisor h.f (by rw [Int.natAbs_natCast];exact h.RYdvd))
  have hwneg : w<0 := mul_neg_of_neg_of_pos hz (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h.R0) h.yp.pos)
  have he : J(w | U) = J(-((Q*W*V:ℕ):ℤ) | U) := by
    unfold w
    rw [jacobiSym.mul_left,hj,h.signU,neg_one_mul,neg_neg]
  have ht' : Pass (Q*W) ((U:ℤ)*w) := by
    have eq : (U:ℤ)*w=z*((U*(R*Y):ℕ):ℤ) := by unfold w;push_cast;ring
    rw [eq]
    exact Pass_mul ht h.delta
  have hq : J((U:ℤ)*w | Q*W*V)=1 := by
    have hh := hw.sign
    rw [jacobiSym.mul_right' _ h.f.up.ne_zero hn] at hh
    rw [jacobiSym.mul_left,QRpole (discr_mod h.f),← he]
    exact hh
  refine h.finish (mul_neg_of_pos_of_neg (by exact_mod_cast h.f.up.pos : (0:ℤ)<U) hwneg)
    ?_ ht' ?_ (end_step _ ht' hq)
  · intro p hp hs hu _
    rw [Int.cast_mul,Int.cast_natCast,
      E.mul_iff hp (by exact_mod_cast h.f.up.ne_zero) (by exact_mod_cast hwneg.ne)]
    exact iff_of_true ((E.prime hp h.f.up).mpr hu) (hw.even hp hs)
  · right
    rw [Int.cast_mul,Int.cast_natCast]
    apply (lambda_pole_equiv h.f (a:=w) (by exact_mod_cast hwneg.ne)).mpr
    have hj' : J(-((Q*W*V:ℕ):ℤ)*w | U)=1 := by
      rw [jacobiSym.mul_left,← he]
      rcases jpm h.f.up (hw.away U h.f.up h.Ufree) with h'|h' <;> rw [h'] <;> norm_num
    simpa only [Int.cast_mul,Int.cast_neg,Int.cast_natCast] using j_unit h.f.uodd hj'

theorem eight (probes : Probes d Q G) :
    Finite (Classes m) ∧ Nat.card (Classes m)=8 := by
  obtain ⟨b,hb,hx⟩ := h.negative
  exact class_exact h.f.positive.1.ne' h.f.positive.2 h.f.nonsquare.1 h.f.nonsquare.2
    (h.smallD probes) (h.smallB probes) hb hx

theorem split_iff (probes : Probes d Q G) :
    (∀ a b : ℚ, a≠0 → b≠0 → Every m a b → Cover m a b) ↔
    ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) := by
  obtain ⟨b,hb,hx⟩ := h.negative
  obtain ⟨hf,he⟩ := h.eight probes
  exact all_iff_negative h.f.positive.1.ne' h.f.positive.2 h.f.nonsquare.1 h.f.nonsquare.2
    ⟨hf,he.le⟩ hb hx

end Table

end DotsSigns
#print axioms DotsSigns.mu_pole_equiv
#print axioms DotsSigns.lambda_pole_equiv
#print axioms DotsSigns.Table.smallD
#print axioms DotsSigns.Table.smallB
#print axioms DotsSigns.Table.negative
#print axioms DotsSigns.Table.eight
#print axioms DotsSigns.Table.split_iff

