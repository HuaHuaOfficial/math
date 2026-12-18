import DotsSigns

/-! From congruences and actual natural identities to the five-prime
Jacobi sign table. No arithmetic rows with preassigned new-new signs. -/

namespace DotsSelected
open DotsParity DotsProbe DotsCover DotsSigns
open scoped NumberTheorySymbols

variable {d X Y Q W U V R K M k p n : ℕ} {m : ℚ} {z w : ℤ} {G : ℕ → Prop}

theorem jcongr_all (hn : n≠0) (h : ∀ p : ℕ, p.Prime → p∣n → (z:ZMod p)=(w:ZMod p)) :
    J(z | n)=J(w | n) := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one => simp
  | prime p hp => exact jcongr hp (h p hp (dvd_refl _))
  | mul i j hi hj =>
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    rw [jacobiSym.mul_right' _ h₁ h₂,jacobiSym.mul_right' _ h₁ h₂,
        hi h₁ (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)),
        hj h₂ (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))]

theorem jfactor (hp : p.Prime) (hu : ¬p∣n) (he : (z:ZMod p)=(w:ZMod p)*(n:ZMod p)^2) :
    J(z | p)=J(w | p) := by
  have hh : J(z | p)=J(w*(n:ℤ)^2 | p) := by
    apply jcongr hp;push_cast;exact he
  rw [hh,jacobiSym.mul_left,jacobiSym.pow_left,jsq_nat hp hu,mul_one]

theorem j_residue [Fact p.Prime] (h : (z:ZMod p)≠0) (hs : IsSquare (z:ZMod p)) :
    J(z | p)=1 := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  exact (legendreSym.eq_one_iff p h).mpr hs

/-- One form of the admissible arithmetic input after selection.
K=2Mk, x=2Md²X=U+Y, Y=y, V+d²X=kY. The extra prime predicates
are only old modulo data: they do not specify Legendre symbols between
two freely chosen new primes. -/
structure Input (d X Y Q W U V R K M k : ℕ) (m : ℚ) : Prop where
  f : Frame d X Y (Q*W) U V m
  xp : X.Prime
  yp : Y.Prime
  wp : W.Prime
  weight : K=2*M*k
  oneK : 1<K
  mdiv : M∣d
  hdiv : R*(K-1)∣d
  h4 : (R*(K-1))%4=1
  y8 : Y%8=5
  yM : J(Y | M)=1
  yH : J(Y | R*(K-1))= -1
  shift : ∃ c : ℤ, c^2+R=K ∧ 2*c+K=15+R
  ueq : U+Y=2*M*d^2*X
  veq : V+d^2*X=k*Y
  probe : ∀ p : ℕ, ∀ [Fact p.Prime], p∣Q →
    (Y:ZMod p)=1 ∧ ∃ θ : ZMod p,
      2*M*(d:ZMod p)^2*X=θ*Y ∧ IsSquare (-(2:ZMod p)*M*θ)

namespace Input
variable (h : Input d X Y Q W U V R K M k m)
include h

theorem rd : R∣d := dvd_trans (dvd_mul_right _ _) h.hdiv

theorem dOdd : ¬2∣d := fun e => h.f.sold (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)

theorem uFree : ¬U∣d*X*Y := coprime_free h.f.up h.f.cp.symm (dvd_mul_right _ _)

theorem uH : J((R*(K-1):ℕ) | U)= -1 := by
  have h0 : R*(K-1)≠0 := ne_zero_of_dvd_ne_zero (nat_nonzero h.dOdd) h.hdiv
  have he : J(U | R*(K-1))=J(-(Y:ℤ) | R*(K-1)) := by
    apply jcongr_all h0
    intro p _ hd
    have hd0 := (ZMod.natCast_eq_zero_iff d p).mpr (dvd_trans hd h.hdiv)
    have hu := congrArg (fun n : ℕ => (n:ZMod p)) h.ueq
    push_cast at hu ⊢
    rw [hd0] at hu
    linear_combination hu
  rw [jacobiSym.quadratic_reciprocity_one_mod_four h.h4
    (h.f.up.odd_of_ne_two h.f.uodd),he,QRneg h.h4,h.yH]

theorem usign : J((R*Y:ℕ) | U)= -J(-((Q*W*V:ℕ):ℤ) | U) := by
  have hp := h.f.up
  have hd : ¬U∣d := fun e => h.uFree (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
  have hx : ¬U∣X := fun e => h.uFree (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)
  have hv : ¬U∣V := fun e => pole_free h.f (dvd_mul_of_dvd_right e _)
  have h4 : ¬U∣4 := by
    rw [show (4:ℕ)=2^2 by rfl]
    exact fun e => h.f.uodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow e))
  have hu : ¬U∣d*X := by rw [hp.dvd_mul];exact not_or.mpr ⟨hd,hx⟩
  have h4d : ¬U∣4*d := by rw [hp.dvd_mul];exact not_or.mpr ⟨h4,hd⟩
  have hj : J((R*X*V:ℕ) | U)=J((R*(K-1):ℕ) | U) := by
    apply jfactor hp hu
    have e₁ := congrArg (fun n : ℕ => (n:ZMod U)) h.ueq
    have e₂ := congrArg (fun n : ℕ => (n:ZMod U)) h.veq
    have e₃ := congrArg (fun n : ℕ => (n:ZMod U)) h.weight
    rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_mul R (K-1),Nat.cast_sub h.oneK.le]
    push_cast at e₁ e₂ e₃ ⊢
    rw [ZMod.natCast_self,zero_add] at e₁
    linear_combination (R:ZMod U)*X*e₂ + (R:ZMod U)*X*k*e₁ - (R:ZMod U)*d^2*X^2*e₃
  have hk : J(-((Q*W*V:ℕ):ℤ) | U)=J((X*Y*V:ℕ) | U) := by
    apply jfactor hp h4d
    have e := congrArg (fun n : ℕ => (n:ZMod U)) (nat_eq h.f)
    push_cast at e ⊢
    rw [ZMod.natCast_self] at e
    linear_combination -(V:ZMod U)*e
  have e : J((R*Y:ℕ) | U)=J((R*X*V:ℕ) | U)*J((X*Y*V:ℕ) | U) := by
    simp only [Nat.cast_mul,jacobiSym.mul_left]
    have sx := jsq_nat hp hx
    have sv := jsq_nat hp hv
    linear_combination -(J(R | U)*J(Y | U)*J(V | U)^2)*sx - (J(R | U)*J(Y | U))*sv
  rw [e,hj,h.uH,hk,neg_one_mul]

theorem gamma : Pass Q Y := by
  intro p hp hq
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (h.probe p hq).1
  have hx : J(Y | p)=J(1 | p) := jcongr hp (by push_cast;exact he)
  rw [hx,jacobiSym.one_left]

theorem wsign : J(Y | W)= -1 := by
  have h8 := h.y8
  have h4 : Y%4=1 := by omega
  have h2 : Y%2=1 := by omega
  have hg : ¬2∣Q := fun e => h.f.todd (dvd_mul_of_dvd_left e _)
  have hw : ¬2∣W := fun e => h.f.todd (dvd_mul_of_dvd_right e _)
  have hm : ¬2∣M := fun e => h.dOdd (dvd_trans e h.mdiv)
  have hq : J(Q | Y)=1 := by
    rw [QR h4 hg]
    exact all_jacobi _ _ (nat_nonzero hg) h.gamma
  have hq' : J(M | Y)=1 := by rw [QR h4 hm,h.yM]
  have ht : J(2 | Y)= -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr h2),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8,h2]
  have hy : ¬Y∣d^2*X := by
    intro hd
    have hu : Y∣U := by
      have hh : Y∣U+Y := by rw [h.ueq,mul_assoc (2*M)];exact dvd_mul_of_dvd_right hd _
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr hh
    exact (coprime_free h.yp h.f.cp (dvd_mul_left _ _)) (dvd_mul_of_dvd_left hu _)
  have he : J((Q*W:ℕ) | Y)=J(-((2*M:ℕ):ℤ) | Y) := by
    apply jfactor h.yp hy
    have e₁ := congrArg (fun n : ℕ => (n:ZMod Y)) h.ueq
    have e₂ := congrArg (fun n : ℕ => (n:ZMod Y)) h.veq
    have e₃ := congrArg (fun n : ℕ => (n:ZMod Y)) (nat_eq h.f)
    push_cast at e₁ e₂ e₃ ⊢
    rw [ZMod.natCast_self] at e₁ e₂ e₃
    linear_combination e₃ + (V:ZMod Y)*e₁ + (2:ZMod Y)*M*d^2*X*e₂
  rw [QRneg h4,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,
    jacobiSym.mul_left,hq,hq',ht,one_mul,mul_one] at he
  rw [← QR h4 hw]
  exact he

theorem affine_square :
    ∃ c : ℤ, ((2:ℤ)*M*d^2*X+c*Y)^2+(2:ℤ)*M*(Q*W)=R*U*(Y:ℤ) := by
  obtain ⟨c,h₁,h₂⟩ := h.shift
  refine ⟨c,?_⟩
  have e₁ := congrArg (fun n : ℕ => (n:ℤ)) h.ueq
  have e₂ := congrArg (fun n : ℕ => (n:ℤ)) h.veq
  have e₃ := congrArg (fun n : ℕ => (n:ℤ)) (nat_eq h.f)
  have e₄ := congrArg (fun n : ℕ => (n:ℤ)) h.weight
  push_cast at e₁ e₂ e₃ e₄
  have eu : (U:ℤ)=2*M*d^2*X-Y := by linear_combination e₁
  have ev : (V:ℤ)=k*Y-d^2*X := by linear_combination e₂
  have et : (Q:ℤ)*W=U*V-16*d^2*X*Y := by linear_combination e₃
  rw [et,eu,ev]
  rw [e₄] at h₁ h₂
  linear_combination (Y:ℤ)^2*h₁ + (2:ℤ)*M*d^2*X*Y*h₂

theorem delta : Pass (Q*W) (U*(R*Y):ℕ) := by
  intro p hp hp'
  let _ : Fact p.Prime := ⟨hp⟩
  have hv := coprime_free hp h.f.cpt hp'
  have hs := coprime_free hp (S_T h.f).symm hp'
  have hy : R*Y∣d*X*Y := mul_dvd_mul (dvd_mul_of_dvd_left h.rd _) (dvd_refl _)
  have hn : ¬p∣U*(R*Y) := by
    rw [hp.dvd_mul]
    exact not_or.mpr ⟨fun hd => hv (dvd_mul_of_dvd_left hd _),fun hd => hs (dvd_trans hd hy)⟩
  apply j_residue
  · rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff _ p).not.mpr hn
  obtain ⟨c,he⟩ := h.affine_square
  have ht := (ZMod.natCast_eq_zero_iff (Q*W) p).mpr hp'
  have hz := congrArg (fun n : ℤ => (n:ZMod p)) he
  rw [Nat.cast_mul] at ht
  push_cast at hz ⊢
  rw [ht,mul_zero,add_zero] at hz
  refine (isSquare_iff_exists_sq _).mpr ⟨2*M*d^2*X+c*Y,?_⟩
  linear_combination -hz

theorem seed : Pass Q (-((X*Y:ℕ):ℤ)) := by
  intro p hp hq
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : p∣Q*W := dvd_mul_of_dvd_left hq _
  have hs := coprime_free hp (S_T h.f).symm ht
  have hd : ¬p∣d := fun e => hs (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
  have hm : ¬p∣M := fun e => hd (dvd_trans e h.mdiv)
  have hxy : ¬p∣X*Y := fun e => hs (by rw [mul_assoc];exact dvd_mul_of_dvd_right e _)
  have h2 := h.f.places.Tne ht
  have h₂ : (2:ZMod p)≠0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).not.mpr h2)
  have hm' := (ZMod.natCast_eq_zero_iff M p).not.mpr hm
  have hd' := (ZMod.natCast_eq_zero_iff d p).not.mpr hd
  apply j_residue
  · rw [Int.cast_neg,Int.cast_natCast]
    exact neg_ne_zero.mpr ((ZMod.natCast_eq_zero_iff _ p).not.mpr hxy)
  obtain ⟨-,θ,he,hsq⟩ := h.probe p hq
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hsq
  refine (isSquare_iff_exists_sq _).mpr ⟨r*Y/(2*M*d),?_⟩
  push_cast
  field_simp
  linear_combination -(2:ZMod p)*M*Y*he + (Y:ZMod p)^2*hr

theorem table : Table d X Y Q W U V R m :=
  ⟨h.f,h.xp,h.yp,h.wp,h.rd,h.gamma,h.delta,h.seed,h.wsign,h.usign⟩

theorem arithmetic (probes : Probes d Q G) :
    (∃ b : ℚ, b<0 ∧ AllB m b) ∧ SmallD m ∧ SmallB m ∧
    Finite (Classes m) ∧ Nat.card (Classes m)=8 :=
  ⟨h.table.negative,h.table.smallD probes,h.table.smallB probes,h.table.eight probes⟩


/-- The upper endpoint is automatic from the arithmetic identities. -/
theorem shape (h14 : 13*Y<U) :
    ∃ t : ℚ, t=((U:ℚ)+Y)/Y ∧ 14<t ∧ t<K ∧
      (1-m)*(t-1)*(K-t)=16*t := by
  have hy : 0<(Y:ℚ) := by exact_mod_cast h.yp.pos
  have hu : 0<(U:ℚ) := by exact_mod_cast h.f.up.pos
  have hv : 0<(V:ℚ) := by exact_mod_cast h.f.vp.pos
  have hm : 0<(M:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (nat_nonzero h.dOdd) h.mdiv)
  have eu : (U:ℚ)+Y=2*M*d^2*X := by exact_mod_cast h.ueq
  have ev : (V:ℚ)+d^2*X=k*Y := by exact_mod_cast h.veq
  have ek : (K:ℚ)=2*M*k := by exact_mod_cast h.weight
  let t := ((U:ℚ)+Y)/Y
  have e₁ : t-1=(U:ℚ)/Y := by unfold t;field_simp;ring
  have e₂ : K-t=(2:ℚ)*M*V/Y := by
    unfold t
    rw [eu,ek]
    field_simp
    linear_combination -ev
  refine ⟨t,rfl,?_,?_,?_⟩
  · have ht : (13:ℚ)*Y<U := by exact_mod_cast h14
    exact (lt_div_iff₀ hy).mpr (by linarith)
  · exact sub_pos.mp (e₂.symm ▸ (show (0:ℚ)<2*M*V/Y by positivity))
  rw [e₁,e₂,h.f.lval]
  unfold t
  rw [eu]
  push_cast
  field_simp

/-- A single, arithmetically chosen soluble-everywhere intersection remains.
Its rational solubility is explicitly equivalent to the required negative
point and to rational solubility of every locally soluble split pair. -/
theorem frontier (probes : Probes d Q G) (h14 : 13*Y<U) {ε : ℚ} (he : m<ε) :
    ∃ t b : ℚ, 14<t ∧ t<K ∧ 0 < m ∧ m<ε ∧ (1-m)*(t-1)*(K-t)=16*t ∧
    b<0 ∧ Every m 1 b ∧ Finite (Classes m) ∧ Nat.card (Classes m)=8 ∧
    (Cover m 1 b ↔ ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2)) ∧
    (Cover m 1 b ↔ ∀ a c : ℚ, a≠0 → c≠0 → Every m a c → Cover m a c) := by
  obtain ⟨t,-,hl,hr,ht⟩ := h.shape h14
  obtain ⟨b,hb,hx⟩ := h.table.negative
  obtain ⟨hf,hno⟩ := h.table.eight probes
  have hloc := (every_one_iff hb.ne h.f.positive.2.ne).mpr hx
  have hp : Cover m 1 b ↔ ∃ x y : ℚ, x<0 ∧ y^2=x*(x^2+2*(1+m)*x+(1-m)^2) :=
    ⟨negative_of_cover hb h.f.positive.2.ne,fun hpoint =>
      (h.table.split_iff probes).mpr hpoint 1 b one_ne_zero hb.ne hloc⟩
  exact ⟨t,b,hl,hr,h.f.positive.1,he,ht,hb,hloc,hf,hno,hp,hp.trans (h.table.split_iff probes).symm⟩

end Input
end DotsSelected
#print axioms DotsSelected.Input.usign
#print axioms DotsSelected.Input.wsign
#print axioms DotsSelected.Input.affine_square
#print axioms DotsSelected.Input.delta
#print axioms DotsSelected.Input.seed
#print axioms DotsSelected.Input.table
#print axioms DotsSelected.Input.arithmetic
#print axioms DotsSelected.Input.frontier
