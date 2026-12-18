import DotsParity

/-!
# Coordinates of local square classes

The parity of the valuation is combined with the residue character of
the unit part. At 2 there are two unit characters, both read modulo 8.
All bits take values in the additive group of the field with two elements.
-/
noncomputable section
namespace AstraHilbert
open scoped NumberTheorySymbols
open DotsParity
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

theorem twice (a : ZMod 2) : a+a=0 := by revert a; decide
theorem bit_sq (a : ZMod 2) : a*a=a := by revert a; decide
theorem bit_neg (a : ZMod 2) : -a=a := by revert a; decide

def ord (x : ℚ_[p]) : ZMod 2 := (x.valuation : ZMod 2)

theorem ord_mul (hx : x≠0) (hy : y≠0) : ord (x*y)=ord x+ord y := by
  rw [ord,Padic.valuation_mul hx hy,Int.cast_add]; rfl

theorem ord_even (hx : Even x.valuation) : ord x=0 := by
  obtain ⟨n,hn⟩ := hx
  rw [ord,hn,Int.cast_add,twice]

theorem ord_odd (hx : Odd x.valuation) : ord x=1 := by
  obtain ⟨n,hn⟩ := hx
  rw [ord,hn,two_mul,Int.cast_add,Int.cast_add,twice,Int.cast_one,zero_add]

theorem val_unit (hx : ‖x‖=1) : x.valuation=0 := by
  have h : x≠0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hp' : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation h,←zpow_zero (p:ℝ)] at hx
  exact neg_eq_zero.mp ((zpow_right_inj₀ (zero_lt_one.trans hp') hp'.ne').mp hx)

theorem val_part_zero (hx : x≠0) :
    (x * (p:ℚ_[p]) ^ (-x.valuation)).valuation=0 := by
  have hp' : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Padic.valuation_mul hx (zpow_ne_zero _ hp'),Padic.valuation_zpow,
    Padic.valuation_p,mul_one,add_neg_cancel]

def part (x : ℚ_[p]) : ℤ_[p] :=
  Padic.lift (x * (p:ℚ_[p]) ^ (-x.valuation))
    ((Padic.norm_le_one_iff_val_nonneg _).mpr (by
      by_cases hx : x=0
      · simp [hx]
      rw [val_part_zero hx]))

theorem coe_part (x : ℚ_[p]) :
    (part x : ℚ_[p])=x * (p:ℚ_[p]) ^ (-x.valuation) := rfl

theorem part_unit (hx : ‖x‖=1) : (part x : ℚ_[p])=x := by
  rw [coe_part,val_unit hx,neg_zero,zpow_zero,mul_one]

theorem norm_part (hx : x≠0) : ‖part x‖=1 := by
  have hp' : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [PadicInt.norm_def,coe_part,
    Padic.norm_eq_zpow_neg_valuation (mul_ne_zero hx (zpow_ne_zero _ hp')),
    val_part_zero hx,neg_zero,zpow_zero]

theorem part_mul (hx : x≠0) (hy : y≠0) : part (x*y)=part x * part y := by
  have hp' : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply PadicInt.ext
  rw [PadicInt.coe_mul,coe_part,coe_part,coe_part,Padic.valuation_mul hx hy,neg_add,
    zpow_add₀ hp']; ring

theorem ord_unit (hx : ‖x‖=1) : ord x=0 := by rw [ord,val_unit hx,Int.cast_zero]

theorem part_uniformizer : part (p:ℚ_[p])=1 := by
  have hn : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  apply PadicInt.ext
  rw [coe_part,Padic.valuation_p,zpow_neg,zpow_one,mul_inv_cancel₀ hn,PadicInt.coe_one]

theorem part_integer (a : ℤ) (ha : ‖(a:ℚ_[p])‖=1) : part (a:ℚ_[p])=(a:ℤ_[p]) := by
  apply PadicInt.ext
  rw [part_unit ha,PadicInt.coe_intCast]

def bit (c : ℤ) : ZMod 2 := if c=1 then 0 else 1

theorem bit_mul {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    bit (a*b)=bit a+bit b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide

def eta (x : ℚ_[p]) : ZMod 2 :=
  bit (quadraticChar (ZMod p) (PadicInt.toZMod (part x)))

theorem residue_ne_zero (hx : x≠0) : PadicInt.toZMod (part x)≠0 :=
  (Sq.mod_unit _).mpr (norm_part hx)

theorem eta_mul (hx : x≠0) (hy : y≠0) : eta (x*y)=eta x+eta y := by
  unfold eta
  rw [part_mul hx hy,map_mul,map_mul]
  exact bit_mul (quadraticChar_dichotomy (residue_ne_zero hx))
    (quadraticChar_dichotomy (residue_ne_zero hy))

theorem eta_nonsquare (hp' : p≠2) (hx : ‖x‖=1) (hs : ¬IsSquare x) : eta x=1 := by
  have hn : x≠0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have h₀ := residue_ne_zero hn
  have h : quadraticChar (ZMod p) (PadicInt.toZMod (part x)) ≠ 1 := by
    intro he
    exact hs (part_unit hx ▸ Sq.of_residue hp' h₀ ((quadraticChar_one_iff_isSquare h₀).mp he))
  exact ite_eq_right h

def digit8 (x : ℚ_[2]) : ZMod 8 := PadicInt.toZModPow 3 (part x)

def e₄ (u : ZMod 8) : ZMod 2 := if u.val % 4=3 then 1 else 0

def e₈ (u : ZMod 8) : ZMod 2 := bit (ZMod.χ₈ u)

def eps (x : ℚ_[2]) : ZMod 2 := e₄ (digit8 x)

def omg (x : ℚ_[2]) : ZMod 2 := e₈ (digit8 x)

section Dyadic
variable {u v : ℚ_[2]}

theorem digit8_unit (hu : u≠0) : IsUnit (digit8 u) :=
  (PadicInt.isUnit_iff.mpr (norm_part hu)).map (PadicInt.toZModPow 3)

theorem digit8_mul (hu : u≠0) (hv : v≠0) : digit8 (u*v)=digit8 u*digit8 v := by
  unfold digit8
  rw [part_mul hu hv,map_mul]

theorem eps_mul (hu : u≠0) (hv : v≠0) : eps (u*v)=eps u+eps v := by
  unfold eps
  rw [digit8_mul hu hv]
  exact (show ∀ a b : ZMod 8, IsUnit a → IsUnit b → e₄ (a*b)=e₄ a+e₄ b by decide)
    _ _ (digit8_unit hu) (digit8_unit hv)

theorem omg_mul (hu : u≠0) (hv : v≠0) : omg (u*v)=omg u+omg v := by
  unfold omg
  rw [digit8_mul hu hv]
  exact (show ∀ a b : ZMod 8, IsUnit a → IsUnit b → e₈ (a*b)=e₈ a+e₈ b by decide)
    _ _ (digit8_unit hu) (digit8_unit hv)

theorem digit8_int (a : ℤ) (ha : ‖(a:ℚ_[2])‖=1) : digit8 (a:ℚ_[2])=(a:ZMod 8) := by
  rw [digit8,part_integer a ha,map_intCast]

theorem digit8_neg_one : digit8 (-1)= -1 := by
  simpa using digit8_int (-1) (by simp)

theorem digit8_two : digit8 2=1 := by
  change PadicInt.toZModPow 3 (part ((2:ℕ):ℚ_[2]))=1
  rw [part_uniformizer,map_one]

end Dyadic
end AstraHilbert
#print axioms AstraHilbert.ord_mul
#print axioms AstraHilbert.eta_mul
#print axioms AstraHilbert.eps_mul
#print axioms AstraHilbert.omg_mul
