import ReciprocalSums.Arithmetic.Jacobi
import ReciprocalSums.Diophantine.Two

/-!
# The dyadic squareclass quotient and its three characters

The three bits record valuation parity and two independent characters
of the unit modulo eight. Their joint kernel is exactly the squares.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Scalar
open ReciprocalSums.HilbertSymbols

abbrev Slots := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)
def slot (u v w : ZMod 2) : Slots := Multiplicative.ofAdd (u,v,w)

theorem square_of_one_mod_eight {u : ℤ_[2]} (h : PadicInt.toZModPow 3 u=1) :
    IsSquare (u:ℚ_[2]) := by
  have hd : u-1 ∈ Ideal.span {((2:ℕ):ℤ_[2])^3} := by
    rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_one,h,sub_self]
  have hh := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr hd
  have he : ‖(u:ℚ_[2])-1‖ < (1/4:ℝ) := by
    rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one] at hh
    norm_num at hh
    linarith
  obtain ⟨r,hr⟩ := FiveTermTwo.square_close he
  exact (isSquare_iff_exists_sq _).mpr ⟨r,hr.symm⟩

theorem square_of_bits {x : ℚ_[2]} (hx : x≠0) (ho : ord x=0)
    (he : eps x=0) (hw : omg x=0) : IsSquare x := by
  have hd := (by decide : ∀ z : ZMod 8, IsUnit z → e₄ z=0 → e₈ z=0 → z=1)
    _ (digit8_unit hx) he hw
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (square_of_one_mod_eight hd)
  have h2 : (2:ℤ) ∣ x.valuation := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x.valuation 2).mp ho
  obtain ⟨n,hn⟩ := h2
  refine (isSquare_iff_exists_sq _).mpr ⟨u*(2:ℚ_[2])^n,?_⟩
  rw [mul_pow,←hu,coe_part,hn,Nat.cast_ofNat,←zpow_natCast,
      ←zpow_mul,Nat.cast_ofNat,mul_comm n,zpow_neg]
  field_simp

def bits : ℚ_[2]ˣ →* Slots where
  toFun x := slot (ord (x:ℚ_[2])) (eps (x:ℚ_[2])) (omg (x:ℚ_[2]))
  map_one' := by
    have he := eps_mul (one_ne_zero : (1:ℚ_[2])≠0) one_ne_zero
    have hw := omg_mul (one_ne_zero : (1:ℚ_[2])≠0) one_ne_zero
    rw [one_mul] at he hw
    rw [Units.val_one,ord_unit (by simp),left_eq_add.mp he,left_eq_add.mp hw]
    rfl
  map_mul' x y := by
    rw [Units.val_mul,ord_mul x.ne_zero y.ne_zero,eps_mul x.ne_zero y.ne_zero,
        omg_mul x.ne_zero y.ne_zero]
    rfl

theorem bits_ker (x : ℚ_[2]ˣ) : bits x=1 ↔ IsSquare (x:ℚ_[2]) := by
  constructor
  · intro h
    change Multiplicative.ofAdd (ord (x:ℚ_[2]),eps (x:ℚ_[2]),omg (x:ℚ_[2]))=1 at h
    have hi := congrArg Multiplicative.toAdd h
    change (ord (x:ℚ_[2]),eps (x:ℚ_[2]),omg (x:ℚ_[2]))=(0,0,0) at hi
    rw [Prod.mk.injEq,Prod.mk.injEq] at hi
    exact square_of_bits x.ne_zero hi.1 hi.2.1 hi.2.2
  rintro ⟨r,hr⟩
  have hn : r≠0 := by intro he;apply x.ne_zero;rw [hr,he,mul_zero]
  change slot (ord (x:ℚ_[2])) (eps (x:ℚ_[2])) (omg (x:ℚ_[2]))=1
  rw [hr,ord_mul hn hn,eps_mul hn hn,omg_mul hn hn,twice,twice,twice]
  rfl

end ReciprocalSums.Arithmetic.Scalar
