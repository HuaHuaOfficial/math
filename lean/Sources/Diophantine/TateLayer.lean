import DotsEvaluationPlane

/-! CP180. Integral congruence calculations for 2×2 matrices.
A layer records the first possibly nonzero coefficient, not the
claim that this coefficient is itself nonzero. -/
noncomputable section
namespace DotsCurve.TateImage
open Matrix Evaluation
abbrev T := M ℤ_[2]
abbrev F := M (ZMod 2)
def red : T →+* F := PadicInt.toZMod.mapMatrix
def Near (n : ℕ) (A : T) := ∃ X : T, A = 1 + (2:ℤ_[2])^n • X
def Layer (n : ℕ) (A : T) (x : F) :=
  ∃ X : T, A = 1 + (2:ℤ_[2])^n • X ∧ red X = x

variable {n : ℕ} {A B : T} {x y : F}

theorem red_smul (a : ℤ_[2]) (X : T) :
    red (a • X) = PadicInt.toZMod a • red X := by
  ext i j
  simp [red,RingHom.mapMatrix_apply,smul_eq_mul]

theorem red_even (hn : 0 < n) (X : T) : red ((2:ℤ_[2])^n • X) = 0 := by
  rw [red_smul,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,zero_pow hn.ne',zero_smul]

theorem red_div {X : T} (h : red X = 0) : ∃ Y : T, X = (2:ℤ_[2]) • Y := by
  have he (i j : Fin 2) : (2:ℤ_[2]) ∣ X i j := by
    rw [←Ideal.mem_span_singleton,←show IsLocalRing.maximalIdeal ℤ_[2] =
      Ideal.span {(2:ℤ_[2])} by simpa only [Nat.cast_ofNat] using PadicInt.maximalIdeal_eq_span_p (p:=2),
      ←PadicInt.ker_toZMod,RingHom.mem_ker]
    exact congrArg (fun C : F => C i j) h
  choose f hf using he
  exact ⟨Matrix.of f,Matrix.ext fun i j => hf i j⟩

theorem near_one (n : ℕ) : Near n 1 := ⟨0,by simp⟩

theorem near_mul (a : ℤ_[2]) (X Y : T) :
    (1 + a • X) * (1 + a • Y) = 1 + a • (X + Y + a • (X * Y)) := by
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_add,smul_add]
  abel

theorem Near.red_eq (h : Near n A) (hn : 0 < n) : red A = 1 := by
  obtain ⟨X,rfl⟩ := h
  rw [map_add,map_one,red_even hn,add_zero]

theorem Near.mul (ha : Near n A) (hb : Near n B) : Near n (A*B) := by
  obtain ⟨X,rfl⟩ := ha
  obtain ⟨Y,rfl⟩ := hb
  exact ⟨_,near_mul _ X Y⟩

theorem Layer.mul (ha : Layer n A x) (hb : Layer n B y) (hn : 0 < n) :
    Layer n (A*B) (x+y) := by
  obtain ⟨X,rfl,rfl⟩ := ha
  obtain ⟨Y,rfl,rfl⟩ := hb
  exact ⟨_,near_mul _ X Y,by rw [map_add,map_add,red_even hn,add_zero]⟩

theorem Layer.pow (h : Layer n A x) (hn : 0 < n) (m : ℕ) :
    Layer n (A^m) ((m:ZMod 2) • x) := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    exact ih.mul h hn

theorem layer_sq (X : T) (n : ℕ) :
    (1 + (2:ℤ_[2])^(n+1) • X)^2 =
      1 + (2:ℤ_[2])^(n+2) • (X + (2:ℤ_[2])^n • (X * X)) := by
  rw [pow_two,near_mul,pow_succ 2 (n+1),mul_smul,smul_add,two_smul]
  simp only [pow_succ,mul_smul,two_smul,smul_add]
  abel

theorem Layer.square (h : Layer n A x) (hn : 2 ≤ n) : Layer (n+1) (A^2) x := by
  obtain ⟨X,rfl,rfl⟩ := h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  refine ⟨_, layer_sq X m,?_⟩
  rw [map_add,red_even (by omega : 0 < m),add_zero]

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.Layer.square
#print axioms DotsCurve.TateImage.red_div