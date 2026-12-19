import ReciprocalSums.Diophantine.Raw
import ReciprocalSums.Diophantine.Terminal

/-! An unscaled existence statement on the original plane, and
    the completely formal specialization to the narrow scaled theorem. -/
namespace ReciprocalSums.Diophantine.Rectangle
open ReciprocalSums.Diophantine.FiveTerm ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Terminal
variable {K M k d Q N a b X Y L A B C U V W x : ℕ} {ε t η : ℚ} {H : ℝ}

def RF (K : ℕ) (x y : ℝ) := -x^2+((K:ℝ)-15)*x*y-(K:ℝ)*y^2

def Inside (t η : ℚ) (x y : ℝ) :=
  |x-(t:ℝ)| ≤ (η:ℝ) ∧ |y-1| ≤ (η:ℝ)

def Strict (K : ℕ) (t η : ℚ) : Prop :=
  0<η ∧ ∀ x y : ℝ, Inside t η x y →
      0<y ∧ y<x ∧ x<(K:ℝ)*y ∧ 0<RF K x y

def Band (K : ℕ) (t η ε : ℚ) : Prop :=
  ∀ x y : ℝ, Inside t η x y →
      14*y<x ∧ RF K x y<(ε:ℝ)*(x-y)*((K:ℝ)*y-x)

theorem strict_band (hk : 32≤K) (he : 0<ε) :
    ∃ t η : ℚ, Strict K t η ∧ Band K t η ε := by
  obtain ⟨t,η,hη,hall⟩ := exists_strict_prime_rectangle K ε (by exact_mod_cast hk) he
  refine ⟨t,η,⟨hη,?_⟩,?_⟩
  · intro x y h
    obtain ⟨hy,hl,hr,hf,-⟩ := hall x y h.1 h.2
    push_cast at hr hf
    exact ⟨hy,by linarith,hr,hf⟩
  · intro x y h
    obtain ⟨-,hl,-,-,hs⟩ := hall x y h.1 h.2
    push_cast at hs
    exact ⟨hl,hs⟩

/-- The prime quotients are specified by exact multiplication in ℤ.
    Coefficients A,B,C are the contents of x,Ky-x,F respectively. -/
structure RawPrime (K N L A B C a b x Y X U V W : ℕ) : Prop where
  xc : x ≡ a [MOD L]
  yc : Y ≡ b [MOD L]
  xp : X.Prime
  yp : Y.Prime
  up : U.Prime
  vp : V.Prime
  wp : W.Prime
  apart : [X,Y,U,V,W].Nodup
  outside : N.Coprime (X*Y*U*V*W)
  xeq : x=A*X
  ueq : (x:ℤ)-Y=U
  veq : (K:ℤ)*Y-x=B*(V:ℤ)
  feq : F K x Y=C*(W:ℤ)

/-- Existence only, in the original variables. The rectangle and the finite
    local data are prescribed before H,x,Y and all five primes are chosen. -/
def OriginalP (K : ℕ) : Prop :=
  ∀ N L A B C a b : ℕ, RawLocal K N L A B C a b →
    ∀ t η : ℚ, Strict K t η →
    ∃ H : ℝ, 0<H ∧ ∃ x Y X U V W : ℕ,
      Inside t η ((x:ℝ)/H) ((Y:ℝ)/H) ∧ RawPrime K N L A B C a b x Y X U V W

theorem pull_band (hb : Band K t η ε) (hH : 0<H)
    (hi : Inside t η ((x:ℝ)/H) ((Y:ℝ)/H)) :
    14*Y<x ∧ (F K x Y:ℝ)<(ε:ℝ)*((x:ℝ)-Y)*((K:ℝ)*Y-x) := by
  obtain ⟨hl,hs⟩ := hb _ _ hi
  unfold RF at hs
  have he : RF K x Y < (ε:ℝ)*((x:ℝ)-Y)*((K:ℝ)*Y-x) := by
    unfold RF
    field_simp at hs
    linarith
  constructor
  · field_simp at hl
    exact_mod_cast hl
  unfold F
  push_cast
  unfold RF at he
  linarith

theorem narrow (hr : OriginalP K) : PrimeSelectionScaled K := by
  intro M k d Q N a b h ε he
  obtain ⟨t,η,hrect,hband⟩ := strict_band h.low he
  obtain ⟨H,hH,x,Y,X,U,V,W,hi,s⟩ := hr _ _ _ _ _ _ _ (raw_local h) t η hrect
  obtain ⟨h14,hsmall⟩ := pull_band hband hH hi
  obtain ⟨hbn,han⟩ := weight_nz h
  have hb : (2:ℤ)*M≠0 := by exact_mod_cast hbn
  have hbf : 0<(2:ℝ)*M := by exact_mod_cast Nat.pos_of_ne_zero hbn
  have hx : X ≡ a [MOD N^3] := by
    have hc := s.xc
    rw [s.xeq] at hc
    exact Nat.ModEq.mul_left_cancel' han hc
  have eu : U+Y=scale M d X := by
    change U+Y=Cx M d*X
    rw [← s.xeq]
    exact_mod_cast (show (U:ℤ)+Y=x by linarith [s.ueq])
  have ev : V+d^2*X=k*Y := by
    have hv := s.veq
    rw [s.xeq,h.weight] at hv
    unfold Cx at hv
    push_cast at hv
    have h' : (V:ℤ)+d^2*X=k*(Y:ℤ) := by
      apply mul_left_cancel₀ hb
      linear_combination -hv
    exact_mod_cast h'
  have ew : Q*W+16*d^2*X*Y=U*V := by
    have hf := s.feq
    unfold F at hf
    rw [s.ueq,s.veq,s.xeq] at hf
    unfold Cx at hf
    push_cast at hf
    have h' : (Q:ℤ)*W+16*d^2*X*Y=U*(V:ℤ) := by
      apply mul_left_cancel₀ hb
      linear_combination -hf
    exact_mod_cast h'
  refine ⟨X,Y,U,V,W,hx,s.yc.of_mul_left _,s.xp,s.yp,s.up,s.vp,s.wp,s.apart,
    s.outside,eu,ev,ew,by rw [s.xeq] at h14;exact h14,?_⟩
  have hf : (F K x Y:ℝ)=2*(M:ℝ)*Q*W := by exact_mod_cast s.feq
  have hu : (x:ℝ)-Y=U := by exact_mod_cast s.ueq
  have hv : (K:ℝ)*Y-x=2*(M:ℝ)*V := by exact_mod_cast s.veq
  rw [hf,hu,hv] at hsmall
  have hsm : (Q:ℝ)*W<(ε:ℝ)*(U*V) := by
    apply (mul_lt_mul_iff_right₀ hbf).mp
    linarith
  apply (div_lt_iff₀ (show (0:ℚ)<((U*V:ℕ):ℚ) by exact_mod_cast Nat.mul_pos s.up.pos s.vp.pos)).mpr
  exact_mod_cast hsm

theorem input_of_original
    (hp : ∀ K : ℕ, 32≤K → 4∣K → OriginalP K) : AllPrimeSelections :=
  fun K hk h4 => narrow (hp K hk h4)

theorem threshold_of_original
    (hp : ∀ K : ℕ, 32≤K → 4∣K → OriginalP K) (ht : EightClassTransfer) :
    IsLeast {g : ℕ | Reciprocal.Universal g} 5 :=
  threshold_of_inputs (input_of_original hp) ht

end ReciprocalSums.Diophantine.Rectangle
