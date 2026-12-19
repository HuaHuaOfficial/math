import ReciprocalSums.SimultaneousPrimes.CrossEuclid
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One Pell ray in an arbitrary prepared progression. No uniformity
    in the coefficients is required. The integral centre (r,s)=(1,4)
    is fixed for the whole K>25 range. -/
namespace ReciprocalSums.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem pell (n : ℕ) : ∃ v w : ℤ, (n:ℤ)+1 ≤ v ∧ v ≤ w ∧
    (∃ z : ℤ, w = 2*z+1) ∧ 3*v^2-2*w^2=1 := by
  induction n with
  | zero => exact ⟨1,1,by decide,le_rfl,⟨0,by decide⟩,by decide⟩
  | succ n ih =>
    obtain ⟨v,w,hv,hw,⟨z,hz⟩,he⟩ := ih
    refine ⟨5*v+4*w,6*v+5*w,by omega,by omega,⟨3*v+5*z+2,by omega⟩,?_⟩
    rw [show 3*(5*v+4*w)^2-2*(6*v+5*w)^2 = 3*v^2-2*w^2 by ring]
    exact he

private theorem bounded_error {F G L : ℤ}
    (hl : 1+|F|+|G| ≤ L) :
    0 ≤ L^2+F*L+G ∧ L^2+F*L+G ≤ 2*L^2 := by
  have h₁ : 1 ≤ L := by linarith [abs_nonneg F,abs_nonneg G]
  have hl' : 0 ≤ L := by omega
  have h := mul_le_mul_of_nonneg_right hl hl'
  have hu := mul_le_mul_of_nonneg_right (le_abs_self F) hl'
  have hd := mul_le_mul_of_nonneg_right (neg_le_abs F) hl'
  have hg := mul_le_mul_of_nonneg_left h₁ (abs_nonneg G)
  constructor
  · linarith only [h,hd,hg,neg_le_abs G,hl']
  · linarith only [h,hu,hg,le_abs_self G,hl']

private theorem big_scale {D L a E : ℤ}
    (hD : 0 < D) (hl : 0 < L) (ha : 100*D*L ≤ a) (he : E ≤ 2*L^2) :
    100*D*E ≤ a^2 := by
  have ht : 200*D ≤ (100*D)^2 := by nlinarith [show 1 ≤ D by omega]
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg L)
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 100*D by omega)
  have h₃ := mul_self_le_mul_self (show 0 ≤ 100*D*L by positivity) ha
  linarith only [h₁,h₂,h₃]

private theorem margin {D a b E : ℤ} (hD : 0 < D)
    (ha : 0 < a) (he : E = 3*a^2-2*b^2) (he₀ : 0 ≤ E) (he₁ : 100*D*E ≤ a^2) :
    a < b ∨ b ≤ 0 := by
  by_cases hb : b ≤ 0
  · exact Or.inr hb
  left
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) he₀
  have hpos : 0 < a^2 := by positivity
  by_contra h
  have hsq := mul_self_le_mul_self (show 0 ≤ b by omega) (le_of_not_gt h)
  linarith only [he,hx,he₁,hpos,hsq]

private theorem positive {A D a b E : ℤ} (hD : 0 < D) (hK : 25*D < A)
    (ha : 0 < a) (he : E = 3*a^2-2*b^2) (he₀ : 0 ≤ E) (he₁ : 100*D*E ≤ a^2) :
    0 < 3*a^4*(b^2-a^2)*(A-25*D) - 4*D*(2*a^2+b^2)*E^2 := by
  have hx := mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) he₀
  have hu : 2*a^2+b^2 ≤ 4*a^2 := by linarith [sq_nonneg a]
  have hb : a^2 ≤ 4*(b^2-a^2) := by linarith only [he,hx,he₁,he₀]
  have he₂ := mul_le_mul_of_nonneg_right he₁ he₀
  have he₃ := mul_le_mul_of_nonneg_left (show E ≤ a^2 by linarith) (sq_nonneg a)
  have he₄ : 100*D*E^2 ≤ a^4 := by linarith only [he₂,he₃]
  have hu' := mul_le_mul_of_nonneg_right hu (show 0 ≤ D*E^2 by positivity)
  have he' := mul_le_mul_of_nonneg_left he₄ (sq_nonneg a)
  have hb' := mul_le_mul_of_nonneg_left hb (show 0 ≤ a^4 by positivity)
  have hb₀ : 0 ≤ b^2-a^2 := by linarith only [hb,sq_nonneg a]
  have ht := mul_le_mul_of_nonneg_left (show 1 ≤ A-25*D by omega)
    (show 0 ≤ a^4*(b^2-a^2) by positivity)
  linarith only [hu',he',hb',ht,show 0 < a^6 by positivity]

private theorem bezout {a₀ v w L z : ℤ} (ha₀ : a₀ % 2 = 1)
    (hL : L=(a₀*w-4*v)*z) : IsCoprime (a₀+v*L) (4+w*L) := by
  obtain ⟨l,hl⟩ : ∃ l : ℤ, a₀=2*l+1 := ⟨a₀/2,by omega⟩
  refine ⟨a₀*(1-v*z*w)+l*(l+1)*w^2*z,a₀*v^2*z-l*(l+1)*(1+v*z*w),?_⟩
  rw [hL,hl]
  ring

theorem Ladder.reach {R : ℤ → ℤ → Prop} {A D : ℤ} (hD : 0 < D)
    (hK : 25*D < A) (hlad : Ladder R) (hodd : ∀ a b, R a b → a % 2 = 1) :
    ∃ a b : ℤ, R a b ∧ 0 < a ∧ a < b ∧ IsCoprime a b ∧
      0 < 3*a^4*(b^2-a^2)*(A-25*D) - 4*D*(2*a^2+b^2)*(3*a^2-2*b^2)^2 := by
  obtain ⟨m,a₀,hm,hR⟩ := hlad
  have h₀ := hodd a₀ 4 (hR _ _ (Int.ModEq.refl _) (Int.ModEq.refl _))
  obtain ⟨v,w,hv,hw,⟨z,hz⟩,hp⟩ := pell (100*D).toNat
  have hv' : 100*D+1 ≤ v := by omega
  let d := a₀*w-4*v
  have hd : d ≠ 0 := by
    obtain ⟨l,hl⟩ : ∃ l : ℤ, a₀=2*l+1 := ⟨a₀/2,by omega⟩
    have he : d=2*(2*l*z+l+z-2*v)+1 := by dsimp [d]; rw [hl,hz]; ring
    omega
  let F := 6*a₀*v - 16*w
  let G := 3*a₀^2 - 32
  let M := 1+|a₀|+|F|+|G|
  let L := (m:ℤ)*d^2*M
  have hM : 0 < M := by dsimp [M]; positivity
  have hL₀ : M ≤ L := by
    have hd' : 0 < (m:ℤ)*d^2 := by positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (show 1 ≤ (m:ℤ)*d^2 by omega) hM.le
  have hL : 0 < L := hM.trans_le hL₀
  have ha : 100*D*L ≤ a₀+v*L := by
    dsimp [M] at hL₀
    linarith only [mul_le_mul_of_nonneg_right hv' hL.le,hL₀,
      abs_nonneg F,abs_nonneg G,neg_le_abs a₀]
  have ha₁ := lt_of_lt_of_le (show 0 < 100*D*L by positivity) ha
  have hb₁ : 0 < 4+w*L := by
    have hw' : 0 < w := by omega
    positivity
  have heq : L^2+F*L+G=3*(a₀+v*L)^2-2*(4+w*L)^2 := by
    dsimp [F,G]
    calc
      _ = (3*v^2-2*w^2)*L^2+(6*a₀*v-16*w)*L+(3*a₀^2-32) := by rw [hp,one_mul]
      _ = _ := by ring
  have he := bounded_error (F:=F) (G:=G) (L:=L)
    (by dsimp [M] at hL₀; linarith only [hL₀,abs_nonneg a₀])
  rw [heq] at he
  have he' := big_scale hD hL ha he.2
  have hmL : (m:ℤ) ∣ L := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  refine ⟨_,_,hR (a₀+v*L) (4+w*L) ?_ ?_,ha₁,
    (margin (b:=4+w*L) hD ha₁ rfl he.1 he').resolve_right hb₁.not_ge,
    bezout (z:=(m:ℤ)*d*M) h₀ ?_,positive (b:=4+w*L) hD hK ha₁ rfl he.1 he'⟩
  · exact Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hmL _)
  · exact Int.add_modEq_left_iff.mpr (dvd_mul_of_dvd_right hmL _)
  · dsimp only [L,d]
    ring

end ReciprocalSums.CrossPrime.Prepare
