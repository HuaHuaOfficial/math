import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The four private roots and the discriminant root for the simultaneous-prime construction.
This part works over any field away from the common guard. -/
namespace ReciprocalSums.CrossPrime.Prepare
set_option autoImplicit false
set_option maxHeartbeats 1250000

inductive Ink
  | B | J | I | H | rad

variable {F : Type*} [CommRing F]

def boxB (u t : F) := t-u
def boxC (u t : F) := t+3*u
def boxJ (A D u t : F) := u*boxB u t*A-boxC u t*t*D
def boxI (A D u t : F) := boxB u t*A-boxC u t*D
def boxH (A D u t : F) := boxB u t*A-(5*t-u)*D
def boxL (A D u t : F) := -(A+D)*u^2+t*(A+3*D)*u-6*D*t^2
def boxR (A D u t : F) := (boxL A D u t)^2-4*A*D*(boxB u t)^4

def fence (A D : F) := 2*A*D*(A-D)*(A+3*D)*(A-4*D)*(A-5*D)*(A-9*D)*(A-25*D)

def core (A D x b : F) : Ink → F
  | .B => boxB (x^2) (b^2)
  | .J => boxJ A D (x^2) (b^2)
  | .I => boxI A D (x^2) (b^2)
  | .H => boxH A D (x^2) (b^2)
  | .rad => boxR A D (x^2) (b^2)

def amp (x : F) : Ink → F
  | .I => x^2
  | .rad => x^4
  | _ => 1

def shield (A D x b : F) (i : Ink) : F :=
  let B := core A D x b .B
  let C := boxC (x^2) (b^2)
  let J := core A D x b .J
  let I := x^2 * core A D x b .I
  let H := core A D x b .H
  match i with
  | .B => A*D*x*b*C*J*I*H
  | .J => A*D*x*b*B*C*I*H
  | .I => A*D*x*b*B*C*J*H
  | .H => A*D*x*b*B*C*J*I
  | .rad => 1

def tang (A D x b : F) : Ink → F
  | .B => -2*x
  | .J => 2*x*(b^2*(A-3*D)-2*A*x^2)
  | .I => -2*x*(A+3*D)
  | .H => -2*x*(A-D)
  | .rad => 4*x*(boxL A D (x^2) (b^2) *
      (-2*(A+D)*x^2+b^2*(A+3*D))+8*A*D*(boxB (x^2) (b^2))^3)

section Field
variable {L : Type*} [Field L] {A D u t : L}

private theorem rad_simple (hf : fence A D ≠ 0) (ht : t ≠ 0)
    (hr : boxR A D u t = 0) :
    u ≠ 0 ∧ boxL A D u t * (-2*(A+D)*u+t*(A+3*D))+8*A*D*(boxB u t)^3 ≠ 0 := by
  simp only [fence,mul_ne_zero_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₂,hA⟩,hD⟩,h₁⟩,_⟩,_⟩,_⟩,h₉⟩,h₂₅⟩ := hf
  have h₄ : (4:L) ≠ 0 := by rw [show (4:L)=2^2 by ring]; exact pow_ne_zero _ h₂
  have hu : u ≠ 0 := by
    intro hu
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₄) hD) h₉) (pow_ne_zero 4 ht)
    subst u
    simp only [boxR,boxL,boxB] at hr
    linear_combination hr
  have hb : boxB u t ≠ 0 := by
    intro hb
    have he : t=u := sub_eq_zero.mp hb
    subst u
    apply pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₄) hD) (pow_ne_zero 2 ht))
    simp only [boxR,boxL,boxB] at hr
    linear_combination hr
  have hl : boxL A D u t ≠ 0 := by
    intro hl
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero h₄ hA) hD) (pow_ne_zero 4 hb)
    rw [boxR,hl] at hr
    linear_combination -hr
  refine ⟨hu,?_⟩
  intro hd
  have heta : (A-D)*u=t*(A-9*D) := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero ht hl)
    simp only [boxR,boxL,boxB] at hd hr ⊢
    linear_combination -(t-u)*hd - 2*hr
  have hcrit : (A-D)^4*boxR A D u t =
      (-(A+D)*((A-D)*u)^2 + t*(A+3*D)*(A-D)*((A-D)*u)-6*D*t^2*(A-D)^2)^2 -
        4*A*D*(t*(A-D)-((A-D)*u))^4 := by
    unfold boxR boxL boxB
    ring
  rw [heta,hr,mul_zero] at hcrit
  have h₁₆ : (16:L) ≠ 0 := by rw [show (16:L)=2^4 by ring]; exact pow_ne_zero _ h₂
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    h₁₆ (pow_ne_zero 4 ht)) (pow_ne_zero 2 hD)) (pow_ne_zero 2 h₁)) h₉) h₂₅
  linear_combination -hcrit

private theorem disjoint (hf : fence A D ≠ 0) (ht : t ≠ 0) :
    (u = 0 → boxB u t ≠ 0 ∧ boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0) ∧
    (boxB u t = 0 → boxC u t ≠ 0 ∧ boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0) ∧
    (boxC u t = 0 → boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0) ∧
    (boxI A D u t = 0 → boxJ A D u t ≠ 0 ∧ boxH A D u t ≠ 0) ∧
    (boxH A D u t = 0 → boxJ A D u t ≠ 0) := by
  simp only [fence,mul_ne_zero_iff] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₂,hA⟩,hD⟩,h₁⟩,_⟩,hf₄⟩,hf₅⟩,_⟩,_⟩ := hf
  have h₄ : (4:L) ≠ 0 := by rw [show (4:L)=2^2 by ring]; exact pow_ne_zero _ h₂
  have h₀ : u = 0 → boxB u t ≠ 0 ∧ boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0 := by
    rintro rfl
    rw [show boxJ A D 0 t = -(t*t*D) by unfold boxJ boxB boxC; ring,
        show boxI A D 0 t = t*(A-D) by unfold boxI boxB boxC; ring,
        show boxH A D 0 t = t*(A-5*D) by unfold boxH boxB; ring]
    exact ⟨by simpa only [boxB,sub_zero] using ht,
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ht ht) hD),
      mul_ne_zero ht h₁,mul_ne_zero ht hf₅⟩
  have hB : boxB u t = 0 → boxC u t ≠ 0 ∧ boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0 := by
    intro hb
    have he : t=u := sub_eq_zero.mp hb
    subst u
    rw [show boxC t t=4*t by unfold boxC; ring,
        show boxJ A D t t= -(4*t*t*D) by unfold boxJ boxB boxC; ring,
        show boxI A D t t= -(4*t*D) by unfold boxI boxB boxC; ring,
        show boxH A D t t= -(4*t*D) by unfold boxH boxB; ring]
    exact ⟨mul_ne_zero h₄ ht,neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h₄ ht) ht) hD),
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₄ ht) hD),
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₄ ht) hD)⟩
  have hC : boxC u t = 0 → boxJ A D u t ≠ 0 ∧ boxI A D u t ≠ 0 ∧ boxH A D u t ≠ 0 := by
    intro hc
    have hb : boxB u t ≠ 0 := fun h => (hB h).1 hc
    have hu : u ≠ 0 := by intro he; subst u; simp [boxC,ht] at hc
    refine ⟨?_,?_,?_⟩
    · rw [boxJ,hc,zero_mul,zero_mul,sub_zero]
      exact mul_ne_zero (mul_ne_zero hu hb) hA
    · rw [boxI,hc,zero_mul,sub_zero]
      exact mul_ne_zero hb hA
    · intro hh
      apply mul_ne_zero (mul_ne_zero h₄ ht) hf₄
      unfold boxH boxB at hh
      unfold boxC at hc
      linear_combination 3*hh + (A-D)*hc
  have hI : boxI A D u t = 0 → boxJ A D u t ≠ 0 ∧ boxH A D u t ≠ 0 := by
    intro hi
    have hb : boxB u t ≠ 0 := fun h => (hB h).2.2.1 hi
    have hc : boxC u t ≠ 0 := fun h => (hC h).2.1 hi
    rw [show boxJ A D u t = u*boxI A D u t-boxB u t*boxC u t*D by
       unfold boxJ boxI boxB boxC; ring,
       show boxH A D u t = boxI A D u t-4*boxB u t*D by unfold boxH boxI boxB boxC; ring,
       hi,mul_zero,zero_sub,zero_sub]
    exact ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb hc) hD),
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₄ hb) hD)⟩
  refine ⟨h₀,hB,hC,hI,?_⟩
  intro hh
  have hb : boxB u t ≠ 0 := fun h => (hB h).2.2.2 hh
  rw [show boxJ A D u t = u*boxH A D u t-(boxB u t)^2*D by
     unfold boxJ boxH boxB boxC; ring,hh,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hb) hD)

theorem simple_root {x b : L} {i : Ink} (hf : fence A D ≠ 0)
    (hb : b ≠ 0) (hr : core A D x b i = 0) :
    amp x i ≠ 0 ∧ shield A D x b i ≠ 0 ∧ tang A D x b i ≠ 0 := by
  obtain ⟨h₀,hB,hC,hI,hH⟩ := disjoint (u:=x^2) hf (pow_ne_zero 2 hb)
  have hf' := hf
  simp only [fence,mul_ne_zero_iff] at hf'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₂,hA⟩,hD⟩,h₁⟩,h₃⟩,_⟩,_⟩,h₉⟩,_⟩ := hf'
  cases i with
  | B =>
    have hx : x ≠ 0 := fun h => (h₀ (by rw [h]; ring)).1 hr
    obtain ⟨hc,hj,hi,hh⟩ := hB hr
    simp only [amp,shield,tang,core,mul_ne_zero_iff,neg_ne_zero]
    exact ⟨one_ne_zero,⟨⟨⟨⟨⟨⟨⟨hA,hD⟩,hx⟩,hb⟩,hc⟩,hj⟩,⟨pow_ne_zero 2 hx,hi⟩⟩,hh⟩,h₂,hx⟩
  | J =>
    have hx : x ≠ 0 := fun h => (h₀ (by rw [h]; ring)).2.1 hr
    have hB' : boxB (x^2) (b^2) ≠ 0 := fun h => (hB h).2.1 hr
    have hC' : boxC (x^2) (b^2) ≠ 0 := fun h => (hC h).1 hr
    have hI' : boxI A D (x^2) (b^2) ≠ 0 := fun h => (hI h).1 hr
    have hH' : boxH A D (x^2) (b^2) ≠ 0 := fun h => hH h hr
    have hJ' : b^2*(A-3*D)-2*A*x^2 ≠ 0 := by
      intro h
      apply mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hb) h₁) h₉
      simp only [core,boxJ,boxB,boxC] at hr
      linear_combination (b^2*(A-3*D)-2*A*x^2)*h + 4*A*hr
    simp only [amp,shield,tang,core,mul_ne_zero_iff]
    exact ⟨one_ne_zero,⟨⟨⟨⟨⟨⟨⟨hA,hD⟩,hx⟩,hb⟩,hB'⟩,hC'⟩,⟨pow_ne_zero 2 hx,hI'⟩⟩,hH'⟩,⟨h₂,hx⟩,hJ'⟩
  | I =>
    have hx : x ≠ 0 := fun h => (h₀ (by rw [h]; ring)).2.2.1 hr
    have hB' : boxB (x^2) (b^2) ≠ 0 := fun h => (hB h).2.2.1 hr
    have hC' : boxC (x^2) (b^2) ≠ 0 := fun h => (hC h).2.1 hr
    obtain ⟨hj,hh⟩ := hI hr
    simp only [amp,shield,tang,core,mul_ne_zero_iff,neg_ne_zero]
    exact ⟨pow_ne_zero 2 hx,⟨⟨⟨⟨⟨⟨⟨hA,hD⟩,hx⟩,hb⟩,hB'⟩,hC'⟩,hj⟩,hh⟩,⟨h₂,hx⟩,h₃⟩
  | H =>
    have hx : x ≠ 0 := fun h => (h₀ (by rw [h]; ring)).2.2.2 hr
    have hB' : boxB (x^2) (b^2) ≠ 0 := fun h => (hB h).2.2.2 hr
    have hC' : boxC (x^2) (b^2) ≠ 0 := fun h => (hC h).2.2 hr
    have hI' : boxI A D (x^2) (b^2) ≠ 0 := fun h => (hI h).2 hr
    have hj := hH hr
    simp only [amp,shield,tang,core,mul_ne_zero_iff,neg_ne_zero]
    exact ⟨one_ne_zero,⟨⟨⟨⟨⟨⟨⟨hA,hD⟩,hx⟩,hb⟩,hB'⟩,hC'⟩,hj⟩,⟨pow_ne_zero 2 hx,hI'⟩⟩,⟨h₂,hx⟩,h₁⟩
  | rad =>
    obtain ⟨hu,hd⟩ := rad_simple (u:=x^2) hf (pow_ne_zero 2 hb) hr
    have hx : x ≠ 0 := fun h => hu (by rw [h]; ring)
    have h₄ : (4:L) ≠ 0 := by rw [show (4:L)=2^2 by ring]; exact pow_ne_zero _ h₂
    exact ⟨pow_ne_zero _ hx,one_ne_zero,mul_ne_zero (mul_ne_zero h₄ hx) hd⟩

end Field
end ReciprocalSums.CrossPrime.Prepare
