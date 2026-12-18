import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Convert
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Split descent over any field, with the two roots in the indicated
order. The first two slots have the same convention as CrossX.Image.
The affine chart still contains the three finite branch points. -/

namespace DotsLift.CrossPrime
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : Type*} [Field k]

def SplitChart (α β x y : k) : Prop :=
  (IsSquare x ∧ IsSquare y) ∨
  ∃ z i j l : k, z = x*i^2 ∧ z-α = y*j^2 ∧ z-β = x*y*l^2

def RawReading (α β z d : k) : Prop :=
  (z=1 ∧ d=1) ∨
  (z=α*β ∧ d= -α) ∨
  (z=α ∧ d=α*(α-β)) ∨
  (z=β ∧ d= -(α-β)) ∨
  (z≠0 ∧ d≠0 ∧ d=z-α ∧ ∃ v : k, v^2=z*(z-α)*(z-β))

variable {α β x y z d : k}

theorem RawReading.nonzero (h : RawReading α β z d)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) : z ≠ 0 ∧ d ≠ 0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hz,hd,_⟩
  · exact ⟨one_ne_zero,one_ne_zero⟩
  · exact ⟨mul_ne_zero ha hb,neg_ne_zero.mpr ha⟩
  · exact ⟨ha,mul_ne_zero ha (sub_ne_zero.mpr hab)⟩
  · exact ⟨hb,neg_ne_zero.mpr (sub_ne_zero.mpr hab)⟩
  · exact ⟨hz,hd⟩

namespace SplitChart

theorem unit (α β : k) : SplitChart α β 1 1 := Or.inl ⟨IsSquare.one,IsSquare.one⟩

theorem ratio {t : k} (hx : x ≠ 0) (he : z = x*t^2) : IsSquare (z/x) := by
  rw [he,mul_div_cancel_left₀ _ hx]
  exact IsSquare.sq _

theorem unpack (hx : x ≠ 0) (h : IsSquare (z/x)) : ∃ i : k, z = x*i^2 := by
  obtain ⟨i,hi⟩ := (isSquare_iff_exists_sq _).mp h
  exact ⟨i,((div_eq_iff hx).mp hi).trans (mul_comm _ _)⟩

theorem at_point (hx : x ≠ 0) (hy : y ≠ 0) (h₁ : IsSquare (z/x))
    (h₂ : IsSquare ((z-α)/y)) (h₃ : IsSquare ((z-β)/(x*y))) :
    SplitChart α β x y := by
  obtain ⟨i,hi⟩ := unpack hx h₁
  obtain ⟨j,hj⟩ := unpack hy h₂
  obtain ⟨l,hl⟩ := unpack (mul_ne_zero hx hy) h₃
  exact Or.inr ⟨z,i,j,l,hi,hj,hl⟩

theorem to_reading (h : SplitChart α β x y) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ z d : k, RawReading α β z d ∧ IsSquare (z/x) ∧ IsSquare (d/y) := by
  rcases h with ⟨hx',hy'⟩|⟨z,i,j,l,hi,hj,hl⟩
  · exact ⟨1,1,Or.inl ⟨rfl,rfl⟩,IsSquare.one.div hx',IsSquare.one.div hy'⟩
  by_cases hz : z = 0
  · subst hz
    rw [zero_sub] at hj hl
    refine ⟨α*β,-α,Or.inr (Or.inl ⟨rfl,rfl⟩),ratio (t:=y*j*l) hx ?_,ratio hy hj⟩
    rw [← neg_mul_neg α β,hj,hl]
    ring
  by_cases hza : z = α
  · rw [hza] at hi hl
    refine ⟨α,α*(α-β),Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      ratio hx hi,ratio (t:=x*i*l) hy ?_⟩
    calc
      α * (α-β) = (x*i^2) * (x*y*l^2) := congrArg₂ (· * ·) hi hl
      _ = y*(x*i*l)^2 := by ring
  refine ⟨z,z-α,Or.inr (Or.inr (Or.inr (Or.inr
    ⟨hz,sub_ne_zero.mpr hza,rfl,x*y*i*j*l,?_⟩))),ratio hx hi,ratio hy hj⟩
  rw [hj,hl,hi]
  ring

theorem of_reading (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) (hr : RawReading α β z d)
    (h₁ : IsSquare (z/x)) (h₂ : IsSquare (d/y)) : SplitChart α β x y := by
  obtain ⟨hz,hd⟩ := hr.nonzero ha hb hab
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hzα,rfl⟩|⟨hzβ,rfl⟩|⟨_,_,rfl,v,hv⟩
  · left
    exact ⟨by simpa using IsSquare.one.div h₁,by simpa using IsSquare.one.div h₂⟩
  · apply at_point (z:=0) hx hy (by simp) (by simpa using h₂)
    convert (h₁.mul h₂).div (IsSquare.sq α) using 1
    field_simp <;> ring
  · rw [hzα] at h₁
    apply at_point (z:=α) hx hy h₁ (by simp)
    convert (h₁.mul h₂).div (IsSquare.sq α) using 1
    field_simp <;> ring
  · rw [hzβ] at h₁
    exact at_point (z:=β) hx hy h₁ (by simpa [neg_sub] using h₂) (by simp)
  · apply at_point (z:=z) hx hy h₁ h₂
    have hs : IsSquare ((z-β)/(x*y)) := by
      have he : (z-β)/(x*y) = (z/x * ((z-α)/y)) * (v/(z*(z-α)))^2 := by
        rw [div_pow,hv]
        field_simp <;> ring
      rw [he]
      exact (h₁.mul h₂).mul (IsSquare.sq _)
    exact hs

theorem iff_reading (hx : x ≠ 0) (hy : y ≠ 0)
    (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    SplitChart α β x y ↔
      ∃ z d : k, RawReading α β z d ∧ IsSquare (z/x) ∧ IsSquare (d/y) := by
  refine ⟨fun h => h.to_reading hx hy,?_⟩
  rintro ⟨z,d,hr,h₁,h₂⟩
  exact of_reading hx hy ha hb hab hr h₁ h₂

theorem torsionA (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    SplitChart α β α (α*(α-β)) := by
  have h := mul_ne_zero ha (sub_ne_zero.mpr hab)
  exact of_reading (z:=α) (d:=α*(α-β)) ha h ha hb hab
    (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) (by rw [div_self ha]; exact IsSquare.one)
    (by rw [div_self h]; exact IsSquare.one)

theorem torsionB (ha : α ≠ 0) (hb : β ≠ 0) (hab : α ≠ β) :
    SplitChart α β β (-(α-β)) := by
  have h := neg_ne_zero.mpr (sub_ne_zero.mpr hab)
  exact of_reading (z:=β) (d:=-(α-β)) hb h ha hb hab
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))) (by rw [div_self hb]; exact IsSquare.one)
    (by rw [div_self h]; exact IsSquare.one)

#print axioms iff_reading
#print axioms torsionA
#print axioms torsionB
end SplitChart
end DotsLift.CrossPrime
