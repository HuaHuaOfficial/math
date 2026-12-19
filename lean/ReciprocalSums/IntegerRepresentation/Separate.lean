import ReciprocalSums.IntegerRepresentation.Beacon

/-! Distinct positive samples in this one cone give genuinely distinct
rational parameters. The reduced denominator already recovers both
coordinates. No appeal to counting a primitivity density. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.IntegerRepresentation
open ReciprocalSums.Diophantine.Rectangle ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Raw ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Scaled ReciprocalSums.Count

lemma sorted_prime_factors {U V R S : ℕ} (hu : U.Prime) (hr : R.Prime) (hs : S.Prime)
    (ha : V < U) (hb : S < R) (he : U*V = R*S) : U=R ∧ V=S := by
  have hd : U ∣ R*S := he ▸ dvd_mul_right _ _
  rcases hu.dvd_mul.mp hd with hu'|hu'
  · have e := ((hr.dvd_iff_eq hu.ne_one).mp hu').symm
    subst R
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hu.pos he⟩
  have e := ((hs.dvd_iff_eq hu.ne_one).mp hu').symm
  subst S
  rw [mul_comm R U] at he
  have := Nat.eq_of_mul_eq_mul_left hu.pos he
  omega

lemma reduced_den {W U V : ℕ} (hp : 0<U*V) (hc : W.Coprime (U*V)) :
    ((W:ℚ)/(↑(U*V):ℚ)).den=U*V := by
  have h₁ : (0:ℤ)<↑(U*V) := by exact_mod_cast hp
  have h₂ : Nat.Coprime (W:ℤ).natAbs (↑(U*V):ℤ).natAbs := by simpa only [Int.natAbs_natCast] using hc
  have h := Rat.den_div_eq_of_coprime h₁ h₂
  simp only [Int.cast_natCast,Int.ofNat_inj] at h
  exact h

namespace Window
variable {N : ℕ} (w : Window N)

theorem ribbon_factor {z : ℕ × ℕ} (h : w.RibbonPoint z) :
    ∃ U V : ℕ, U.Prime ∧ V.Prime ∧ V<U ∧ (w.mu z).den=U*V ∧
      U+z.2=z.1 ∧ z.1+w.B*V=K₀ N*z.2 ∧ 13*z.2 < U := by
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy,hc,hw⟩ := h
  obtain ⟨hH,hB⟩ := ribbon_point w.plan.low hc
  have hi : Inside ((x:ℚ)/y) 0 ((x:ℝ)/y) ((y:ℝ)/y) := by
    unfold Inside
    push_cast
    simp [div_self hH.ne']
  have s := weight_to_raw w.raw hx hy hw
  have r := project_witness w.admiss hB hH hi s
  let U := ((x:ℤ)-y).toNat
  let V := (((K₀ N:ℤ)*y-x).toNat / w.B)
  have huZ : (U:ℤ)+y=x := (sub_eq_iff_eq_add.mp s.ueq).symm
  have hu : U + y = x := by rw [← Nat.cast_add] at huZ; exact Int.ofNat_inj.mp huZ
  have hv : x+w.B*V = K₀ N*y := by
    rw [add_comm]
    have hvZ : (w.B:ℤ)*V+x=(K₀ N:ℤ)*y := (sub_eq_iff_eq_add.mp s.veq).symm
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add] at hvZ
    exact Int.ofNat_inj.mp hvZ
  have hB₂ : 2 ≤ w.B := by
    have := w.raw.b0
    unfold B at *
    omega
  have hup : 13*y<U := by
    have hxe : x = w.A*(x/w.A) := s.xeq
    have he : 14*y<x := by rw [hxe];exact r.lower
    omega
  have hvp : V<U := by
    have he : 5*(K₀ N)*y<88*y+5*x := hc.2
    rw [mul_assoc,← hv] at he
    have := Nat.mul_le_mul_right V hB₂
    omega
  refine ⟨U,V,r.up,r.vp,hvp,?_,hu,hv,hup⟩
  exact reduced_den (Nat.mul_pos r.up.pos r.vp.pos) (r.frame w.plan).cpt

theorem den_inj : Set.InjOn (fun z => (w.mu z).den) {z | w.RibbonPoint z} := by
  intro z hz u hu he
  obtain ⟨X,Y,hX,_,hYX,h₁,haz,hbz,_⟩ := w.ribbon_factor hz
  obtain ⟨R,S,hR,hS,hSR,h₂,hau,hbu,_⟩ := w.ribbon_factor hu
  change (w.mu z).den = (w.mu u).den at he
  obtain ⟨rfl,rfl⟩ := sorted_prime_factors hX hR hS hYX hSR (h₁.symm.trans (he.trans h₂))
  have hk := w.plan.low
  have ha : (K₀ N-1)*z.2=X+w.B*Y := by
    rw [Nat.sub_mul,one_mul]
    omega
  have hb : (K₀ N-1)*u.2=X+w.B*Y := by
    rw [Nat.sub_mul,one_mul]
    omega
  have h₃ := Nat.eq_of_mul_eq_mul_left (by omega : 0<K₀ N-1) (ha.trans hb.symm)
  exact Prod.ext (by omega) h₃

theorem curve_inj : Set.InjOn w.mu {z | w.RibbonPoint z} := by
  intro z hz u hu he
  exact w.den_inj hz hu (congrArg Rat.den he)

end Window
end ReciprocalSums.IntegerRepresentation
