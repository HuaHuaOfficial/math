import ReciprocalSums.Frobenius.FrobRadicals
import ReciprocalSums.Arithmetic.TwistedGlobal

/-!
# Passing from residue tests to genuine local fields
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.HilbertSymbols ReciprocalSums.Diophantine.Parity ReciprocalSums.Selmer NumberField

variable {p : ℕ} [hp : Fact p.Prime] {m : ℚ}

theorem part_reduce (hm : ‖(m:ℚ_[p])‖=1) (hd : (m.den:ZMod p)≠0) :
    PadicInt.toZMod (part (m:ℚ_[p]))=(m.num:ZMod p)/m.den := by
  have he : part (m:ℚ_[p])*(m.den:ℤ_[p])=m.num := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_intCast,PadicInt.coe_natCast,part_unit hm]
    exact_mod_cast Rat.mul_den_eq_num m
  rw [eq_div_iff hd]
  simpa only [map_mul,map_natCast,map_intCast] using congrArg PadicInt.toZMod he

theorem part_sub (hm : ‖(m:ℚ_[p])‖=1) (hl : ‖((1-m:ℚ):ℚ_[p])‖=1) :
    PadicInt.toZMod (part ((1-m:ℚ):ℚ_[p]))=1-PadicInt.toZMod (part (m:ℚ_[p])) := by
  have he : part ((1-m:ℚ):ℚ_[p])=1-part (m:ℚ_[p]) := by
    apply PadicInt.ext
    rw [part_unit hl,PadicInt.coe_sub,PadicInt.coe_one,part_unit hm,Rat.cast_sub,Rat.cast_one]
  rw [he,map_sub,map_one]

theorem residue_of_local_square {x : ℤ_[p]} (hx : IsSquare (x:ℚ_[p])) :
    IsSquare (PadicInt.toZMod x) := by
  obtain ⟨y,hy⟩ := (isSquare_iff_exists_sq _).mp hx
  have hn : ‖y‖≤1 := by
    have hu := PadicInt.norm_le_one x
    rw [PadicInt.norm_def,hy,norm_pow] at hu
    nlinarith [norm_nonneg y]
  let z : ℤ_[p] := ⟨y,hn⟩
  have he : x=z^2 := by
    apply PadicInt.ext
    rw [PadicInt.coe_pow]
    exact hy
  rw [he,map_pow]
  exact IsSquare.sq _

theorem local_quartic (hm : ‖(m:ℚ_[p])‖=1)
    (h : ∀ u : ZMod p, u^2=PadicInt.toZMod (part (m:ℚ_[p])) → ¬IsSquare (2*(1+u))) :
    ∀ r : ℚ_[p], r^2=(m:ℚ_[p]) → ¬IsSquare (2*(1+r)) := by
  intro r hr hs
  have hu : ‖r‖=1 := by rw [←hr,norm_pow] at hm;nlinarith [norm_nonneg r]
  have he : (part r)^2=part (m:ℚ_[p]) := by
    apply PadicInt.ext
    rw [PadicInt.coe_pow,part_unit hu,hr,part_unit hm]
  apply h (PadicInt.toZMod (part r)) (by rw [←map_pow,he])
  have hs' : IsSquare (((2*(1+part r)):ℤ_[p]):ℚ_[p]) := by
    rw [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_one,part_unit hu]
    exact hs
  simpa only [map_mul,map_ofNat,map_add,map_one] using residue_of_local_square hs'

variable {K k : Type*} [Field K] [NumberField K] [Field k] [CharP k p]
  {δ : K ≃ₐ[ℚ] K} {ρ : 𝓞 K →+* k} {r s w : K}

theorem frobenius_local (ho : 2<p) (hm : ‖(m:ℚ_[p])‖=1) (hl : ‖((1-m:ℚ):ℚ_[p])‖=1)
    (hd : m.den<p)
    (hr : r^2=(m:K)) (hs : s^2=((1-m:ℚ):K)) (hw : w^2=2*(1+r))
    (h₁ : δ r=r) (h₂ : δ s=s) (h₃ : δ w= -w)
    (hf : ∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) :
    IsSquare (m:ℚ_[p]) ∧ IsSquare ((1-m:ℚ):ℚ_[p]) ∧
      (∀ u : ℚ_[p], u^2=(m:ℚ_[p]) → ¬IsSquare (2*(1+u))) := by
  have hd' : ¬p∣m.den := fun h => hd.not_ge (Nat.le_of_dvd m.den_pos h)
  have he := part_reduce hm ((CharP.cast_eq_zero_iff _ p _).not.mpr hd')
  have hg := part_sub hm hl
  have hn := residue_ne_zero (Rat.cast_ne_zero.mpr (show m≠0 from fun h =>
    by simp [h] at hm) : (m:ℚ_[p])≠0)
  have hn' := residue_ne_zero (norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero))
  have hx : PadicInt.toZMod (part (m:ℚ_[p]))≠1 := by
    intro hh
    rw [hg,hh,sub_self] at hn'
    contradiction
  obtain ⟨a,b,c,ha,hb,hc,fa,fb,fc⟩ :=
    residue_vectors ((CharP.cast_eq_zero_iff _ p _).not.mpr hd') hr hs hw h₁ h₂ h₃ hf
  obtain ⟨sa,sb,sc⟩ := sign_test ho hx (a:=a) (b:=b) (c:=c)
    (by rw [he,map_div₀,map_intCast,map_natCast,ha])
    (by rw [he,map_div₀,map_intCast,map_natCast,hb]) hc fa fb fc
  rw [←hg] at sb
  exact ⟨part_unit hm ▸ Sq.of_residue ho.ne' hn sa,
    part_unit hl ▸ Sq.of_residue ho.ne' hn' sb,local_quartic hm sc⟩

end ReciprocalSums.Arithmetic.Twisted
