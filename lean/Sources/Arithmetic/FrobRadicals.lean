import AstraFrobIntegral

/-!
# Quadratic and quartic Frobenius signs after reduction

Choose a denominator prime to p. Both roots of the quadratic radical
give the same nonsquare test since the product of their two targets is
4(1-m), a nonzero square.
-/
noncomputable section
namespace AstraSelmer
open NumberField

variable {K k : Type*} [Field K] [NumberField K] [Field k]
  {δ : K ≃ₐ[ℚ] K} {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  {ρ : 𝓞 K →+* k} {r s w : K} {m : ℚ}

theorem residue_vectors (hd : (m.den:k)≠0)
    (hr : r^2=(m:K)) (hs : s^2=((1-m:ℚ):K)) (hw : w^2=2*(1+r))
    (h₁ : δ r=r) (h₂ : δ s=s) (h₃ : δ w= -w)
    (hf : ∀ a b : 𝓞 K, (b:K)=δ (a:K) → ρ b=(ρ a)^p) :
    ∃ a b c : k, a^2=m.num/(m.den:k) ∧ b^2=1-m.num/(m.den:k) ∧
      c^2=2*(1+a) ∧ a^p=a ∧ b^p=b ∧ c^p= -c := by
  obtain ⟨R,S,W,eR,eS,eW,hR,hS,hW⟩ := clear_radicals hr hs hw
  have gR := (hf R R (by rw [eR,map_mul,map_natCast,h₁])).symm
  have gS := (hf S S (by rw [eS,map_mul,map_natCast,h₂])).symm
  have gW := (hf W (-W) (by
    change algebraMap (𝓞 K) K (-W) = δ (W:K)
    rw [map_neg]
    change -(W:K) = δ (W:K)
    rw [eW,map_mul,map_natCast,h₃,mul_neg])).symm
  rw [map_neg] at gW
  have gd : (m.den:k)^p=m.den := by rw [←frobenius_def,map_natCast]
  refine ⟨ρ R / m.den,ρ S / m.den,ρ W / m.den,?_,?_,?_,?_,?_,?_⟩
  · rw [div_pow,←map_pow,hR,map_mul,map_natCast,map_intCast]
    field_simp
  · rw [div_pow,←map_pow,hS,map_mul,map_sub,map_natCast,map_intCast]
    field_simp
  · rw [div_pow,←map_pow,hW,map_mul,map_mul,map_add,map_natCast,map_ofNat]
    field_simp
  · rw [div_pow,gR,gd]
  · rw [div_pow,gS,gd]
  rw [div_pow,gW,gd,neg_div]

theorem nonsquare_frobenius (ho : 2<p) {c : k} {z : ZMod p} (hz : z≠0)
    (h : c^2=ZMod.castHom (dvd_refl p) k z) (hc : c^p= -c) :
    ¬IsSquare z := by
  let f := ZMod.castHom (dvd_refl p) k
  have h₂ : (2:k)≠0 := by
    simpa using (show ((2:ℕ):k)≠0 from fun h =>
      ho.not_ge (Nat.le_of_dvd (by decide : 0<2) ((CharP.cast_eq_zero_iff k p 2).mp h)))
  have hn : c≠0 := by
    intro h₀
    apply hz
    exact f.injective (show f z=f 0 by rw [map_zero,show f z=c^2 from h.symm,h₀];simp)
  intro hs
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hs
  have ht' : c^2=(f t)^2 := by rw [h,ht,map_pow]
  have hf : frobenius k p (f t)=f t := by rw [frobenius_def,←map_pow,ZMod.pow_card]
  have he : c^p=c := by
    rw [←frobenius_def]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht' with he|he <;> simp [he,hf]
  have h₀ : 2*c=0 := by rw [two_mul];exact neg_eq_iff_add_eq_zero.mp (hc.symm.trans he)
  exact mul_ne_zero h₂ hn h₀

theorem sign_test (ho : 2<p) {x : ZMod p} (hx : x≠1)
    {a b c : k} (ha : a^2=ZMod.castHom (dvd_refl p) k x)
    (hb : b^2=1-ZMod.castHom (dvd_refl p) k x)
    (hc : c^2=2*(1+a)) (fa : a^p=a) (fb : b^p=b) (fc : c^p= -c) :
    IsSquare x ∧ IsSquare (1-x) ∧ (∀ u : ZMod p, u^2=x → ¬IsSquare (2*(1+u))) := by
  let f := ZMod.castHom (dvd_refl p) k
  obtain ⟨A,hA⟩ := fixed_of_frobenius fa
  obtain ⟨B,hB⟩ := fixed_of_frobenius fb
  have ea : A^2=x := f.injective (show f (A^2)=f x by
    rw [map_pow,show f A=a from hA,ha])
  have eb : B^2=1-x := f.injective (show f (B^2)=f (1-x) by
    rw [map_pow,map_sub,map_one,show f B=b from hB,hb])
  have h₂ : (2:ZMod p)≠0 := by
    simpa using (show ((2:ℕ):ZMod p)≠0 from fun h =>
      ho.not_ge (Nat.le_of_dvd (by decide : 0<2) ((CharP.cast_eq_zero_iff _ p 2).mp h)))
  have he : (2*(1+A))*(2*(1+ -A))=(2*B)^2 := by
    rw [mul_pow,eb,←ea];ring
  have hn := pow_ne_zero 2 (mul_ne_zero h₂ (show B≠0 by
    intro h
    apply hx
    rw [h,zero_pow (by decide : 2≠0)] at eb
    exact (sub_eq_zero.mp eb.symm).symm))
  rw [←he] at hn
  have hnA : ¬IsSquare (2*(1+A)) := nonsquare_frobenius ho (left_ne_zero_of_mul hn)
    (c:=c) (by rw [hc,map_mul,map_add,map_ofNat,map_one,hA]) fc
  refine ⟨(isSquare_iff_exists_sq _).mpr ⟨A,ea.symm⟩,
    (isSquare_iff_exists_sq _).mpr ⟨B,eb.symm⟩,?_⟩
  intro u hu
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.trans ea.symm) with rfl|h
  · exact hnA
  rw [h]
  intro hs
  apply hnA
  have hs' : IsSquare (2*(1+A)*(2*(1+ -A))) := (isSquare_iff_exists_sq _).mpr ⟨2*B,he⟩
  simpa [mul_div_cancel_right₀ _ (right_ne_zero_of_mul hn)] using hs'.div hs

end AstraSelmer
#print axioms AstraSelmer.residue_vectors
#print axioms AstraSelmer.sign_test
