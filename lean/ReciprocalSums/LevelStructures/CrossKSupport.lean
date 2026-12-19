import ReciprocalSums.LevelStructures.CrossKHecke
import ReciprocalSums.LevelStructures.CrossKCurve
import ReciprocalSums.Modularity.SpotB

/-! The level support is cut out by the odd local degree, not by a
nonminimal rational equation. Clearing denominators is used only to
prove finiteness of that support. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Series
open WeierstrassCurve ReciprocalSums.EulerFactors.EC
open ReciprocalSums.EllipticCurves.Center.Receiver.Frey.Loom.Spot (unscaled unit_of_bar)
open ReciprocalSums.EllipticCurves.TateImage (muBar)
open scoped Classical
variable {α β : ℚ} {p : ℕ}

def cover (α β : ℚ) : ℕ := 2 * α.den * β.den * (E α β).Δ.den * (E α β).Δ.num.natAbs

theorem cover_pos (ha : α≠0) (hb : β≠0) (hab : α≠β) : 0 < cover α β := by
  have h₁ := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (delta_ne ha hb hab))
  have h₂ := (E α β).Δ.den_pos
  have h₃ := β.den_pos
  have h₄ := α.den_pos
  unfold cover
  positivity

section reduction
variable [hp : Fact p.Prime]

theorem reduced {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {M : WeierstrassCurve ℤ_[p]} (h : IsModel (W.baseChange ℚ_[p]) M) :
    pairAt W p = redPair (M.map PadicInt.toZMod) := by
  have : (W.baseChange ℚ_[p]).IsElliptic := by unfold baseChange; infer_instance
  rw [pairAt,h.localPair_eq, ← redPair_equiv _ PadicInt.residueField,
    WeierstrassCurve.map_map,← PadicInt.toZMod_eq_residueField_comp_residue]

theorem away (ha : α≠0) (hb : β≠0) (hab : α≠β) (hc : ¬p∣cover α β) :
    (E (muBar α p) (muBar β p)).Δ ≠ 0 ∧
    pairAt (E α β) p =
      ((p:ℤ)+1-Nat.card (Points (muBar α p) (muBar β p)),(p:ℤ)) := by
  simp only [cover,hp.out.dvd_mul,not_or] at hc
  obtain ⟨⟨⟨⟨_,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hc
  obtain ⟨u,hu,ha'⟩ := unscaled h₁
  obtain ⟨v,hv,hb'⟩ := unscaled h₂
  obtain ⟨w,hw,hd'⟩ := unscaled h₃
  let M : WeierstrassCurve ℤ_[p] := ⟨0,-(u+v),0,u*v,0⟩
  have hf : M.map (algebraMap ℤ_[p] ℚ_[p]) = (E α β).baseChange ℚ_[p] := by
    ext <;> simp only [M,E,WeierstrassCurve.map,baseChange,map_zero,map_neg,map_add,map_mul,hu,hv]
  have hred : M.map PadicInt.toZMod = E (muBar α p) (muBar β p) := by
    ext <;> simp [M,E,WeierstrassCurve.map,ha',hb']
  have hd : M.Δ = w := by
    apply (IsFractionRing.injective ℤ_[p] ℚ_[p])
    rw [← WeierstrassCurve.map_Δ,hf]
    change ((E α β).map (algebraMap ℚ ℚ_[p])).Δ = _
    rw [WeierstrassCurve.map_Δ,hw]
  have hne : PadicInt.toZMod M.Δ ≠ 0 := by
    rw [hd,hd']
    exact div_ne_zero (fun he => h₄ (Int.natAbs_dvd_natAbs.mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)))
      (mt (CharP.cast_eq_zero_iff (ZMod p) p _).mp h₃)
  have hs := hne
  rw [← WeierstrassCurve.map_Δ,hred] at hs
  refine ⟨hs,?_⟩
  let : (E α β).IsElliptic := elliptic ha hb hab
  have hm : IsModel ((E α β).baseChange ℚ_[p]) M :=
    ⟨⟨1,by rw [one_smul,hf]⟩,economical_of_semistable _ (Or.inl (unit_of_bar hne))⟩
  rw [reduced hm,hred,redPair,ite_eq_left hs,Nat.card_zmod]

end reduction

def level (α β : ℚ) : ℕ :=
  2 * ∏ p ∈ (cover α β).primeFactors.filter (fun p => ¬p∣2 ∧
    (if hp : p.Prime then (@pairAt (E α β) p ⟨hp⟩).2 = 0 else False)), p

theorem level_gt (α β : ℚ) : 1 < level α β := by
  unfold level
  refine one_lt_mul_of_lt_of_le (by norm_num : (1:ℕ)<2) ?_
  apply Nat.one_le_iff_ne_zero.mpr
  apply Nat.ne_of_gt
  refine Finset.prod_pos ?_
  intro q h
  exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.pos

theorem supports (ha : α≠0) (hb : β≠0) (hab : α≠β) :
    Supports (E α β) (level α β) := by
  refine ⟨dvd_mul_right _ _,?_⟩
  intro p hp ho
  have hno := mt (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp ho
  rw [level,hp.out.dvd_mul,or_iff_right hno,hp.out.prime.dvd_finsetProd_iff]
  constructor
  · intro he
    have hpc : p ∣ cover α β := by
      by_contra hx
      rw [(away ha hb hab hx).2] at he
      exact Nat.cast_ne_zero.mpr hp.out.ne_zero (show (p:ℤ)=0 from he)
    refine ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hp.out,hpc,(cover_pos ha hb hab).ne'⟩,hno,?_⟩,dvd_refl _⟩
    rw [dite_eq_left hp.out]
    exact he
  · rintro ⟨q,hq,hd⟩
    obtain ⟨hf,_,hh⟩ := Finset.mem_filter.mp hq
    have hpr := (Nat.mem_primeFactors.mp hf).1
    have he : p=q := (Nat.prime_dvd_prime_iff_eq hp.out hpr).mp hd
    subst q
    rw [dite_eq_left hp.out] at hh
    exact hh


end ReciprocalSums.CrossPrime.Triad.Series
