import ReciprocalSums.Descent.QuadraticForms.Branch
import ReciprocalSums.Descent.QuadraticForms.Hole
import ReciprocalSums.TameSymbols.Cup
import ReciprocalSums.Diophantine.NormSplit

/-! Single cups over Q.  A sole exceptional finite place is harmless by
reciprocity, and a locally trivial cup with first entry -1 is split by
the rational sum of two squares theorem. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower
open ReciprocalSums.EllipticCurves.Tower.Binary.Fibre
set_option autoImplicit false
set_option maxHeartbeats 580000

theorem cup_iff_norm {K : Type} [Field K] [CharZero K] {a b : K}
    {χ ψ : Quad K} (ha : Cuts a χ) (hb : Cuts b ψ) :
    SplitOn ⊤ (fun σ τ => bits χ σ * bits ψ τ) ↔ BinaryNorm a b := by
  refine ⟨ReciprocalSums.TameSymbols.cup_norm ha hb,?_⟩
  rintro ⟨u,v,h⟩
  obtain ⟨x,hx,hx',hx''⟩ := ha
  obtain ⟨y,hy,hy',hy''⟩ := hb
  have ex : Eigen ⊤ (bits χ) x := ⟨hx,fun σ _ => by rw [bits_sign,hx'']⟩
  have ey : Eigen ⊤ (bits ψ) y := ⟨hy,fun σ _ => by rw [bits_sign,hy'']⟩
  apply split_of_norm (bits_char χ) (bits_char ψ) ex ey
  refine ⟨ι K u,ι K v,fun σ _ => σ.commutes u,fun σ _ => σ.commutes v,?_⟩
  rw [hx',hy',← map_pow,← map_pow,← map_mul,← map_sub,h]

theorem twist_bit (v : Site) (z : G) (χ : Quad ℚ) (σ : Γ (atSite v)) :
    bits χ (twistedRes v z σ) = bits (ReciprocalSums.Selmer.restrict (placeMap v) χ) σ := by
  have e : χ (twistedRes v z σ) = χ (resGal (placeMap v) σ) := by
    change χ (z * resGal (placeMap v) σ * z⁻¹) = _
    rw [map_mul,map_mul,map_inv,mul_comm (χ z) _,mul_assoc,mul_inv_cancel,mul_one]
  unfold bits
  simp only [e]
  rfl

variable {a b : ℚ} {χ ψ : Quad ℚ}

theorem local_cup_iff (ha : Cuts a χ) (hb : Cuts b ψ) (v : Site) (z : G) :
    SplitOn ⊤ (fun σ τ => bits χ (twistedRes v z σ) * bits ψ (twistedRes v z τ)) ↔
      BinaryNorm (placeMap v a) (placeMap v b) := by
  simp only [twist_bit]
  exact cup_iff_norm (ha.restrict (placeMap v)) (hb.restrict (placeMap v))

theorem finite_cup_iff (ha : Cuts a χ) (hb : Cuts b ψ)
    (p : ℕ) [Fact p.Prime] (z : G) :
    SplitOn ⊤ (fun σ τ => bits χ (twistedRes (Binary.site p) z σ) *
      bits ψ (twistedRes (Binary.site p) z τ)) ↔ byPrime p a b = 0 := by
  rw [local_cup_iff ha hb,byPrime_at,rational_price ha.ne hb.ne,
    on_Qp (by exact_mod_cast ha.ne : (a:ℚ_[p]) ≠ 0) (by exact_mod_cast hb.ne : (b:ℚ_[p]) ≠ 0)]
  exact Binary.zero_iff.symm

theorem real_cup_zero (ha : Cuts a χ) (hb : Cuts b ψ)
    (h : SplitOn ⊤ (fun σ τ => bits χ (twistedRes none 1 σ) *
      bits ψ (twistedRes none 1 τ))) : ReciprocalSums.HilbertSymbols.realBit a b = 0 := by
  have h0 : BinaryNorm (a:ℝ) (b:ℝ) := (local_cup_iff ha hb none 1).mp h
  obtain ⟨u,v,he⟩ := h0
  unfold ReciprocalSums.HilbertSymbols.realBit
  apply ite_eq_right
  rintro ⟨h₁,h₂⟩
  have ha' : (a:ℝ) < 0 := by exact_mod_cast h₁
  have hb' : (b:ℝ) < 0 := by exact_mod_cast h₂
  exact hb'.not_ge (he ▸ sub_nonneg.mpr
    (le_trans (mul_nonpos_of_nonpos_of_nonneg ha'.le (sq_nonneg v)) (sq_nonneg u)))

theorem cup_one (ha : Cuts a χ) (hb : Cuts b ψ) {ℓ : ℕ} [Fact ℓ.Prime]
    (h : ∀ v : Site, v ≠ Binary.site ℓ →
      SplitOn ⊤ (fun σ τ => bits χ (twistedRes v 1 σ) * bits ψ (twistedRes v 1 τ))) :
    ∀ z : G, SplitOn ⊤ (fun σ τ => bits χ (twistedRes (Binary.site ℓ) z σ) *
      bits ψ (twistedRes (Binary.site ℓ) z τ)) := by
  intro z
  rw [finite_cup_iff ha hb]
  obtain ⟨n,hn⟩ := base_law ha.ne hb.ne
  have law := hn (n+ℓ+1) (by omega)
  rw [real_cup_zero ha hb (h none (by simp [Binary.site])),subtotal,
    Finset.sum_eq_single_of_mem ℓ (Finset.mem_range.mpr (by omega))] at law
  · exact law
  intro p _ hne
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    exact (finite_cup_iff ha hb p 1).mp (h _ fun he =>
      hne (congrArg Subtype.val (Option.some.inj he)))
  rw [byPrime,dite_eq_right hp]

private theorem no_inert_prime {p : ℕ} [hp : Fact p.Prime] (hm : p%4=3)
    (h : byPrime p (-1:ℚ) b = 0) (hb : b ≠ 0) : ReciprocalSums.Diophantine.Parity.E p b := by
  rw [byPrime_at,rational_price (by norm_num : (-1:ℚ) ≠ 0) hb,
    Rat.cast_neg,Rat.cast_one,ReciprocalSums.HilbertSymbols.symm] at h
  by_contra hn
  have ho : Odd (b:ℚ_[p]).valuation := by
    rw [Padic.valuation_ratCast]
    simp only [ReciprocalSums.Diophantine.Parity.E,Int.even_iff] at hn
    exact ⟨padicValRat p b / 2,by omega⟩
  have hs : ¬ IsSquare (-1:ℚ_[p]) := by
    intro hs
    have ht : ReciprocalSums.Diophantine.Parity.Sq p ((-1:ℤ):ℚ) := by simpa [ReciprocalSums.Diophantine.Parity.Sq] using hs
    have hu : IsSquare (-1:ZMod p) := by simpa using ht.int_residue
    exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
      (Nat.mem_primeFactors.mpr ⟨hp.out,dvd_refl p,hp.out.ne_zero⟩) hu hm
  exact zero_ne_one (h.symm.trans (ReciprocalSums.HilbertSymbols.odd_nonsquare (by omega) ho (by simp) hs))

theorem cup_minus (ha : Cuts (-1:ℚ) χ) (hb : Cuts b ψ)
    (h : ∀ v : Site,
      SplitOn ⊤ (fun σ τ => bits χ (twistedRes v 1 σ) * bits ψ (twistedRes v 1 τ))) :
    SplitOn ⊤ (fun σ τ => bits χ σ * bits ψ τ) := by
  have bpos : 0 < b := by
    apply lt_of_le_of_ne _ hb.ne.symm
    by_contra! hn
    have hr := real_cup_zero ha hb (h none)
    rw [ReciprocalSums.HilbertSymbols.realBit,ite_eq_left ⟨by norm_num,hn⟩] at hr
    exact one_ne_zero hr
  obtain ⟨d,hd,hf,hs,he⟩ := ReciprocalSums.Diophantine.Parity.positive_rep bpos
  have hm : IsSquare (-1:ZMod d) := by
    apply (ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three hf).mpr
    intro p hp hp3
    have hq := Nat.prime_of_mem_primeFactors hp
    let : Fact p.Prime := ⟨hq⟩
    exact (he p hq).mp (Nat.dvd_of_mem_primeFactors hp)
      (no_inert_prime hp3 ((finite_cup_iff ha hb p 1).mp (h _)) hb.ne)
  obtain ⟨u,v,hu⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hm
  have ht : BinaryNorm (-1:ℚ) (d:ℚ) := by
    refine ⟨u,v,?_⟩
    rw [neg_one_mul,sub_neg_eq_add]
    exact_mod_cast hu.symm
  have hv := Binary.prod ht (Binary.sq_right (-1:ℚ) hs)
  rw [← mul_div_assoc,mul_div_cancel_left₀ _ (by exact_mod_cast hd.ne' : (d:ℚ) ≠ 0)] at hv
  exact (cup_iff_norm ha hb).mpr hv

end ReciprocalSums.CrossPrime
end
