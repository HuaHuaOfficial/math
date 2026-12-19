import ReciprocalSums.SimultaneousPrimes.CrossSingleCup
import ReciprocalSums.LocalOperators.Outer
import ReciprocalSums.LinearGroups.Inertia

/-! Identification of the nonzero unramified central character at the
selected prime. Only cyclicity of finite residue quotients is needed. -/
noncomputable section
namespace ReciprocalSums.CrossPrime
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.DescentCohomology.Tame ReciprocalSums.Frobenius
open Filter
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 480000

section Cyclic
variable {K : Type} [Field K] {h j : Γ K → Scalar}

private theorem char_exponent (hh : CharOn ⊤ h) (s x : Γ K) (n : ℕ)
    (hx : h (x*(s^n)⁻¹) = 0) : h x = n • h s := by
  have he : h (s^n) = n • h s := by
    clear hx
    induction n with
    | zero => rw [pow_zero,hh.one,zero_smul]
    | succ n ih =>
      rw [pow_succ,hh.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),ih,succ_nsmul]
  calc
    h x = h (x*(s^n)⁻¹*s^n) := by rw [inv_mul_cancel_right]
    _ = n • h s := by rw [hh.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _),hx,zero_add,he]

theorem same_unramified {I : Set (Γ K)} (hr : Rings I)
    (hh : CharOn ⊤ h) (hj : CharOn ⊤ j)
    (hn : ∃ g, h g = 1) (jn : ∃ g, j g = 1)
    (hi : ∀ g ∈ I, h g = 0) (ji : ∀ g ∈ I, j g = 0) : h = j := by
  let V : Set (Γ K) := {g | h g = 0 ∧ j g = 0}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [hh.1 x,hj.1 x] with y hy hz
    exact ⟨hy.trans hx.1,hz.trans hx.2⟩
  obtain ⟨Q,hQ,hF,p,_,hp,hC,_,hk⟩ := hr V ho (fun g hg => ⟨hi g hg,ji g hg⟩)
  obtain ⟨s,hs⟩ := ring_cover hp
  have hw (x : Γ K) : ∃ n : ℕ, h x = n • h s ∧ j x = n • j s := by
    obtain ⟨n,he⟩ := hs x
    have hx : x*(s^n)⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_pow,he,mul_inv_cancel]
    exact ⟨n,char_exponent hh _ _ _ (hk hx).1,char_exponent hj _ _ _ (hk hx).2⟩
  have hone : h s = 1 := by
    apply (bit_dichotomy _).resolve_left
    intro hz
    obtain ⟨x,hx⟩ := hn
    obtain ⟨n,he,_⟩ := hw x
    rw [hx,hz,smul_zero] at he
    exact one_ne_zero he
  have jone : j s = 1 := by
    apply (bit_dichotomy _).resolve_left
    intro hz
    obtain ⟨x,hx⟩ := jn
    obtain ⟨n,_,he⟩ := hw x
    rw [hx,hz,smul_zero] at he
    exact one_ne_zero he
  funext g
  obtain ⟨n,he,hf⟩ := hw g
  rw [he,hf,hone,jone]

end Cyclic

variable {ℓ : ℕ} [hl : Fact ℓ.Prime]

private theorem unit_minus (h7 : ℓ%16 = 7) : ¬ IsSquare (-1:ℚ_[ℓ]) := by
  intro hv
  have hi : ReciprocalSums.Diophantine.Parity.Sq ℓ ((-1:ℤ):ℚ) := by simpa [ReciprocalSums.Diophantine.Parity.Sq] using hv
  have hs : IsSquare (-1:ZMod ℓ) := by simpa using hi.int_residue
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hl.out,dvd_refl ℓ,hl.out.ne_zero⟩) hs (by omega)

private theorem bits_nonzero {K : Type} [Field K] [CharZero K] {d : K}
    {χ : Quad K} (hc : Cuts d χ) (hn : ¬ IsSquare d) : ∃ g, bits χ g = 1 := by
  by_contra! h
  have h1 : χ = 1 := by
    apply ContinuousMonoidHom.ext
    intro g
    by_contra hn'
    have hg : χ g ≠ 1 := hn'
    exact h g (ite_eq_right hg)
  have hs := (hc.eq_iff cuts_one).mp h1
  exact hn (by simpa using hs)

theorem inert_minus {ψ : Quad ℚ} (hc : Cuts (-1:ℚ) ψ) (ho : ℓ ≠ 2)
    (g : G) (hg : AtInertia ℓ g) : bits ψ g = 0 := by
  obtain ⟨i,hi,he,hact⟩ := hc
  have ho' : ¬ ℓ ∣ 2 := fun h => ho ((Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).mp h)
  have hfix := ReciprocalSums.Shear.inertia_i ho' hg he
  have hn : ψ g = 1 := by
    apply sign_inj (Ω ℚ)
    apply mul_right_cancel₀ hi
    rw [← hact,hfix]
    rw [ReciprocalSums.Selmer.sign_one,one_mul]
  exact ite_eq_left hn

theorem cup_at_prime (h7 : ℓ%16 = 7) {h : Γ ℚ_[ℓ] → ZMod 2} (hh : CharOn ⊤ h)
    (hn : ∃ g, h g = 1) (χ : Quad ℚ) (hχ : Cuts (-(ℓ:ℚ)) χ) (a : G)
    (hu : ∀ g, AtInertia ℓ (atVertex ℓ a g) → h g = 0) :
    ¬ SplitOn ⊤ (fun g j => bits χ (twistedRes (Binary.site ℓ) a g) * h j) := by
  have ho : ℓ ≠ 2 := by omega
  obtain ⟨ψ,hψ⟩ := cuts_exists (by norm_num : (-1:ℚ) ≠ 0)
  let ρ := ReciprocalSums.Selmer.restrict (Rat.castHom ℚ_[ℓ]) ψ
  have hd : Cuts (-1:ℚ_[ℓ]) ρ := by
    simpa only [map_neg,map_one] using hψ.restrict (Rat.castHom ℚ_[ℓ])
  obtain ⟨Q,hQ,hp,hs⟩ := chosen_prime (p:=ℓ) a
  have hr := prime_rings (p:=ℓ) (atVertex ℓ a).toMonoidHom (atVertex ℓ a).continuous Q hs
  have hj : h = bits ρ := by
    refine same_unramified hr hh (bits_char ρ) hn (bits_nonzero hd (unit_minus h7))
      (fun g hg => hu g ⟨Q,hQ,hp,hg⟩) ?_
    intro g hg
    have hex : bits ψ (atVertex ℓ a g) = bits ρ g := twist_bit (Binary.site ℓ) a ψ g
    exact hex.symm.trans (inert_minus hψ ho _ ⟨Q,hQ,hp,hg⟩)
  rw [hj]
  intro hz
  have hsp : SplitOn ⊤ (fun g j => bits χ (twistedRes (Binary.site ℓ) a g) *
      bits ψ (twistedRes (Binary.site ℓ) a j)) := by
    have he (j : Γ ℚ_[ℓ]) : bits ψ (twistedRes (Binary.site ℓ) a j) = bits ρ j :=
      twist_bit (Binary.site ℓ) a ψ j
    have he' : (fun j : Γ ℚ_[ℓ] => bits ψ (twistedRes (Binary.site ℓ) a j)) = bits ρ :=
      funext he
    rw [← he'] at hz
    exact hz
  have he := (finite_cup_iff hχ hψ ℓ a).mp hsp
  rw [Binary.Fibre.byPrime_at,Binary.Fibre.rational_price hχ.ne hψ.ne,
    Rat.cast_neg,Rat.cast_natCast,Rat.cast_neg,Rat.cast_one] at he
  have hl' : (ℓ:ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
  have h1 : ReciprocalSums.HilbertSymbols.H (ℓ:ℚ_[ℓ]) (-1) = 1 :=
    ReciprocalSums.HilbertSymbols.odd_nonsquare ho (by rw [Padic.valuation_p]; exact odd_one) (by simp)
      (unit_minus h7)
  rw [show -(ℓ:ℚ_[ℓ]) = (-1)*(ℓ:ℚ_[ℓ]) by simp,
    ReciprocalSums.HilbertSymbols.mul_left (by simp) hl',h1,
    ReciprocalSums.HilbertSymbols.odd_units ho (by simp) (by simp),zero_add] at he
  exact one_ne_zero he

end ReciprocalSums.CrossPrime
end
