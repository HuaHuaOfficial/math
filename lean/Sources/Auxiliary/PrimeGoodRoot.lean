import PrimeProbe

open scoped NumberTheorySymbols

namespace DotsFiveTerm

def uniformDelta (K : ℕ) : ℕ := (K-9)*(K-25)

def hasGoodProbeRoot (K B p : ℕ) : Prop :=
  ∃ θ : ZMod p, θ^2-((K:ZMod p)-15)*θ+(K:ZMod p)=0 ∧ IsSquare (-(B:ZMod p)*θ)

lemma uniformDelta_cast {F : Type*} [Ring F] {K : ℕ} (hK : 25≤K) :
    (uniformDelta K : F) = ((K:F)-9)*((K:F)-25) := by
  unfold uniformDelta
  simp only [Nat.cast_mul,Nat.cast_sub (show 9 ≤ K by omega),Nat.cast_sub hK,Nat.cast_ofNat]

theorem good_root_of_nonsquare_symbol (K B p : ℕ) (hK : 32≤K)
    [Fact p.Prime] (hp₂ : p≠2) (hpB : ¬p∣B) (hpK : ¬p∣K)
    (hΔ : J(uniformDelta K | p)=1) (hKchar : J(K | p)= -1) :
    hasGoodProbeRoot K B p := by
  have hp2nd : ¬ p∣2 := fun h =>
    hp₂ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)
  have h2 : (2 : ZMod p)≠0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hp2nd
  have hc : -(B : ZMod p)≠0 := neg_ne_zero.mpr ((ZMod.natCast_eq_zero_iff B p).not.mpr hpB)
  have hk : (K : ZMod p)≠0 := (ZMod.natCast_eq_zero_iff K p).not.mpr hpK
  have hns : ¬IsSquare (K:ZMod p) := by
    have ht := (ZMod.nonsquare_iff_jacobiSym_eq_neg_one (a := (K:ℤ)) (p := p)).mp hKchar
    simpa only [Int.cast_natCast] using ht
  have hs : IsSquare (uniformDelta K : ZMod p) := by
    have ht := ZMod.isSquare_of_jacobiSym_eq_one (a := (uniformDelta K:ℤ)) (p := p) hΔ
    simpa only [Int.cast_natCast] using ht
  obtain ⟨s,hs⟩ := hs
  have hs' : s^2=((K:ZMod p)-9)*((K:ZMod p)-25) := by
    rw [← uniformDelta_cast (by omega),pow_two]
    exact hs.symm
  obtain ⟨u,v,hu,hv,huv⟩ := quadratic_probe_roots (K:ZMod p) s h2 hs'
  rcases one_scaled_root_square (-(B:ZMod p)) u v K hc hk hns huv with h | h
  · exact ⟨u,hu,h⟩
  · exact ⟨v,hv,h⟩

def companionHeight (n : ℕ) : ℕ := (n+1)^2-16

theorem good_root_of_square_companion (K B n p : ℕ) (hK : 32≤K) (hn₆ : 6≤n)
    (hn : n^2 = K) [Fact p.Prime] (hp₂ : p≠2) (hpH : ¬p∣companionHeight n)
    (hΔ : J(uniformDelta K | p)=1)
    (hC : J(-(B:ℤ)*(companionHeight n:ℤ) | p)=1) :
    hasGoodProbeRoot K B p := by
  have hp2nd : ¬ p∣2 := fun h =>
    hp₂ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp h)
  have h2 : (2 : ZMod p)≠0 := (ZMod.natCast_eq_zero_iff 2 p).not.mpr hp2nd
  have hH : (companionHeight n : ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff (companionHeight n) p).not.mpr hpH
  have hs : IsSquare (uniformDelta K : ZMod p) := by
    have ht := ZMod.isSquare_of_jacobiSym_eq_one (a := (uniformDelta K:ℤ)) (p := p) hΔ
    simpa only [Int.cast_natCast] using ht
  obtain ⟨δ,hδ⟩ := hs
  have hδ' : δ^2=((K:ZMod p)-9)*((K:ZMod p)-25) := by
    rw [← uniformDelta_cast (by omega),pow_two]
    exact hδ.symm
  obtain ⟨u,_,hu,_,_⟩ := quadratic_probe_roots (K:ZMod p) δ h2 hδ'
  have hnZ : (n:ZMod p)^2=(K:ZMod p) := by rw [← Nat.cast_pow,hn]
  have hnN : 16≤(n+1)^2 := by nlinarith
  have hcast : (companionHeight n : ZMod p) = ((n:ZMod p)+1)^2-16 := by
    unfold companionHeight
    simp only [Nat.cast_sub hnN,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  have hprod : u*(companionHeight n:ZMod p) = (u+(n:ZMod p))^2 := by
    rw [hcast]
    linear_combination -hu + (u-1)*hnZ
  have hc : IsSquare (-(B:ZMod p)*(companionHeight n:ZMod p)) := by
    have ht := ZMod.isSquare_of_jacobiSym_eq_one (p:=p) hC
    simpa only [Int.cast_mul,Int.cast_neg,Int.cast_natCast] using ht
  exact ⟨u,hu,scaled_root_square_of_product _ _ _ _ hH hprod hc⟩

end DotsFiveTerm
#print axioms DotsFiveTerm.good_root_of_nonsquare_symbol
#print axioms DotsFiveTerm.good_root_of_square_companion
