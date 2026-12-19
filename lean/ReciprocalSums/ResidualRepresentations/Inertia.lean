import ReciprocalSums.RayClassGroups.Saturated

/-!
# The finite ramification set for the geometric extension

We clear the rational denominator in the square root of m. Inertia at
any odd prime away from numerator and denominator fixes the two roots.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.ResidualRepresentations
open ReciprocalSums.Frobenius ReciprocalSums.RayClassGroups NumberField Ideal ReciprocalSums.Selmer ReciprocalSums.TameSymbols
open scoped Classical Pointwise
variable {Q : Ideal ZI} [hQ : Q.IsPrime] {n p : ℕ}

theorem prime_factor_in (hn : n≠0) (h : (n:ZI)∈Q) :
    ∃ p : ℕ, p.Prime ∧ p∣n ∧ (p:ZI)∈Q := by
  induction n using Nat.recOnMul with
  | zero => exact (hn rfl).elim
  | one =>
    rw [Nat.cast_one] at h
    exact (hQ.ne_top ((Ideal.eq_top_iff_one _).mpr h)).elim
  | prime q hq => exact ⟨q,hq,dvd_rfl,h⟩
  | mul a b ha hb =>
    obtain ⟨ha',hb'⟩ := mul_ne_zero_iff.mp hn
    rw [Nat.cast_mul] at h
    rcases hQ.mem_or_mem h with hx|hx
    · obtain ⟨p,hp,hd,hm⟩ := ha ha' hx
      exact ⟨p,hp,dvd_mul_of_dvd_left hd _,hm⟩
    obtain ⟨p,hp,hd,hm⟩ := hb hb' hx
    exact ⟨p,hp,dvd_mul_of_dvd_right hd _,hm⟩

theorem prime_char (hp : p.Prime) (h : (p:ZI)∈Q) : CharP (ZI ⧸ Q) p := by
  have hz : (p:ZI ⧸ Q)=0 := by
    rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    exact h
  apply CharP.mk
  intro x
  constructor
  · intro hx
    by_contra hn
    have hg := Nat.gcd_eq_gcd_ab p x
    rw [(hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one] at hg
    have hh := congrArg (fun z : ℤ => (z:ZI ⧸ Q)) hg
    push_cast at hh
    rw [hz,hx,zero_mul,zero_mul,zero_add] at hh
    exact one_ne_zero hh
  rintro ⟨a,rfl⟩
  rw [Nat.cast_mul,hz,zero_mul]

def divisors (n : ℕ) : Finset ℕ := n.primeFactors.erase 2

theorem divisors_spec (p : ℕ) (h : p∈divisors n) : p.Prime ∧ ¬p∣2 := by
  obtain ⟨he,hp⟩ := Finset.mem_erase.mp h
  have hp' := (Nat.mem_primeFactors.mp hp).1
  exact ⟨hp',(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).not.mpr he⟩

variable {g : GI} {r : ℕ} {S : Finset ℕ} {z : ZI}

theorem fixed_radical (hn : n≠0) (hz : z^2=(n:ZI))
    (h : Off (2*(r:ZI)) g) (hs : divisors n ⊆ S)
    (hi : ∀ p ∈ S, ¬AtInertia p g) : g • z=z := by
  obtain ⟨Q,hQ,hh,hg⟩ := h
  have h2 : (2:ZI)∉Q := fun ht => hh (Q.mul_mem_right _ ht)
  have hn' : (n:ZI)∉Q := by
    intro ht
    obtain ⟨p,hp,hd,he⟩ := prime_factor_in hn ht
    have hne : p≠2 := by intro e;subst p;exact h2 he
    have hp' : p∈divisors n :=
      Finset.mem_erase.mpr ⟨hne,Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩⟩
    exact hi p (hs hp') ⟨Q,hQ,prime_char hp he,hg⟩
  exact odd_fixed (j:=1) hQ h2 hg hn' (by rw [hz,pow_one]) (by rw [hz,i_nat])

variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {m : ℚ} {κ : Quad K}

def outside (ρ : Γ K →* K.fixingSubgroup) (r : ℕ) (S : Finset ℕ) : Set (Γ K) :=
  {τ | Off (2*(r:ZI)) (ρ τ).val ∧ (∀ p ∈ S, ¬AtInertia p (ρ τ).val)}

theorem outside_trivial (hm : 0 < m) (he : Intertwines i ρ)
    (hs : divisors (m.den*m.num.natAbs) ⊆ S) (hκ : Cuts (m:K) κ)
    (τ : Γ K) (ht : τ∈outside ρ r S) : bits κ τ=0 := by
  let n := m.den*m.num.natAbs
  have hn : n≠0 := mul_ne_zero m.den_pos.ne' (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hm.ne'))
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (n:ZI)
  have hz' := fixed_radical hn hz ht.1 hs ht.2
  have hfix : τ (i (z:AA))=i (z:AA) := by
    rw [←he,show (ρ τ).val (z:AA)=(z:AA) from congrArg (fun z : ZI => (z:AA)) hz']
  let y := i (z:AA)/(m.den:Ω K)
  have hd : (m.den:Ω K)≠0 := Nat.cast_ne_zero.mpr m.den_pos.ne'
  have hy : y^2=ι K (m:K) := by
    have hv : (z:AA)^2=(n:AA) := by
      have h := congrArg (algebraMap ZI AA) hz
      rw [map_pow,map_natCast] at h
      exact h
    have hm' : (m.den:Ω K)*(m:Ω K)=(m.num:Ω K) := by
      exact_mod_cast Rat.den_mul_eq_num m
    have hnum : (m.num.natAbs:Ω K)=(m.num:Ω K) := by
      rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos (Rat.num_pos.mpr hm)]
    rw [show y=i (z:AA)/(m.den:Ω K) from rfl,div_pow,←map_pow,hv,map_natCast,
      map_ratCast,div_eq_iff (pow_ne_zero _ hd),show n=m.den*m.num.natAbs from rfl,
      Nat.cast_mul,hnum,←hm']
    ring
  have hy' : y≠0 := fun h => (map_ne_zero_iff (ι K) (ι K).injective).mpr hκ.ne
    (by rw [←hy,h];ring)
  have hτ : κ τ=1 := by
    apply sign_inj (Ω K)
    apply mul_right_cancel₀ hy'
    rw [←hκ.action hy,sign_one,one_mul]
    unfold y
    rw [map_div₀,hfix,map_natCast]
  exact ite_eq_left hτ

end ReciprocalSums.ResidualRepresentations
