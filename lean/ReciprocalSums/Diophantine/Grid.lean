import ReciprocalSums.Diophantine.Cell

/-! A single pair of simultaneous congruence classes for all five forms.
    Every representative of the pair has all prescribed local data. -/
namespace ReciprocalSums.Diophantine.Grid
open ReciprocalSums.Diophantine.FiveTerm ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Parity ReciprocalSums.Diophantine.Cell
variable {K M k d r X Y Q z p q R : ℕ}

theorem scale_unit (h : Plan K R M k d p q Q)
    (hr : r.Prime) (ho : r≠2) (hd : ¬r∣d) : ¬r∣2*M*d^2 := by
  rw [hr.dvd_mul,hr.dvd_mul]
  exact not_or.mpr ⟨not_or.mpr ⟨fun he => ho ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp he),
    fun he => hd (dvd_trans he h.mdiv)⟩,fun he => hd (hr.dvd_of_dvd_pow he)⟩

def Compatible (K R M k d p q Q r X : ℕ) : Prop :=
  ∀ Y : ℕ, YData K R M d (base d q Q) Y p →
    AtPrime M k d Q X Y r ∧ (r∣Q → Mark M d X Y r)

theorem one_class (h : Plan K R M k d p q Q) (r : ℕ) (hr : r.Prime)
    (hd : r∣base d q Q) :
    ∃ a : ℕ, ∀ X : ℕ, X ≡ a [MOD r^3] → Compatible K R M k d p q Q r X := by
  let _ : Fact r.Prime := ⟨hr⟩
  by_cases hrQ : r∣Q
  · have hr₂ : r≠2 := fun he => h.probes.odd (he ▸ hrQ)
    have hrp : r≠p := fun he => h.pfree.2 (he ▸ hrQ)
    have hrd : ¬r∣d := fun he => coprime_free hr h.probes.cop he hrQ
    obtain ⟨z,hθ,hs,hz,hz'⟩ := h.lifted hrQ
    obtain ⟨a,ha⟩ := scaled_cell hr (scale_unit h hr hr₂ hrd) z
    refine ⟨a,?_⟩
    intro X hx Y hy
    have h1 := hy.only r hr hd hr₂ hrp
    obtain ⟨ha,hm⟩ := probe_cell h hrQ (ha X hx) h1 hθ hs hz hz'
    exact ⟨ha,fun _ => hm⟩
  by_cases hrq : r=q
  · subst r
    have hq2 : q≠2 := by have := h.q7;omega
    obtain ⟨t,ht,h1,hK,hF⟩ := prime_forms_mod_auxiliary_prime q h.q7 K
    obtain ⟨a,ha⟩ := scaled_cell h.qprime (scale_unit h h.qprime hq2 h.qd) t.val
    refine ⟨a,?_⟩
    intro X hx Y hy
    have hy1 : (Y:ZMod q)=1 := by
      simpa using reduce_cube (hy.only q h.qprime hd hq2 h.pfree.1.symm)
    have ht' : (t.val:ZMod q)=t := ZMod.natCast_zmod_val _
    refine ⟨safe_cell h.weight hrQ (ha X hx) hy1 ?_ ?_ ?_ ?_,fun hh => (hrQ hh).elim⟩
    · rw [ht'];exact ht
    · rw [ht'];exact h1
    · rw [ht'];push_cast at hK;exact hK
    · unfold integralProbeF
      push_cast at hF ⊢
      rw [ht',show (t-1)*((K:ZMod q)-t)-16*t= -t^2+((K:ZMod q)-15)*t-K by ring]
      exact hF
  have hdr : r∣2*d := by
    have h₁ : r∣2*d*q := (hr.dvd_mul.mp hd).resolve_right hrQ
    exact (hr.dvd_mul.mp h₁).resolve_right
      (fun he => hrq ((Nat.prime_dvd_prime_iff_eq hr h.qprime).mp he))
  refine ⟨1,?_⟩
  intro X hx Y hy
  have hxr : (X:ZMod r)=1 := by simpa using reduce_cube hx
  have hyr : (Y:ZMod r)≠0 := mt (ZMod.natCast_eq_zero_iff _ _).mp
    (hr.coprime_iff_not_dvd.mp (hy.cop.of_dvd_left hd))
  exact ⟨old_cell h hdr hxr hyr,fun he => (hrQ he).elim⟩

theorem all_cells (h : Plan K R M k d p q Q) :
    ∃ a b : ℕ, ∀ X Y : ℕ, X ≡ a [MOD (base d q Q)^3] → Y ≡ b [MOD (base d q Q)^3] →
      YData K R M d (base d q Q) Y p ∧
      (∀ r : ℕ, r.Prime → r∣base d q Q → AtPrime M k d Q X Y r) ∧
      (∀ r : ℕ, r.Prime → r∣Q → Mark M d X Y r) := by
  obtain ⟨a,ha⟩ := glue h.baseNZ (Compatible K R M k d p q Q) (one_class h)
  obtain ⟨b,hb⟩ := h.y
  refine ⟨a,b,?_⟩
  intro X Y hx hy
  exact ⟨hb Y hy,fun r hr hd => (ha X hx r hr hd Y (hb Y hy)).1,
    fun r hr hd => (ha X hx r hr (dvd_mul_of_dvd_right hd _) Y (hb Y hy)).2 hd⟩

theorem uniform_cells (hk : 32≤K) (h4 : 4∣K) :
    ∃ R M k d p q Q a b : ℕ, Plan K R M k d p q Q ∧
      ∀ X Y : ℕ, X ≡ a [MOD (base d q Q)^3] → Y ≡ b [MOD (base d q Q)^3] →
      YData K R M d (base d q Q) Y p ∧
      (∀ r : ℕ, r.Prime → r∣base d q Q → AtPrime M k d Q X Y r) ∧
      (∀ r : ℕ, r.Prime → r∣Q → Mark M d X Y r) := by
  obtain ⟨R,M,k,d,p,q,Q,h,-⟩ := exists_plan hk h4 (by decide : (1:ℕ)≠0) 1 (by decide)
  obtain ⟨a,b,hc⟩ := all_cells h
  exact ⟨R,M,k,d,p,q,Q,a,b,h,hc⟩

end ReciprocalSums.Diophantine.Grid
