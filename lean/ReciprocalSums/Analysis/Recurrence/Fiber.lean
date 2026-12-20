import ReciprocalSums.Analysis.Recurrence.Grid
open ReciprocalSums.Diophantine.Plan ReciprocalSums.Diophantine.Grid ReciprocalSums.Diophantine.Cell ReciprocalSums.Diophantine.Residue ReciprocalSums.Diophantine.Selected ReciprocalSums.Diophantine.Scaled ReciprocalSums.Diophantine.Terminal
open ReciprocalSums.EllipticCurves ReciprocalSums.Diophantine.Cover ReciprocalSums.Diophantine.Source ReciprocalSums.Analysis.Nilmanifolds
open scoped Classical
noncomputable section
namespace ReciprocalSums.RecurrenceGap
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K R M k d p q Q a b N E x y X Y U V W : ℕ} {ε m : ℚ}
open ReciprocalSums.Diophantine.FiveTerm
variable {z : ℕ}

/-- Good residue of the shape parameter. Only its reduction at each underlying prime is tested. -/
def GoodChart (K E z : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ E →
    (z:ZMod r) ≠ 0 ∧ (z:ZMod r) - 1 ≠ 0 ∧ (K:ZMod r)-z ≠ 0 ∧
    (integralProbeF K z:ZMod r) ≠ 0

theorem make_patch (h : Plan K R M k d p q Q)
    (hE : E ≠ 0) (hcop : (base d q Q).Coprime E) (hz : GoodChart K E z) :
    ∃ x, Patch M k d Q (base d q Q) E x 1 ∧ scale M d x ≡ z [MOD E^3] := by
  have hd : 2*d ∣ base d q Q := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ht := hcop.of_dvd_left hd
  obtain ⟨h2,hd'⟩ := Nat.coprime_mul_iff_left.mp ht
  have ha : (2*M*d^2).Coprime E := Nat.coprime_mul_iff_left.mpr
    ⟨Nat.coprime_mul_iff_left.mpr ⟨h2,hd'.of_dvd_left h.mdiv⟩,hd'.pow_left _⟩
  obtain ⟨x,hx⟩ := unit_cancel (ha.pow_right 3) (pow_ne_zero _ hE) z
  refine ⟨x,⟨hE,hcop,?_⟩,hx⟩
  intro r hr hrE
  let : Fact r.Prime := ⟨hr⟩
  have hv : ¬ r ∣ Q := fun hq => hr.coprime_iff_not_dvd.mp
    (hcop.of_dvd_left (hq.trans (dvd_mul_left _ _))) hrE
  obtain ⟨h0,h1,hK,hF⟩ := hz r hr hrE
  exact safe_cell h.weight hv
    (hx.of_dvd ((pow_dvd_pow_of_dvd hrE 2).trans (Nat.pow_dvd_pow E (by decide))))
    (by simp) h0 h1 hK hF

/-- A modular condition on m itself, independent of the selected primes or the plan.
All moduli are allowed, including products of prime powers. -/
def Fibre (K E z : ℕ) (m : ℚ) : Prop :=
  ∃ n l : ℕ, l ≠ 0 ∧ E.Coprime l ∧ m = (n:ℚ)/l ∧
    (n:ZMod (E^3)) * ((z-1:ZMod (E^3))*(K-z)) =
      l * ((z-1:ZMod (E^3))*(K-z) - 16*z)

theorem in_fibre (h : Plan K R M k d p q Q)
    (s : Selected M k d Q (base d q Q) a b ε X Y U V W)
    (hx : scale M d X ≡ z [MOD E^3]) (hy : Y ≡ 1 [MOD E^3])
    (ho : E.Coprime (X*Y*U*V*W)) :
    Fibre K E z (ratio Q W U V) := by
  simp only [Nat.coprime_mul_iff_right] at ho
  refine ⟨Q*W,U*V,mul_ne_zero s.up.ne_zero s.vp.ne_zero,
    Nat.coprime_mul_iff_right.mpr ⟨ho.1.1.2,ho.1.2⟩,rfl,?_⟩
  have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx
  have hY : (Y:ZMod (E^3)) = 1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
  have hu := congrArg (fun t : ℕ => (t:ZMod (E^3))) s.eu
  have hv := congrArg (fun t : ℕ => (t:ZMod (E^3))) s.ev
  have hw := congrArg (fun t : ℕ => (t:ZMod (E^3))) s.ew

  push_cast at hu hv hw ⊢
  rw [hY,ht] at hu
  rw [hY,mul_one] at hv hw
  have hU : (z:ZMod (E^3))-1 = U := by rw [←hu,add_sub_cancel_right]
  unfold scale at ht
  push_cast at ht
  have hV : (K:ZMod (E^3))-z = 2*M*V := by
    rw [h.weight,←ht]
    push_cast
    linear_combination (2*(M:ZMod (E^3)))*(-hv)
  rw [hU,hV,←ht]
  linear_combination ((U:ZMod (E^3))*2*M*V)*hw

theorem fibre_selection (h : Plan K R M k d p q Q) (hs : PrimeSelectionScaled K)
    (he : 0 < ε) (hE : E ≠ 0) (hcop : (base d q Q).Coprime E) (hz : GoodChart K E z) :
    ∃ m, Sample K ε m ∧ Fibre K E z m := by
  obtain ⟨a,b,hc⟩ := all_cells h
  have ha := admissible (a:=a) (b:=b) h (fun X Y hx hy => (hc X Y hx hy).2.1)
  obtain ⟨t,hp,ht⟩ := make_patch h hE hcop hz
  obtain ⟨X,Y,U,V,W,s,hX,hY,ho⟩ := prime_patch ha (dvd_mul_left _ _) hp hs he
  obtain ⟨hy,-,hm⟩ := hc X Y s.xclass s.yclass
  exact ⟨_,⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,h,s,hy,hm,rfl⟩,
    in_fibre h s ((hX.mul_left (2*M*d^2)).trans ht) hY ho⟩

end ReciprocalSums.RecurrenceGap
