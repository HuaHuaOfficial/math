import AstraTateFinite

/-! Integral coordinates of the projective limit via the actual two-adic
    integer ring. We use all compatible integer representatives. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTate
variable {M : Type*} [AddCommGroup M] (U : Axes M)

abbrev digits (n : ℕ) : ℤ_[2] →+* ZMod (2^n) := PadicInt.toZModPow n

def Rep (x : ℕ → M) (a b : ℤ_[2]) : Prop :=
  ∀ n : ℕ, ∃ i j : ℤ, digits n a=i ∧ digits n b=j ∧ combine U n i j=x n

theorem integral_lift (f : ℕ → ℤ) (h : ∀ n, (2:ℤ)^n ∣ f (n+1) - f n) :
    ∃ a : ℤ_[2], ∀ n, digits n a=f n := by
  have hc : ∀ n, (↑(2:ℕ):ℤ)^n ∣ f (n+1) - f n := by simpa using h
  exact ⟨PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f 2 hc),
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f 2 hc⟩

theorem rep_exists (P : Tower M) :
    ∃ a b : ℤ_[2], Rep U P.point a b := by
  choose i j he using fun n => coordinates U n (kill P n)
  have hc (n : ℕ) : (2:ℤ)^n ∣ i (n+1)-i n ∧ (2:ℤ)^n ∣ j (n+1)-j n := by
    apply (coordinates_iff U n).mp
    rw [← combine_step,he,two_zsmul,P.step,he]
  obtain ⟨a,ha⟩ := integral_lift i (fun n => (hc n).1)
  obtain ⟨b,hb⟩ := integral_lift j (fun n => (hc n).2)
  exact ⟨a,b,fun n => ⟨i n,j n,ha n,hb n,he n⟩⟩

theorem rep_unique {x : ℕ → M} {a b c d : ℤ_[2]}
    (h : Rep U x a b) (g : Rep U x c d) : a=c ∧ b=d := by
  have he (n : ℕ) : digits n a=digits n c ∧ digits n b=digits n d := by
    obtain ⟨i,j,ha,hb,hx⟩ := h n
    obtain ⟨r,s,hc,hd,hy⟩ := g n
    have hh := (coordinates_iff U n).mp (hy.trans hx.symm)
    rw [ha,hb,hc,hd,ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub]
    simpa using hh
  exact ⟨PadicInt.ext_of_toZModPow.mp (fun n => (he n).1),
    PadicInt.ext_of_toZModPow.mp (fun n => (he n).2)⟩

end G5.AstraTate
#print axioms G5.AstraTate.rep_exists
#print axioms G5.AstraTate.rep_unique

