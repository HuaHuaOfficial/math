import ReciprocalSums.LevelStructures.CrossKGood
import ReciprocalSums.LevelStructures.CrossKOrbit
import ReciprocalSums.SimultaneousPrimes.CrossFaces

/-! Actual strict and quadratic-twisted local primitives are unramified
outside the common support, at every conjugate chosen prime. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Frobenius G5.CTSk
open ReciprocalSums.Selmer (Γ Ω ι Quad Cuts closureMap over_base over_act resGal sign sign_one sign_inj map_sign)
open ReciprocalSums.EllipticCurves (Site atSite placeMap)
open ReciprocalSums.EllipticCurves.Center ReciprocalSums.DescentCohomology.Tame ReciprocalSums.RayClassGroups
open ReciprocalSums.WeilPairing.FixedOdd (Branch)
open scoped Classical

variable {α β : ℚ} {χ : Quad ℚ} {p ℓ : ℕ} [hp : Fact p.Prime]

theorem unit_after {x : ℚ} (hx : x≠0) (hn : x.num.natAbs<p) (hd : x.den<p) :
    ‖(x:ℚ_[p])‖=1 := by
  have hcp (n : ℕ) (h : n≠0) (ht : n<p) : p.Coprime n :=
    hp.out.coprime_iff_not_dvd.mpr (fun e => ht.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) e))
  have hn' : IsCoprime x.num (p:ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast]
    exact (hcp _ (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) hn).symm.gcd_eq_one
  have hv : ((x.num:ℚ_[p])/(x.den:ℚ_[p]))=(x:ℚ_[p]) := by
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using
      congrArg (fun z : ℚ => (z:ℚ_[p])) (Rat.num_div_den x)
  rw [←hv,norm_div,Padic.norm_intCast_eq_one_iff.mpr hn',
    Padic.norm_natCast_eq_one_iff.mpr (hcp _ x.den_nz hd),div_one]

theorem after_cutoff (ha : α≠0) (hb : β≠0) (hab : α≠β) (ht : twistCutoff α β<p) :
    p≠2 ∧ ‖(α:ℚ_[p])‖=1 ∧ ‖(β:ℚ_[p])‖=1 ∧ ‖(α:ℚ_[p])-β‖=1 := by
  unfold twistCutoff at ht
  rw [←Rat.cast_sub]
  exact ⟨by omega,unit_after ha (by omega) (by omega),unit_after hb (by omega) (by omega),
    unit_after (sub_ne_zero.mpr hab) (by omega) (by omega)⟩

variable {a : GI} {Q : Ideal ZI} [Q.IsPrime] [CharP (ZI ⧸ Q) p] {i : AA→+*PadicAlgCl p}
  {g : Γ ℚ_[p]}

theorem inertia_character [hl : Fact ℓ.Prime] (hχ : Cuts (-(ℓ:ℚ)) χ) (ho : p≠2)
    (hne : p≠ℓ) (hB : Branch p a Q i) (hg : InQ Q (atVertex p a g)) :
    χ (resGal (placeMap (vertex p)) g)=1 := by
  let j : AA→+*PadicAlgCl p := closureMap (placeMap (vertex p))
  obtain ⟨r,hr,he,hs⟩ := hχ
  have e : (j r)^2=ι ℚ_[p] (-(ℓ:ℚ_[p])) := by
    rw [←map_pow,he]
    have h := over_base (placeMap (vertex p)) (-(ℓ:ℚ))
    rw [map_neg (placeMap (vertex p)),map_natCast (placeMap (vertex p))] at h
    exact h
  have hn : ‖j r‖=1 := by
    have hu := Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes hp.out hl.out).mpr hne)
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (2:ℕ)≠0)).mp
    rw [←norm_pow,e,one_pow]
    exact (PadicAlgCl.norm_extends p (-(ℓ:ℚ_[p]))).trans ((norm_neg _).trans hu)
  have hg' : g (j r)=j r :=
    no_flip_square ho (fun _ h => hB.inertia hg h) (by rw [e];exact g.commutes _)
      (map_one g) ((norm_one).trans hn.symm)
  have hv := congrArg j (hs (resGal (placeMap (vertex p)) g))
  change closureMap (placeMap (vertex p)) (resGal (placeMap (vertex p)) g r) = _ at hv
  erw [over_act (placeMap (vertex p)) g r] at hv
  change g (j r) = j (sign (Ω ℚ) (χ (resGal (placeMap (vertex p)) g))*r) at hv
  rw [hg',map_mul,map_sign] at hv
  apply sign_inj (PadicAlgCl p)
  rw [sign_one]
  exact mul_right_cancel₀ ((map_ne_zero_iff j j.injective).mpr hr) (hv.symm.trans (one_mul _).symm)

private theorem local_zero (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (ht : twistCutoff α β<p) (hB : Branch p a Q i) (hg : InQ Q (atVertex p a g))
    {n : ℕ} {R : Geom α β} (hr : (2:ℕ)^n • R=0)
    {P : Geom (placeMap (vertex p) α) (placeMap (vertex p) β)}
    (he : act (stable (placeMap (vertex p) α) (placeMap (vertex p) β)) g P-P =
      place α β (vertex p) a R) : R=0 := by
  obtain ⟨ho,h₁,h₂,h₃⟩ := after_cutoff ha hb hab ht
  have hx := congrArg (fun z => (2:ℕ)^n • z) he
  rw [nsmul_sub,←map_nsmul,hr,map_zero] at hx
  have hz := sub_eq_zero.mp hx
  have hv : act (stable (placeMap (vertex p) α) (placeMap (vertex p) β)) g
      ((2:ℕ)^n • P)=(2:ℕ)^n • P := by
    change actHom (stable (placeMap (vertex p) α) (placeMap (vertex p) β)) g ((2:ℕ)^n • P) = _
    rw [map_nsmul]
    exact hz
  have hf := fixed_dyadic ho (g:=g) (fun _ h => hB.inertia hg h) h₁ h₂ h₃ n P hv
  apply place_injective α β (vertex p) a
  rw [map_zero,←he]
  exact sub_eq_zero.mpr hf

theorem regular_zero (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (F : (diagram α β).cycles) {n : ℕ} (hF : ∀ σ,(2:ℕ)^n • F.val σ=0)
    (ht : twistCutoff α β<p) (hB : Branch p a Q i) (hg : InQ Q (atVertex p a g)) :
    F.val (atVertex p a g)=0 := by
  obtain ⟨P,hP⟩ := AtSite.regular (vertex p) a F
  exact local_zero ha hb hab ht hB hg (hF _) (hP g)

theorem twisted_zero (ha : α≠0) (hb : β≠0) (hab : α≠β)
    [Fact ℓ.Prime] (hχ : Cuts (-(ℓ:ℚ)) χ) (F : ((diagram α β).twist χ).cycles)
    {n : ℕ} (hF : ∀ σ,(2:ℕ)^n • F.val σ=0)
    (ht : twistCutoff α β<p) (hne : p≠ℓ)
    (hB : Branch p a Q i) (hg : InQ Q (atVertex p a g)) :
    F.val (atVertex p a g)=0 := by
  obtain ⟨P,hP⟩ := local_twist (vertex p) a F
  have h := inertia_character hχ (after_cutoff ha hb hab ht).1 hne hB hg
  exact local_zero ha hb hab ht hB hg (hF _) (hP g h)

end ReciprocalSums.CrossPrime.Triad
