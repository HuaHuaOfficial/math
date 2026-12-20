import ReciprocalSums.Arithmetic.RamStrict
import ReciprocalSums.ScalarActions.Support

/-!
# Unramifiedness over the rational prime two

The primary split basis gives two coprime dyadic ideals of norm two.
This excludes any ramification in the quadratic base. Unramifiedness
outside the tame pair then passes to absolute unramifiedness at two.
-/
noncomputable section
namespace ReciprocalSums.TameSymbols
open Ideal NumberField ReciprocalSums.QuadraticOrders IsDedekindDomain
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {d r : ℕ} [hr : Fact r.Prime] {δ ω : 𝓞 K} {f : 𝓞 K →+* ZMod r}

theorem split_simple (hd : d.Prime) (hm : d%8=7)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (v : HeightOneSpectrum (𝓞 K)) : ¬ span {(2:𝓞 K)} ≤ v.asIdeal^2 := by
  intro h
  rw [←Ideal.dvd_iff_le,←dyadic_mul (omega_even hm hδ hw),sq] at h
  have hu : v.asIdeal ∣ dyadic ω*dyadic (1-ω) := dvd_trans (dvd_mul_right _ _) h
  obtain ⟨h₁,h₂⟩ := dyadic_norm hd hm hδ hw
  have hdv : v.asIdeal ∣ dyadic ω ∧ v.asIdeal ∣ dyadic (1-ω) := by
    rcases v.prime.dvd_or_dvd hu with ha|ha
    · rw [←ReciprocalSums.Arithmetic.Scalar.dyadic_factor _ h₁ ha] at h
      exact ⟨ha,(mul_dvd_mul_iff_left v.prime.ne_zero).mp h⟩
    · rw [←ReciprocalSums.Arithmetic.Scalar.dyadic_factor _ h₂ ha] at h
      exact ⟨(mul_dvd_mul_iff_right v.prime.ne_zero).mp h,ha⟩
  have he := sup_le (Ideal.dvd_iff_le.mp hdv.1) (Ideal.dvd_iff_le.mp hdv.2)
  rw [dyadic_sup] at he
  exact v.isPrime.ne_top (top_unique he)

theorem split_unramified (hd : d.Prime) (hm : d%8=7)
    (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ) :
    Algebra.IsUnramifiedIn (𝓞 K) (span {(2:ℤ)}) := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP hPo
  let p := span {(2:ℤ)}
  have hp : p≠⊥ := mt span_singleton_eq_bot.mp (by norm_num)
  have hl : p.map (algebraMap ℤ (𝓞 K))≤P :=
    map_le_iff_le_comap.mpr (Ideal.over_def P p).le
  have hm' : p.map (algebraMap ℤ (𝓞 K))=span {(2:𝓞 K)} := by
    rw [show p=span {(2:ℤ)} from rfl,Ideal.map_span,Set.image_singleton,map_ofNat]
  rw [←ramificationIdx'_eq_ramificationIdx p P hp,←not_ne_iff,ramificationIdx'_ne_one_iff hl,hm']
  exact split_simple hd hm hδ hw ⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot hp P⟩

theorem ram_two (hd : d.Prime) (hm : d%8=7) (hδ : δ^2=-(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hr8 : r%8=1) (hun : UnramifiedTame f L) :
    Algebra.IsUnramifiedIn (𝓞 L) (span {(2:ℤ)}) := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP hPo
  let p := span {(2:ℤ)}
  have hp : p≠⊥ := mt span_singleton_eq_bot.mp (by norm_num)
  let u := under (𝓞 K) P
  have ho : P.LiesOver u := by rw [liesOver_iff]
  have hu : u.LiesOver p := by
    rw [liesOver_iff,show u=under (𝓞 K) P from rfl,under_under,←P.over_def p]
  have hu' : u.IsPrime := inferInstanceAs ((under (𝓞 K) P).IsPrime)
  let v : HeightOneSpectrum (𝓞 K) := ⟨u,hu',ne_bot_of_liesOver_of_ne_bot hp u⟩
  have hv (g : 𝓞 K →+* ZMod r) : v≠place g := by
    intro he
    have hh : (2:𝓞 K) ∈ v.asIdeal := by
      change (2:𝓞 K) ∈ u
      simpa using (mem_of_liesOver u p 2).mp (mem_span_singleton_self (2:ℤ))
    rw [he] at hh
    have h : g (2:𝓞 K)=0 := hh
    rw [map_ofNat] at h
    have hn : r∣2 := (CharP.cast_eq_zero_iff (ZMod r) r 2).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) hn
    have := hr.out.one_lt
    omega
  have hu0 := (split_unramified hd hm hδ hw).ramificationIdx_eq_one hu
  have hu1 : Algebra.IsUnramifiedIn (𝓞 L) u := hun v (hv _) (hv _)
  rw [ramificationIdx_tower u P,hu0,hu1.ramificationIdx_eq_one ho,one_mul]

end ReciprocalSums.TameSymbols
