import ReciprocalSums.CMForms.CMDivisors

/-! The orientation at arbitrary intermediate divisors really uses
the product of the corresponding prime ideals with multiplicities.
In particular there is no squarefree restriction on the walk. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Ideal
variable {A : Type} [CommRing A] [IsDedekindDomain A] [Infinite A]
    [Ring.HasFiniteQuotients A] {N:ℕ} [NeZero N]

omit [Ring.HasFiniteQuotients A] in
theorem branch_norm {d:ℕ} [NeZero d] (e : A →+* ZMod d) :
    absNorm (RingHom.ker e) = d := by
  rw [absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective e)).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

theorem branch_kernel (π : A →+* ZMod N) {s:List ℕ} (hd:s.prod∣N) :
    branch π s = RingHom.ker (Head.part π hd) := by
  induction s with
  | nil =>
    let : NeZero ([] : List ℕ).prod := ⟨by simp⟩
    have h : absNorm (RingHom.ker (Head.part π hd)) = 1 := by
      rw [branch_norm,List.prod_nil]
    rw [absNorm_eq_one_iff.mp h]
    simp [branch]
  | cons r s ih =>
    have hh := hd
    rw [List.prod_cons] at hd
    have hr := dvd_of_mul_right_dvd hd
    have hs := dvd_of_mul_left_dvd hd
    have : NeZero r := ⟨fun h => NeZero.ne N (by simpa [h] using hr)⟩
    have : NeZero s.prod := ⟨fun h => NeZero.ne N (by simpa [h] using hs)⟩
    rw [branch_cons,twig,dite_eq_left hr,ih hs]
    have hle : RingHom.ker (Head.part π hr)*RingHom.ker (Head.part π hs) ≤
        RingHom.ker (Head.part π hd) := by
      rw [Ideal.mul_le]
      intro x hx y hy
      obtain ⟨a,ha⟩ := ZMod.intCast_surjective (π x)
      obtain ⟨b,hb⟩ := ZMod.intCast_surjective (π y)
      change (ZMod.castHom hr (ZMod r)) (π x)=0 at hx
      change (ZMod.castHom hs (ZMod s.prod)) (π y)=0 at hy
      change (ZMod.castHom hd (ZMod (r*s.prod))) (π (x*y))=0
      rw [←ha,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
      rw [←hb,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at hy
      rw [map_mul,←ha,←hb,←Int.cast_mul,map_intCast,
        ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_mul]
      exact mul_dvd_mul hx hy
    obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr hle
    have h := congrArg (absNorm (S:=A)) hI
    rw [map_mul,map_mul,branch_norm,branch_norm,branch_norm] at h
    have ht := absNorm_eq_one_iff.mp (Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)) (h.symm.trans (mul_one _).symm))
    rw [hI,ht,Ideal.mul_top]
    exact congrArg (fun d : {d:ℕ // d∣N} => RingHom.ker (Head.part π d.property))
      (show (⟨r*s.prod,hd⟩ : {d:ℕ // d∣N}) = ⟨(r::s).prod,hh⟩ from
        Subtype.ext (show r*s.prod=(r::s).prod by rw [List.prod_cons]))
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end
