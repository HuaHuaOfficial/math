import ReciprocalSums.RayClassGroups.Calibrate

/-!
# Recovering the last tame digit

For a one-sided character φ of order 2^n, let C lift its rational
transfer to order 2^(n+1). Then Dφ / C is anticyclotomic, where D is the
inclusion that doubles exponents. Its value at the chosen inertia is 1
in additive notation. We require only 2^(n+1) dividing r−1.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open scoped Classical Pointwise
variable {H : Subgroup GI} [H.Normal] {π : ZI} {s : H} {c : GI}
    {n r j : ℕ} [hr : Fact r.Prime] {φ : H →* Digit n}

theorem transfer_off (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H)
    (hπ : π∣(r:ZI)^j) (h : Supported π φ) :
    ∀ g∈Outside r, transfer hc hc₂ h₂ φ g=1 := by
  rintro g ⟨p,hp,he,hg⟩
  have hu := mt (Nat.prime_dvd_prime_iff_eq hp hr.out).mp he
  by_cases hh : g∈H
  · rw [transfer_in _ _ _ _ hh]
    exact (congrArg₂ (·*·) (h _ (inertia_off hu hπ hg))
      (h _ (inertia_off hu hπ (at_conj hg c)))).trans (one_mul _)
  have hgg : g^2∈H := by
    have hh' : g*c⁻¹∈H := by
      have ht := (inferInstance : H.Normal).conj_mem _ (h₂ g hh) c
      rwa [←mul_assoc,←sq,hc₂,one_mul] at ht
    simpa only [mul_assoc,inv_mul_cancel_left,sq] using H.mul_mem hh' (h₂ g hh)
  rw [transfer_out _ _ _ _ hh hgg]
  exact h _ (inertia_off hu hπ hg.sq)

theorem full_digit (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H) (ho : IsOpen (H:Set GI))
    (hr8 : r%8=1) (hdiv : 2^(n+1)∣r-1) (hn : 0<n)
    (hπ : π∣(r:ZI)^j) (hs : Off π (c*s.val*c⁻¹))
    (hφ : Continuous φ) (hval : φ s=Multiplicative.ofAdd 1) (h : Supported π φ) :
    ∃ χ : H →* Digit (n+1), Signed r s χ := by
  let T := transfer hc hc₂ h₂ φ
  have hT : T s.val=Multiplicative.ofAdd 1 := by
    rw [show T s.val=φ s*φ (adj H c s) from transfer_in _ _ _ _ s.property,
      hval,h (adj H c s) hs,mul_one]
  obtain ⟨C,hC,hI,hE,hY⟩ := calibrate hr8 hdiv hn T
    (transfer_continuous _ _ _ _ ho hφ) (transfer_off hc hc₂ h₂ hπ h) hT
  obtain ⟨D,hD,hgen⟩ := up_exists n
  let χ := (D.comp φ)/(C.comp H.subtype)
  refine ⟨χ,?_,?_,?_,?_⟩
  · have hd : Continuous D := continuous_of_discreteTopology
    exact (hd.comp hφ).div' (hC.comp continuous_subtype_val)
  · change D (φ s)/C s.val=_
    rw [hval,hgen,hE,sq,mul_div_cancel_right]
  · intro x hx
    change D (φ x)/C x.val=1
    rw [h x (hx.divisor hπ),map_one,hI _ hx,div_one]
  intro u hu x y hy
  have ht : T x.val=φ x*φ y := by
    have hy' : y=adj H u x := Subtype.ext hy
    rw [hy']
    exact transfer_any hc hc₂ h₂ φ x.property hu
  have hcy : C y.val=C x.val := by
    rw [hy,map_mul,map_mul,map_inv,mul_comm (C u),mul_assoc,mul_inv_cancel,mul_one]
  have hpair : D (φ x) * D (φ y)=(C x.val)^2 := by
    rw [←map_mul,←ht,←hY,hD]
  change D (φ y)/C y.val=(D (φ x)/C x.val)⁻¹
  rw [hcy,←mul_eq_one_iff_eq_inv,div_mul_div_comm,mul_comm (D (φ y)),hpair,sq,div_self']

end ReciprocalSums.RayClassGroups
