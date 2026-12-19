import ReciprocalSums.Descent.SplitPrimes.Log

/-! Rationality and a first, *height-dependent*, integral
denominator for the true two-sided finite interpolation.  The bound
does not imply a bounded family as the height tends to infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
variable {F:Type} [Field F] {n:ℕ}

theorem reciprocal_char (η:AddChar (ZMod (2^n)) F) (ζ:AddChar (R n) F) :
    kernel η⁻¹ ζ 1=∑x:R n,invChar η x*ζ x := by
  let S := Finset.univ.image (fun x:U n=>(x:R n))
  have hS : (∑ x ∈ S,invChar η x*ζ x)=∑x:R n,invChar η x*ζ x := by
    refine Finset.sum_subset (Finset.subset_univ S) (fun x _ hx=>?_)
    have h : ¬ IsUnit x := by
      intro hu
      exact hx (Finset.mem_image.mpr ⟨hu.unit,Finset.mem_univ _,hu.unit_spec⟩)
    rw [invChar,dite_eq_right h,zero_mul]
  rw [←hS,kernel]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h=>Units.ext h)]
  refine Finset.sum_congr rfl (fun x _=>?_)
  have he : x.isUnit.unit=x := by exact Units.ext (IsUnit.unit_spec _)
  rw [one_mul,char,AddChar.inv_apply,neg_neg,invChar,dite_eq_left x.isUnit,he]

theorem gauss_pair {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive) :
    kernel η ζ 1 * kernel η⁻¹ ζ 1=(2:F)^(n+2) := by
  have h := invert η ζ hζ (-1)
  have hd : Dyadic.digit n (-1)=0 := (digit_kernel _ _).mpr (.inr rfl)
  rw [reciprocal_char,Finset.mul_sum]
  simp only [R,char,hd,neg_zero,AddChar.map_zero_eq_one,mul_one,Units.val_neg,
    Units.val_one,mul_neg,neg_neg,ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [←h]
  exact Finset.sum_congr rfl (fun x _=>by rw [←mul_assoc,←support η ζ hn hη x])

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius IsUltrametricDist NumberField ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical
local notation "K₂" => ℂ_[2]
variable {J:Type} [Fintype J] {F:Type} [Field F] {n p:ℕ} {χ:Quad ℚ}
    {W:Type} [Field W] [NumberField W] {m δ:ℚ} {ρ:AA→+*K₂}

theorem spectrum (i:J→ZMod (2^n)) (Y:J→F) (η:AddChar (ZMod (2^n)) F) :
    (∑t,η t * cross i Y t)=(∑j,η (i j)*Y j)*(∑k,η⁻¹ (i k)*Y k) := by
  unfold cross
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _=>?_)
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.inv_apply]
  ring

theorem spectral_pair {η:AddChar (ZMod (2^n)) F} {ζ:AddChar (R n) F}
    [CharZero F] (hn:0<n) (hη:η.IsPrimitive) (hζ:ζ.IsPrimitive)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (G:Geom m→+F) (Y:Disk (𝓞 W) n→Geom m) :
    (2:F)^(n+2) * paired η ζ a G Y = ∑t,η t * cross (coord a) (G ∘ Y) t := by
  rw [←gauss_pair hn hη hζ,paired,mul_mul_mul_comm,global_fourier η ζ a hn hη hζ,
      global_fourier η⁻¹ ζ a hn (backwards hη) hζ,spectrum]
  rfl

omit [Fintype J] in
theorem unit_sum (f:J→K₂) (h:∀j,‖f j‖≤1) (s:Finset J) :
    ‖∑ j ∈ s,f j‖≤1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    exact Tate.add_norm_le (h j) ih

theorem integral_cross {i:J→ZMod (2^n)} {Y:J→Geom m} {G:Geom m→+K₂}
    (hc:Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Shift i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Tube.tag ρ (δ:K₂) (Y j)‖≤1) (t:ZMod (2^n)) :
    ∃q:ℤ_[2],algebraMap ℚ_[2] K₂ (q:ℚ_[2])=cross i (G ∘ Y) t := by
  obtain ⟨q,hq⟩ := hc.cross h hd hs hb t
  have hl : ‖q‖≤1 := by
    have hn : ‖algebraMap ℚ_[2] K₂ q‖=‖q‖ := PadicComplex.norm_extends' 2 q
    rw [←hn,hq,cross]
    refine unit_sum _ (fun j=>unit_sum _ (fun k=>?_) _) _
    split_ifs
    · exact Tube.mul_unit (hc.bounded (hb j)) (hc.bounded (hb k))
    simp
  exact ⟨⟨q,hl⟩,hq⟩

theorem single_ring {a:ClassGroup (𝓞 W)→ℤ_[2]} {Y:Disk (𝓞 W) n→Geom m} {G:Geom m→+K₂}
    (hc:Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Shift (coord a) Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Tube.tag ρ (δ:K₂) (Y j)‖≤1) (hn:0<n) :
    ∃b:ZMod (2^n)→ℤ_[2], ∀ (η:AddChar (ZMod (2^n)) K₂) (ζ:AddChar (R n) K₂),
    η.IsPrimitive → ζ.IsPrimitive →
    (2:K₂)^(n+2)*paired η ζ a G Y = ∑t,η t * algebraMap ℚ_[2] K₂ (b t:ℚ_[2]) := by
  choose b hb' using integral_cross hc h hd hs hb
  refine ⟨b,fun η ζ hη hζ=>?_⟩
  simp only [hb',spectral_pair hn hη hζ]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
