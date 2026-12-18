import DotsSwapVariables

/-! CP149. Pass from coefficientwise specialization into the algebra
of character values to the horizontal congruence. Division is taken
in bounded series with 2 inverted, not arbitrary formal series over
the fraction field. -/
noncomputable section
namespace DotsCurve.Horizontal
open PowerSeries

section
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev invertTwo (S : Type*) [CommRing S] := Localization.Away (2:S)
def bounded (S : Type*) [CommRing S] : S →+* invertTwo S := algebraMap S _

theorem test_of_clear {P L B : R} {k : ℕ} (h : belongs P L (2^k*B)) :
    testMap P L ∣ testMap P B := by
  have hu : IsUnit (testMap P (2:R)) := by
    change IsUnit (algebraMap (testRing P) (testRational P) (Ideal.Quotient.mk _ 2))
    rw [map_ofNat]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hp : testMap P P = 0 := by
    change algebraMap (testRing P) (testRational P) (Ideal.Quotient.mk _ P) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton P)),map_zero]
  obtain ⟨a,b,h⟩ := h
  apply (hu.pow k).dvd_mul_left.mp
  rw [←map_pow,←map_mul,h,map_add,map_mul,hp,zero_mul,zero_add,map_mul]
  exact dvd_mul_right _ _

theorem test_of_surj {P L B : R} (ρ : R →+* S) (hs : Function.Surjective ρ)
    (hk : ∀ z, ρ z = 0 → P ∣ z) (h : bounded S (ρ L) ∣ bounded S (ρ B)) :
    testMap P L ∣ testMap P B := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨n,y,hy⟩ := IsLocalization.Away.surj (2:S) u
  obtain ⟨b,rfl⟩ := hs y
  have he : bounded S ((2:S)^n * ρ B) = bounded S (ρ L * ρ b) := by
    change u * (bounded S 2)^n = bounded S (ρ b) at hy
    rw [map_mul,map_pow,hu,mul_comm (bounded S 2 ^ n),mul_assoc,map_mul,hy]
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (2:S) he
  have hz : ρ (2^(m+n)*B - L*(2^m*b)) = 0 := by
    rw [map_sub,map_mul,map_mul,map_mul,map_pow,map_pow,map_ofNat,sub_eq_zero,
      pow_add,mul_assoc,hm]
    ring
  obtain ⟨a,ha⟩ := hk _ hz
  exact test_of_clear (k:=m+n) ⟨a,2^m*b,by linear_combination ha⟩
end

variable {O S : Type*} [CommRing O] [CommRing S]
def tame (e : PowerSeries O →+* S) : Sheet O →+* PowerSeries S :=
  (PowerSeries.map e).comp (swapVars O).toRingHom

theorem test_of_tame {L B : Sheet O} {n : ℕ} (e : PowerSeries O →+* S)
    (hs : Function.Surjective e) (hk : ∀ z, e z = 0 ↔ test X n ∣ z)
    (h : bounded _ (tame e L) ∣ bounded _ (tame e B)) :
    testMap (test X n) L ∣ testMap (test X n) B := by
  refine test_of_surj (tame e) ((PowerSeries.map_surjective _ hs).comp (swapVars O).surjective)
    (fun z hz => ?_) h
  change PowerSeries.map e (swapVars O z) = 0 at hz
  obtain ⟨c,hc⟩ := (lift_kernel e hk _).mp hz
  refine ⟨(swapVars O).symm c,(swapVars O).injective ?_⟩
  rw [map_mul,swap_test,RingEquiv.apply_symm_apply,hc]

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.test_of_clear
#print axioms DotsCurve.Horizontal.test_of_surj
#print axioms DotsCurve.Horizontal.test_of_tame
