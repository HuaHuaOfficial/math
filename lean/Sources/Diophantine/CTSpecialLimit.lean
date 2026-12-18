import DotsCTPeriod

/-! # Taking simultaneous integral limits at a fixed primitive character

The full power series is represented in the original two-variable chart.
Instead of assuming that the cyclotomic ring has some auxiliary topology,
lift the error to an honest two-variable series and take compact limits
there. This also retains the exact power of two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace DotsCT.Ink
open PowerSeries DotsCurve.Horizontal Filter PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology
local notation "O" => ℤ_[2]
variable {n:ℕ} {S:Type} [CommRing S]

theorem extend_wrap (e:Tape→+*S) (h:ℕ) :
    tame e (C (wrap h))=wrap h := by
  change PowerSeries.map e (swapVars O (C (wrap h)))=_
  simp only [wrap,map_sub,map_add,map_one,map_pow,swap_u,PowerSeries.map_X]

theorem extend_scalar (e:Tape→+*S) (d:O) :
    tame e (C (C d))=C (e (C d)) := by
  change PowerSeries.map e (swapVars O (C (C d)))=_
  rw [swap_c,PowerSeries.map_C]

theorem extend_surj {e:Tape→+*S} (hs:Function.Surjective e) :
    Function.Surjective (tame e) :=
  (PowerSeries.map_surjective _ hs).comp (swapVars O).surjective

theorem extend_kernel {e:Tape→+*S} (hk:∀z,e z=0 ↔ test X n ∣ z) (F:Sheet O) :
    tame e F=0 ↔ test X n ∣ F := by
  constructor
  · intro hz
    change PowerSeries.map e (swapVars O F)=0 at hz
    obtain ⟨c,hc⟩:=(lift_kernel e hk _).mp hz
    refine ⟨(swapVars O).symm c,(swapVars O).injective ?_⟩
    rw [map_mul,swap_test,RingEquiv.apply_symm_apply,hc]
  rintro ⟨c,rfl⟩
  have he:e (test X n)=0:=(hk _).mpr (dvd_refl _)
  rw [map_mul,show tame e (test X n)=0 by
    change PowerSeries.map e (swapVars O (test X n))=0
    rw [swap_test,PowerSeries.map_C,he,map_zero],zero_mul]

theorem extend_clear {e:Tape→+*S} (hs:Function.Surjective e)
    (hk:∀z,e z=0 ↔ test X n ∣ z) (F:Sheet O) (h:ℕ) :
    wrap h ∣ tame e F ↔ ∃A B:Sheet O,F=C (wrap h)*A+test X n*B := by
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨A,rfl⟩:=extend_surj hs a
    have hz:tame e (F-C (wrap h)*A)=0 := by rw [map_sub,map_mul,extend_wrap,ha,sub_self]
    obtain ⟨B,hB⟩:=(extend_kernel hk _).mp hz
    exact ⟨A,B,by rw [←hB];abel⟩
  rintro ⟨A,B,rfl⟩
  rw [map_add,map_mul,extend_wrap,(extend_kernel hk _).mpr (dvd_mul_right (test X n) B),add_zero]
  exact dvd_mul_right _ _

variable {ι:Type} {V:Ultrafilter ι} {h:ι→ℕ} {x y:ι→Sheet O} {X₀ Y₀:Sheet O}

theorem extend_limit {e:Tape→+*S} (hs:Function.Surjective e)
    (hk:∀z,e z=0 ↔ test X n ∣ z) (hh:Tendsto h V atTop)
    (hx:Tendsto x V (𝓝 X₀)) (hy:Tendsto y V (𝓝 Y₀))
    (he:∀ᶠ i in V,wrap (h i) ∣ tame e (x i)-tame e (y i)) :
    tame e X₀=tame e Y₀ := by
  have ex (i:ι) : ∃A B:Sheet O,wrap (h i) ∣ tame e (x i-y i) →
      x i-y i=C (wrap (h i))*A+test X n*B := by
    by_cases ht:wrap (h i) ∣ tame e (x i-y i)
    · obtain ⟨A,B,hAB⟩:=(extend_clear hs hk _ _).mp ht
      exact ⟨A,B,fun _=>hAB⟩
    exact ⟨0,0,fun h=>False.elim (ht h)⟩
  choose a b hab using ex
  obtain ⟨A,hA⟩:=sheet_limit V a
  obtain ⟨B,hB⟩:=sheet_limit V b
  have hw:=((continuous_C (R:=Tape)).tendsto 0).comp (wrap_limit hh)
  have ht: Tendsto (fun i=>C (wrap (h i))*a i+test X n*b i) V
      (𝓝 (C (0:Tape)*A+test X n*B)) :=
    (hw.mul hA).add (tendsto_const_nhds.mul hB)
  rw [map_zero,zero_mul,zero_add] at ht
  have hl:Tendsto (fun i=>x i-y i) V (𝓝 (test X n*B)) := by
    refine ht.congr' ?_
    filter_upwards [he] with i hi
    exact (hab i (by rwa [map_sub])).symm
  rw [←sub_eq_zero,←map_sub,extend_kernel hk]
  exact ⟨B,tendsto_nhds_unique (hx.sub hy) hl⟩

theorem specialize_limit (h₂:(2:O)∈IsLocalRing.maximalIdeal O)
    (hh:Tendsto h V atTop)
    (hx:Tendsto x V (𝓝 X₀)) (hy:Tendsto y V (𝓝 Y₀))
    (he:∀ᶠ i in V,wrap (h i) ∣
      tame (specialize h₂ n) (x i)-tame (specialize h₂ n) (y i)) :
    tame (specialize h₂ n) X₀=tame (specialize h₂ n) Y₀ :=
  extend_limit (specialize_surj h₂ n) (specialize_kernel h₂ n) hh hx hy he

#print axioms extend_wrap
#print axioms extend_scalar
#print axioms extend_surj
#print axioms extend_kernel
#print axioms extend_clear
#print axioms extend_limit
#print axioms specialize_limit
end DotsCT.Ink
end
