import DotsCMFiniteTest
import DotsHighWitness

/-! CP608–615. Fixed-conductor weights become characters only at
the stated arithmetic height. The identity below holds in all
coefficient charts, without a topology on any localized ring. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Derivative.Distribution.Fixed
open Evaluation Center AstraSelmer G5.AstraTate G5.AstraShear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}

section
open PowerSeries
theorem ring_primary (π : ArithmeticFiber n →+* R) :
    ringHeight π primary=ζAt π := by
  change π (bounded _ (PowerSeries.map (specialize (two_mem two_adic_irreducible) n)
       (swapVars ℤ_[2] (1+X))))=_
  rw [map_add,map_one,swap_X,←map_one (PowerSeries.C (R:=PowerSeries ℤ_[2])),←map_add,
      map_C,specialize_generator]
  rfl

theorem ring_constants (π : ArithmeticFiber n →+* R) (a : ℤ_[2]) :
    ringHeight π (algebraMap ℤ_[2] IntegralSheet a) = coeffTo π a := by
  have h : swapVars ℤ_[2] (PowerSeries.C (PowerSeries.C a))=PowerSeries.C (PowerSeries.C a) := by
    apply PowerSeries.ext
    intro i
    apply PowerSeries.ext
    intro j
    change PowerSeries.coeff j (PowerSeries.coeff i (Horizontal.flip (PowerSeries.C (PowerSeries.C a)))) = _
    rw [coeff_flip]
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [coeff_C,hi,hj]
  have he := specialize_polynomial (two_mem two_adic_irreducible) n (Polynomial.C a)
  rw [Polynomial.coe_C] at he
  have hc : algebraMap ℤ_[2] IntegralSheet a = PowerSeries.C (PowerSeries.C a) := by
    exact PowerSeries.algebraMap_apply (R:=ℤ_[2]) (A:=PowerSeries ℤ_[2]) (r:=a)
  rw [hc]
  change π (bounded _ (PowerSeries.map (specialize (two_mem two_adic_irreducible) n)
    (swapVars ℤ_[2] (PowerSeries.C (PowerSeries.C a))))) = _
  rw [h,map_C,he]
  rfl

end

def ιn (ξ:ArithmeticFiber n →+* R) : RingAt n →+* R := ξ.comp (rootToFiber n)

theorem scalars [Nontrivial R] (ξ:ArithmeticFiber n →+* R) :
    Function.Injective (ιn ξ) := by
  obtain ⟨hd,hv,hm⟩ := value_ring two_adic_irreducible n
  have hu : Irreducible (coord n-1) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm
  have ht : coord n-1 ∣ (2:RingAt n) := by
    have hs : 1+specialize (two_mem two_adic_irreducible) n PowerSeries.X = coord n := by
      simpa only [map_add,map_one] using specialize_generator (two_mem two_adic_irreducible) n
    rw [←hs,add_sub_cancel_left]
    exact generator_divides two_adic_irreducible n
  have hunit : IsUnit (ιn ξ (coord n-1)) :=
    isUnit_of_dvd_unit (map_dvd (ιn ξ) ht) (by rw [map_ofNat];exact two_unit ξ)
  apply (injective_iff_map_eq_zero _).mpr
  intro t hz
  by_contra he
  obtain ⟨i,v,hv'⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible he hu
  rw [hv',map_mul,map_pow] at hz
  exact ((v.isUnit.map (ιn ξ)).mul (hunit.pow i)).ne_zero hz

def weights (w:K→*Cyc (n+1)) (j:K) : S := primary ^ (w j).toAdd.val

omit [Fintype K] in
theorem weights_one (w:K→*Cyc (n+1)) : weights w 1=1 := by
  simp [weights]

def atom (u:Ultrafilter I) (Δ:Distribution χ K) (U:Axes (Geom m))
    (a:I→ℕ) (C:I→Δ.π.ker→Geom m) (x:I→cutGroup χ) (j:K) : V ℤ_[2] :=
  fun r=>atU u fun i=>(Δ.points U (a i) (C i) (x i) j r:ℤ_[2])

theorem expand (d:K→S) (x:I→cutGroup χ) (r:Fin 2) :
    transfer u (fun _=>Δ) U a C (fun _=>d) x r =
      ∑j:K,d j * coeff (atom u Δ U a C x j r) := by
  apply tendsto_nhds_unique
    (toU u (fun i=>Δ.raw U (a i) (C i) d (x i) r))
  change Tendsto (fun i=>∑j:K,d j*(Δ.points U (a i) (C i) (x i) j r:S)) _ _
  refine tendsto_finsetSum _ fun j _=>?_
  apply tendsto_const_nhds.mul
  have hh := (coeff_cont.tendsto _).comp (toU u
    (fun i=>(Δ.points U (a i) (C i) (x i) j r:ℤ_[2])))
  simp only [Function.comp_def,map_intCast] at hh
  exact hh

def rawRoot (u:Ultrafilter I) (Δ:Distribution χ K) (U:Axes (Geom m))
    (a:I→ℕ) (C:I→Δ.π.ker→Geom m) (w:K→*Cyc (n+1)) (x:I→cutGroup χ) : V (RingAt n) :=
  fun r=>∑j:K,coord n ^ (w j).toAdd.val *
    AdjoinRoot.of (shift ℤ_[2] n) (atom u Δ U a C x j r)

theorem identified (ξ:ArithmeticFiber n →+* R) (x:I→cutGroup χ) (r:Fin 2) :
    chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ) x r =
      ιn ξ (rawRoot u Δ U a C w x r) := by
  rw [chosen,expand,rawRoot,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [weights,map_mul,map_pow,ring_primary,coeff,ring_constants,map_mul,map_pow]
  rfl

def signed (s:IndexAt n) (w:K→*Cyc (n+1)) (z:K→ℤ_[2]) :=
  (∑j:K,if (w j).toAdd=s then z j else 0)-
  (∑j:K,if (w j).toAdd=s+2^n then z j else 0)

theorem signed_root (s:IndexAt n) (x:I→cutGroup χ) (r:Fin 2) :
    readAt s (rawRoot u Δ U a C w x r) =
      signed s w (fun j=>atom u Δ U a C x j r) := by
  rw [rawRoot,map_sum,signed,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _=>read_weight s _ _

#print axioms ring_primary
#print axioms ring_constants
#print axioms scalars
#print axioms weights_one
#print axioms expand
#print axioms identified
#print axioms signed_root
end DotsCurve.Derivative.Distribution.Fixed
end

/-! CP616–621. On the actual common geometric kernel the stage
matrices remain honest even before specialization. After passing to
the stated cyclotomic root, a putative coboundary would give an
integral equation in the original, untwisted Tate lattice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace DotsCurve.Derivative.Distribution.Fixed
open Evaluation Center AstraSelmer G5.AstraTate G5.AstraShear Filter Matrix Inert TateImage Horizontal
open scoped Classical Topology PowerSeries.WithPiTopology
attribute [local instance] compact_sheet na_sheet

variable {χ:Quad ℚ} {m:ℚ} {K I R:Type*} [CommGroup K] [Fintype K]
    [CommRing R] {n:ℕ} {U:Axes (Geom m)}
    {u:Ultrafilter I} {Δ:Distribution χ K} {w:K→*Cyc (n+1)}
    {a:I→ℕ} {C:I→Δ.π.ker→Geom m}

omit [Fintype K] in
theorem at_kernel (x:I→cutGroup χ) (hx:∀i, Δ.π (x i)=1) :
    FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) x =
      (TateImage.limit u (overCut U χ) x).map coeff := by
  apply tendsto_nhds_unique (matrixAt_tendsto u _)
  have hc : Continuous (fun y : T => y.map coeff) := continuous_id.matrix_map coeff_cont
  simp only [stage,hx,weights_one,one_smul]
  exact (hc.tendsto _).comp (ultra_tendsto u (fun i=>overCut U χ (x i)))

omit [Fintype K] in
theorem at_comm (x:cutGroup χ) (hx:x∈(commutator (cutGroup χ)).topologicalClosure) :
    FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) (fun _=>x) =
      (overCut U χ x).map coeff := by
  have hh : Δ.π x=1 :=
    (commutator (cutGroup χ)).topologicalClosure_minimal (comm_trivial Δ.π)
      (Δ.π.ker.isClosed_of_isOpen Δ.openKer) hx
  rw [at_kernel _ (fun _=>hh),limit_const]

omit [Fintype K] in
theorem fixed_probe (r:Probes U χ) (ξ:ArithmeticFiber n →+* R) (v:V R) :
    offsets r (fun x=>(FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) x).map
      (ringHeight ξ) *ᵥ v-v)=(4:R) • v := by
  funext j
  fin_cases j <;> simp [offsets,at_comm r.x r.xc,at_comm r.y r.yc,
    r.xu,r.yl,upper,lower,map_ofNat]

theorem shadow (r:Probes U χ) [Nontrivial R] (ξ:ArithmeticFiber n →+* R)
    (hh:¬ Essential u (fun _=>Δ) U a C (fun _=>weights w) ξ)
    (x:I→cutGroup χ) (hx:∀i, Δ.π (x i)=1) :
    let g:=TateImage.limit u (overCut U χ) x
    let f:=rawRoot u Δ U a C w
    (4:RingAt n) • f x=g.map (AdjoinRoot.of (shift ℤ_[2] n)) *ᵥ offsets r f-offsets r f := by
  let z := chosen u (fun _=>Δ) U a C (fun _=>weights w) (ringHeight ξ)
  let ρ := fun y=>(FiniteModel.action u (stage U (fun _=>Δ) (fun _=>weights w)) y).map
      (ringHeight ξ)
  obtain ⟨v,hv⟩ := not_not.mp hh
  have he : z=fun y=>ρ y *ᵥ v-v := funext hv
  have hf : offsets r z=(4:R) • v := by rw [he];exact fixed_probe r ξ v
  have hd : (4:R) • z x=ρ x *ᵥ offsets r z-offsets r z := by
    rw [hf,he,mulVec_smul,smul_sub]
  have hc (t:ℤ_[2]) : ringHeight ξ (coeff t)=ιn ξ (AdjoinRoot.of (shift ℤ_[2] n) t) :=
    ring_constants ξ t
  have ho (j:Fin 2) :
      offsets r z j=ιn ξ (offsets r (rawRoot u Δ U a C w) j) := by
    fin_cases j
    · exact identified ξ _ _
    · exact identified ξ _ _
  funext j
  apply scalars ξ
  have hhj := congrFun hd j
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mulVec,dotProduct,Fin.sum_univ_two,
    ρ,at_kernel x hx,Matrix.map_apply,hc,ho] at hhj
  rw [show z x j=ιn ξ (rawRoot u Δ U a C w x j) from identified ξ x j] at hhj
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.map_apply,map_sub,map_add,map_mul,map_ofNat] using hhj

def minusVec (s:IndexAt n) (u:Ultrafilter I) (Δ:Distribution χ K) (U:Axes (Geom m))
    (a:I→ℕ) (C:I→Δ.π.ker→Geom m) (w:K→*Cyc (n+1)) (x:I→cutGroup χ) : V ℤ_[2] :=
  fun j=>readAt s (rawRoot u Δ U a C w x j)

theorem projected (s:IndexAt n) (r:Probes U χ) [Nontrivial R] (ξ:ArithmeticFiber n →+* R)
    (hh:¬ Essential u (fun _=>Δ) U a C (fun _=>weights w) ξ)
    (x:I→cutGroup χ) (hx:∀i, Δ.π (x i)=1) :
    let g:=TateImage.limit u (overCut U χ) x
    let h:=minusVec s u Δ U a C w
    (4:ℤ_[2]) • h x=g *ᵥ offsets r h-offsets r h := by
  let h:=minusVec s u Δ U a C w
  let f:=rawRoot u Δ U a C w
  have hc (z:ℤ_[2]) (y:RingAt n) :
      readAt s (AdjoinRoot.of (shift ℤ_[2] n) z*y)=z*readAt s y := by
    rw [←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,map_smul,smul_eq_mul]
  have ho (j:Fin 2) : readAt s (offsets r f j)=offsets r h j := by fin_cases j <;> rfl
  have h4 (y:RingAt n) : readAt s (4*y)=4*readAt s y := by
    simpa only [map_ofNat] using hc 4 y
  funext j
  have he := congrArg (readAt s) (congrFun (shadow r ξ hh x hx) j)
  change readAt s (((4:RingAt n) • f x) j) =
    readAt s ((((TateImage.limit u (overCut U χ) x).map
      (AdjoinRoot.of (shift ℤ_[2] n))) *ᵥ offsets r f-offsets r f) j) at he
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mulVec,dotProduct,Fin.sum_univ_two,
    Matrix.map_apply,map_sub,map_add,h4,hc,ho] at he
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mulVec,dotProduct,Fin.sum_univ_two]
  exact he

#print axioms at_kernel
#print axioms at_comm
#print axioms fixed_probe
#print axioms shadow
#print axioms projected
end DotsCurve.Derivative.Distribution.Fixed
end