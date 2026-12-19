import ReciprocalSums.DescentCohomology.CTVoice
import ReciprocalSums.DescentCohomology.CTCargo
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # Ordinary centre length on the strict presentation
A limit of the actual square relations, before any extension of the
coefficient field, has a linear central pencil. Its characteristic-zero
order is exactly the dimension of the generalized zero eigenspace of
the induced U-action. No estimate of multiplicity by matrix size is
substituted for this equality. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open Artin ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.DescentCohomology.Nine PowerSeries PowerSeries.WithPiTopology Matrix Module Filter
open scoped Classical Topology PowerSeries.WithPiTopology

local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
variable {J:Type} [Fintype J] [DecidableEq J] {ι:Type} {V:Filter ι}
variable {B:Matrix J J Sheet} {M:ι→Matrix J J Sheet}

def gear (B:Matrix J J Sheet) : Matrix J J O :=
  Matrix.of fun i j=> -constantCoeff (constantCoeff (B i j))

def LinearFace (B:Matrix J J Sheet) : Prop :=
  constantCoeff.mapMatrix B=(X:PowerSeries O) • 1-(C:O→+*PowerSeries O).mapMatrix (gear B)

theorem gear_sheet {b:ℕ} (A:Matrix J J (ZMod 2)) (g p:J→J×Fin (b+1)→ℕ) :
    gear (sheet A g p)=pin A g := by
  apply Matrix.ext
  intro i j
  have eq:=congrArg (fun Z:Matrix J J (PowerSeries O)=>constantCoeff (Z i j)) (pin_sheet A g p)
  have hz:constantCoeff (constantCoeff (sheet A g p i j))= -pin A g i j := by
    simpa only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,constantCoeff_X,zero_mul,zero_sub,
      constantCoeff_C] using eq
  exact (congrArg Neg.neg hz).trans (neg_neg _)

theorem face_sheet {b:ℕ} (A:Matrix J J (ZMod 2)) (g p:J→J×Fin (b+1)→ℕ) :
    LinearFace (sheet A g p) := by rw [LinearFace,gear_sheet,pin_sheet]

omit [Fintype J] [DecidableEq J] in
theorem gear_continuous (i j:J) :
    Continuous (fun B:Matrix J J Sheet=>gear B i j) :=
  ((continuous_constantCoeff O).comp
    ((continuous_constantCoeff _).comp (continuous_id.matrix_elem i j))).neg

theorem face_limit [V.NeBot] (hm:Tendsto M V (𝓝 B)) (hf:∀ᶠ i in V,LinearFace (M i)) :
    LinearFace B := by
  apply Matrix.ext
  intro u v
  have h₀:=((continuous_constantCoeff _).comp
    (continuous_id.matrix_elem u v)).tendsto B |>.comp hm
  have h₁:Continuous (fun D:Matrix J J Sheet=>
      ((X:PowerSeries O) • (1:Matrix J J (PowerSeries O))) u v-C (gear D u v)) :=
    continuous_const.sub (continuous_C.comp (gear_continuous u v))
  have h₂:∀ᶠ i in V,constantCoeff (M i u v)=
      ((X:PowerSeries O) • (1:Matrix J J (PowerSeries O))) u v-C (gear (M i) u v) :=
    hf.mono (fun i hi=>congrArg (fun N:Matrix J J (PowerSeries O)=>N u v) hi)
  exact tendsto_nhds_unique (h₀.congr' h₂) ((h₁.tendsto B).comp hm)

theorem honest_order {P:Polynomial k} (hp:P≠0) :
    order (P:PowerSeries k)=P.natTrailingDegree := by
  rw [order_eq_nat]
  simp only [Polynomial.coeff_coe]
  exact ⟨Polynomial.mem_support_iff.mp (Polynomial.natTrailingDegree_mem_support_of_ne_zero hp),
    fun _ h=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h⟩

def turnstile (B:Matrix J J Sheet) : Matrix J J k :=
  (algebraMap O k).mapMatrix (gear B)

abbrev Core (B:Matrix J J Sheet) :=
  Module.End.maxGenEigenspace (turnstile B).mulVecLin (0:k)

theorem centre_polynomial (h:LinearFace B) :
    up (constantCoeff B.det)=((turnstile B).charpoly:PowerSeries k) := by
  let q:Polynomial k→+*PowerSeries k:=Polynomial.coeToPowerSeries.ringHom
  have hc:q.mapMatrix (turnstile B).charmatrix=up.mapMatrix (constantCoeff.mapMatrix B) := by
    apply Matrix.ext
    intro i j
    rw [RingHom.mapMatrix_apply,Matrix.map_apply,charmatrix_apply,map_sub,h]
    by_cases h₀:i=j
    · subst j
      simp [q,turnstile,up]
    simp [q,turnstile,up,h₀]
  rw [RingHom.map_det,RingHom.map_det,←hc,←RingHom.map_det,←Matrix.charpoly]
  rfl

theorem centre_order (h:LinearFace B) :
    order (up (constantCoeff B.det))=(finrank k (Core B):ℕ∞) := by
  rw [centre_polynomial h,honest_order (charpoly_monic _).ne_zero,
    Core,LinearMap.finrank_maxGenEigenspace_zero_eq,charpoly_mulVecLin]

theorem finite_horizon {x:J→k} :
    x∈Core B ↔ (turnstile B)^Fintype.card J *ᵥ x=0 := by
  rw [Core,Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,finrank_pi,zero_smul,sub_zero]
  rw [←Matrix.toLin'_apply',←Matrix.toLin'_pow,Matrix.toLin'_apply]

end ReciprocalSums.DescentCohomology.Centre
end
