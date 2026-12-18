import AstraCubeExpansion

/-! Identification of the real Boolean cube product with the integer
moment occurring in the prime-plus-semiprime comparison. -/
open Finset AstraMean.Lattice DotsCubeDensity
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace AstraMean.Cube

def realWeight (f : ℤ → ℝ) (x : ℤ) : ℂ := f x

theorem raw_zero (X : ℕ) (f : ℤ → ℝ) : raw 0 X f = ∑ x ∈ short X, f x := by
  have he : directions 0 (2*X) = univ := by
    ext h
    simp only [directions,Fintype.mem_piFinset,mem_univ,iff_true]
    exact fun i => Fin.elim0 i
  rw [raw,ambient,sum_product,he]
  refine sum_congr rfl ?_
  intro x _
  rw [Fintype.sum_unique,cubeProd,Fintype.prod_unique]
  simp [eval]

variable {X : ℕ} {f : ℤ → ℝ}

theorem shifted_sum (hf : confined X (realWeight f)) {x : ℤ} (hx : x ∈ short X) :
    ∑ a ∈ short (2*X), f (x+a) = ∑ y ∈ short X, f y := by
  let T := (short (2*X)).image (fun a => x+a)
  have hsub : short X ⊆ T := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    obtain ⟨h3,h4⟩ := mem_Icc.mp hy
    exact mem_image.mpr ⟨y-x,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  rw [sum_subset hsub]
  · exact (sum_image (show Set.InjOn (fun a : ℤ => x+a) ↑(short (2*X)) from
      fun _ _ _ _ h => add_left_cancel h)).symm
  · intro y _ hy
    by_contra hne
    have h := hf y (by simpa [realWeight] using hne)
    exact hy (mem_Icc.mpr ⟨by omega,by omega⟩)

theorem raw_one (hf : confined X (realWeight f)) :
    raw 1 X f = (∑ x ∈ short X, f x)^2 := by
  rw [raw_succ]
  simp_rw [raw_zero]
  rw [sum_comm,sq,sum_mul]
  refine sum_congr rfl ?_
  intro x hx
  rw [← mul_sum,shifted_sum hf hx]

theorem moment_raw (hf : confined X (realWeight f)) (r : ℕ) :
    integerMoment X r (realWeight f) = raw (r+1) X f := by
  induction r generalizing f with
  | zero =>
    rw [integerMoment,raw_one hf]
    simp [realWeight,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  | succ r ih =>
    rw [integerMoment,raw_succ]
    refine sum_congr rfl ?_
    intro a _
    have he : Lattice.delta a (realWeight f) = realWeight (fun t => f t*f (t+a)) := by
      funext x
      simp [Lattice.delta,realWeight]
    rw [he]
    exact ih (he ▸ hf.diff_closed a)

end AstraMean.Cube
#check AstraMean.Cube.moment_raw
#print axioms AstraMean.Cube.shifted_sum
#print axioms AstraMean.Cube.raw_one
#print axioms AstraMean.Cube.moment_raw
