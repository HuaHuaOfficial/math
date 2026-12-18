import AstraDilation

/-! Support and differences under dilation into a cyclic group.
No coprimality between the dilation and the modulus is assumed. -/
open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace AstraMean.Lattice

def confined (X : ℕ) (f : ℤ → ℂ) := ∀ x, f x ≠ 0 → x.natAbs ≤ X

def delta {G : Type*} [Add G] (h : G) (f : G → ℂ) (x : G) :=
  f x * conj (f (x+h))

variable {t X P : ℕ} {f : ℤ → ℂ}

theorem confined.diff_closed (hf : confined X f) (h : ℤ) : confined X (delta h f) := by
  intro x hx
  exact hf x (fun he => hx (by simp [Lattice.delta,he]))

theorem confined.represent (hf : confined X f) (ht : 0 < t)
    {z : ZMod P} (hz : onCycle P (dilate t f) z ≠ 0) :
    ∃ x ∈ short X, z.valMinAbs = (t:ℤ)*x ∧ dir P (t:ℤ) x = z := by
  have hd : (t:ℤ) ∣ z.valMinAbs := by
    by_contra hn
    exact hz (by simp [onCycle,dilate,hn])
  obtain ⟨x,hx⟩ := hd
  have he : onCycle P (dilate t f) z = f x := by rw [onCycle,hx,dilate_mul ht]
  have hr := hf x (he ▸ hz)
  exact ⟨x,mem_Icc.mpr ⟨by omega,by omega⟩,hx,by
    rw [dir,← hx,ZMod.coe_valMinAbs]⟩

variable [NeZero P]

theorem cycle_dir {x : ℤ} (ht : 0 < t) (hP : 6*t*X < P)
    (hx : x.natAbs ≤ 3*X) :
    onCycle P (dilate t f) (dir P (t:ℤ) x) = f x := by
  unfold dir
  refine (onCycle_cast (dilate t f) ?_).trans (dilate_mul ht f x)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left t hx)).trans_lt
    ((show 2*(t*(3*X)) = 6*t*X by ring) ▸ hP)

theorem confined.cycle_delta (hf : confined X f) (ht : 0 < t) (hP : 6*t*X < P)
    {h : ℤ} (hh : h ∈ short (2*X)) :
    delta (dir P (t:ℤ) h) (onCycle P (dilate t f)) =
      onCycle P (dilate t (delta h f)) := by
  funext z
  by_cases hz : onCycle P (dilate t f) z = 0
  · rw [Lattice.delta,hz,zero_mul]
    unfold onCycle dilate at hz ⊢
    split at hz
    next hd =>
      rw [ite_eq_left hd,Lattice.delta,hz,zero_mul]
    next hd => rw [ite_eq_right hd]
  obtain ⟨x,hx,_,rfl⟩ := hf.represent ht hz
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  obtain ⟨hl',hr'⟩ := mem_Icc.mp hh
  have hx' : x.natAbs ≤ 3*X := by omega
  have hxh : (x+h).natAbs ≤ 3*X := by omega
  have he : dir P (t:ℤ) x + dir P (t:ℤ) h = dir P (t:ℤ) (x+h) := by
    simp only [dir,mul_add,Int.cast_add]
  rw [Lattice.delta,he,cycle_dir ht hP hx',cycle_dir ht hP hxh,cycle_dir ht hP hx']
  rfl

omit [NeZero P] in
theorem confined.outside (hf : confined X f) (ht : 0 < t) {z : ZMod P}
    (hz : z ∉ (short (2*X)).image (dir P (t:ℤ))) :
    delta z (onCycle P (dilate t f)) = 0 := by
  funext y
  by_cases h0 : onCycle P (dilate t f) y = 0
  · simp [Lattice.delta,h0]
  by_cases h1 : onCycle P (dilate t f) (y+z) = 0
  · simp [Lattice.delta,h1]
  obtain ⟨x,hx,_,he⟩ := hf.represent ht h0
  obtain ⟨w,hw,_,he'⟩ := hf.represent ht h1
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  obtain ⟨hl',hr'⟩ := mem_Icc.mp hw
  apply False.elim
  apply hz
  refine mem_image.mpr ⟨w-x,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have h : dir P (t:ℤ) (w-x) = dir P (t:ℤ) w - dir P (t:ℤ) x := by
    simp only [dir,mul_sub,Int.cast_sub]
  rw [h,he',he,add_sub_cancel_left]

end AstraMean.Lattice
#check AstraMean.Lattice.confined.cycle_delta
#print axioms AstraMean.Lattice.confined.cycle_delta
#print axioms AstraMean.Lattice.confined.outside
