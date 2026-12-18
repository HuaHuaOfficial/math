import AstraJointSign

/-!
The chosen signs are independent of the choice of a square root of 2.
Only split primes are needed for the family of signed radicals.
-/
set_option autoImplicit false
noncomputable section
namespace G5.AstraJoint

def splitSet (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun q => q%8=1 ∨ q%8=7)

theorem split_mem {S : Finset ℕ} {q : ℕ} :
    q ∈ splitSet S ↔ q∈S ∧ (q%8=1 ∨ q%8=7) := Finset.mem_filter

open scoped Classical in
def targetSign (q : ℕ) : ℤ :=
  if ∃ t : ZMod q, t^2=2 ∧ ¬IsSquare (2+t) then 1 else -1

theorem targetSign_cases (q : ℕ) : targetSign q = 1 ∨ targetSign q = -1 := by
  unfold targetSign
  split <;> simp

variable {q : ℕ} [Fact q.Prime]

theorem split_of_root (ho : Odd q) {t : ZMod q} (ht : t^2=2) :
    q%8=1 ∨ q%8=7 := by
  have hq := Nat.odd_iff.mp ho
  exact (ZMod.exists_sq_eq_two_iff (show q≠2 by omega)).mp
    ((isSquare_iff_exists_sq _).mpr ⟨t,ht.symm⟩)

theorem targetSign_spec (ho : Odd q) {t : ZMod q} (ht : t^2=2) :
    targetSign q = 1 ↔ ¬ IsSquare (2+t) := by
  have hq := Nat.odd_iff.mp ho
  have hp := (Fact.out : q.Prime).two_le
  have h₂ : (2:ZMod q) ≠ 0 := by
    simpa using (show ((2:ℕ):ZMod q)≠0 from
      (ZMod.natCast_eq_zero_iff _ _).not.mpr
        (fun h => (show 2<q by omega).not_ge (Nat.le_of_dvd (by decide) h)))
  have hs : IsSquare (2:ZMod q) := (isSquare_iff_exists_sq _).mpr ⟨t,ht.symm⟩
  have same (x : ZMod q) (hx : x^2=2) : IsSquare (2+t) ↔ IsSquare (2+x) := by
    have hh := conjugate_test (p:=q) (q:=2) (c:=2) (e:=1) (by norm_num)
      (by simpa using h₂) (by simpa using hs) ht hx
    simpa using hh.2
  unfold targetSign
  split
  · rename_i h
    obtain ⟨x,hx,hn⟩ := h
    exact ⟨fun _ h => hn ((same x hx).mp h),fun _ => rfl⟩
  rename_i h
  exact ⟨fun e => by omega, fun ht' => (h ⟨t,ht,ht'⟩).elim⟩

end G5.AstraJoint
#print axioms G5.AstraJoint.split_mem
#print axioms G5.AstraJoint.targetSign_cases
#print axioms G5.AstraJoint.split_of_root
#print axioms G5.AstraJoint.targetSign_spec
