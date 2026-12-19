import ReciprocalSums.CMForms.CMNeighbour
import ReciprocalSums.KummerTheory.Paired

/-! An actual cartesian square, including the unchanged old kernel.
Here N may be even. The lower line is exactly the direction in the preceding diagram. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Frame ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical

variable {L M : PeriodPair} {a b d e : ℂ} {ι : AA →+* ℂ}
  {N q : ℕ} [Fact q.Prime] (C : Cover L M (ZMod N))
  (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e)
  (hn : ¬q∣N) (l : Option (ZMod q))

include hn D in
theorem carry (l : Option (ZMod q)) :
    ∃ u : (ZMod q)ˣ, ∀ j : ZMod q, (repRay L l j : ℂ) -
      (repRay M (direction (qray C l)) (j*(u:ZMod q)) : ℂ) ∈ M.lattice := by
  have hne : qray C l ≠ 0 := by
    intro h
    have he := (push_q C hn).1 (h.trans (map_zero (push (inc C) q)).symm)
    cases l with
    | none => exact one_ne_zero (congrArg Prod.fst he)
    | some => exact one_ne_zero (congrArg Prod.snd he)
  obtain ⟨u,hu⟩ := direction_scale hne
  have he : D.D.table ι D.eq (forward C (liftRay L l)) =
      D.axis (direction (qray C l)) (u:ZMod q) := by
    have hx : D.entry q (qray C l)=D.D.table ι D.eq (forward C (liftRay L l)) :=
      push_entry C D (ReciprocalSums.ComplexMultiplication.Analytic.ray q l 1)
    refine hx.symm.trans ((congrArg (D.entry q) hu).trans ?_)
    rw [map_nsmul]
    change (u:ZMod q).val • D.axis (direction (qray C l)) 1=_
    rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  refine ⟨u,fun j => ?_⟩
  apply (D.D.residue ι D.eq (forward C (repRay L l j))
    (repRay M (direction (qray C l)) (j*(u:ZMod q)))).mp
  rw [table_ray,repRay,map_nsmul,map_nsmul,he,←map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]

include C hn A D in
theorem pullback (l : Option (ZMod q)) :
    ∀ x : ℂ, x∈(neighbour L l).lattice → x∈M.lattice → x∈L.lattice := by
  obtain ⟨u,hu⟩ := carry C D hn l
  intro x hx hm
  obtain ⟨j,hj⟩ := (A.coverRay l).all x hx
  have h₁ : (repRay L l j:ℂ) ∈ M.lattice := by
    change (A.coverRay l).rep j ∈ M.lattice
    simpa only [sub_sub_cancel] using M.lattice.sub_mem hm (C.le hj)
  have h₂ : (repRay M (direction (qray C l)) (j*(u:ZMod q)):ℂ)∈M.lattice := by
    simpa only [sub_sub_cancel] using M.lattice.sub_mem h₁ (hu j)
  have hz := (D.coverRay (direction (qray C l))).sep (j*(u:ZMod q)) h₂
  have h₀ := (mul_eq_zero.mp hz).resolve_right u.ne_zero
  rwa [h₀,(A.coverRay l).zero,sub_zero] at hj

include hn A D in
theorem pushed (l : Option (ZMod q)) :
    (neighbour L l).lattice ≤ (neighbour M (direction (qray C l))).lattice ∧
    ∀ y ∈ (neighbour M (direction (qray C l))).lattice,
      ∃ z ∈ (neighbour L l).lattice, y-z∈M.lattice := by
  obtain ⟨u,hu⟩ := carry C D hn l
  let E := A.coverRay l
  let F := D.coverRay (direction (qray C l))
  constructor
  · intro z hz
    obtain ⟨j,hj⟩ := E.all z hz
    have h : E.rep j - F.rep (j*(u:ZMod q)) ∈ M.lattice := hu j
    have h₁ : E.rep j∈(neighbour M (direction (qray C l))).lattice := by
      simpa only [sub_add_cancel] using (neighbour M (direction (qray C l))).lattice.add_mem
        (F.le h) (F.mem (j*(u:ZMod q)))
    simpa only [sub_add_cancel] using (neighbour M (direction (qray C l))).lattice.add_mem
      (F.le (C.le hj)) h₁
  · intro y hy
    obtain ⟨i,hi⟩ := F.all y hy
    let j := i/(u:ZMod q)
    refine ⟨E.rep j,E.mem j,?_⟩
    have h : E.rep j - F.rep (j*(u:ZMod q)) ∈ M.lattice := hu j
    rw [show j*(u:ZMod q)=i from div_mul_cancel₀ _ u.ne_zero] at h
    have hh := M.lattice.sub_mem hi h
    rw [show y-F.rep i-(E.rep j-F.rep i)=y-E.rep j by abel] at hh
    exact hh

/-- Pulling the old N-level structure across the actual q neighbour
does not change any of its chosen representatives. -/
def across (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (D : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e)
    (hn : ¬q∣N) (l : Option (ZMod q)) :
    Cover (neighbour L l) (neighbour M (direction (qray C l))) (ZMod N) where
  rep := C.rep
  zero := C.zero
  le := (pushed C A D hn l).1
  mem i := neighbour_le _ _ (C.mem i)
  add i j := neighbour_le _ _ (C.add i j)
  sep i hi := C.sep i (pullback C A D hn l _ hi (C.mem i))
  all y hy := by
    obtain ⟨z,hz,h⟩ := (pushed C A D hn l).2 y hy
    obtain ⟨i,hi⟩ := C.all (y-z) h
    refine ⟨i,?_⟩
    rw [sub_right_comm] at hi
    simpa only [sub_add_cancel] using (neighbour L l).lattice.add_mem
      (neighbour_le L l hi) hz

theorem across_rep (i : ZMod N) : (across C A D hn l).rep i=C.rep i := rfl

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
