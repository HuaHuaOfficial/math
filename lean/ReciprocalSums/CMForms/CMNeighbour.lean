import ReciprocalSums.CMForms.CMDisk

/-! The new kernels of the preceding construction really are the q+1 distinct overlattices.
The marks are transported; the new bases do not redefine them. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Diophantine.Division
open PeriodPair ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
variable {ι : AA →+* ℂ} {a b : ℂ} {q : ℕ} [Fact q.Prime]
variable (L : PeriodPair)

def liftRay (l : Option (ZMod q)) : grid L :=
  divide L q (pick L q (ray q l 1))

def other (l : Option (ZMod q)) : ℂ := if l.isSome then L.ω₁ else L.ω₂

theorem lift_none :
    ((liftRay L (none : Option (ZMod q)) : grid L) : ℂ) = L.ω₁/q := by
  change (↑(pick L q (ray q none 1)):ℂ)/q=_
  rw [pick,latticeEquiv_symm_apply]
  change ((↑((1:ZMod q).val:ℤ):ℂ)*L.ω₁ + (↑((0:ZMod q).val:ℤ):ℂ)*L.ω₂)/q=_
  rw [ZMod.val_one'' (Fact.out : q.Prime).ne_one,ZMod.val_zero]
  simp

theorem lift_some (i : ZMod q) :
    (liftRay L (some i) : ℂ) = (i.val*L.ω₁+L.ω₂)/q := by
  change (↑(pick L q (ray q (some i) 1)):ℂ)/q=_
  rw [pick,latticeEquiv_symm_apply]
  change ((↑((i*1).val:ℤ):ℂ)*L.ω₁ + (↑((1:ZMod q).val:ℤ):ℂ)*L.ω₂)/q=_
  rw [mul_one,ZMod.val_one'' (Fact.out : q.Prime).ne_one]
  simp

def neighbour (l : Option (ZMod q)) : PeriodPair where
  ω₁ := liftRay L l
  ω₂ := other L l
  indep := by
    have hp : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hp' : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    apply LinearIndependent.pair_iff.mpr
    intro r s h
    cases l with
    | none =>
      change r • ((liftRay L (none : Option (ZMod q))):ℂ) + s • L.ω₂ = 0 at h
      rw [lift_none,Complex.real_smul,Complex.real_smul,←mul_div_assoc] at h
      have hv := LinearIndependent.pair_iff.mp L.indep r (s*q) (by
        rw [Complex.real_smul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_natCast]
        field_simp at h
        linear_combination h)
      exact ⟨hv.1,(mul_eq_zero.mp hv.2).resolve_right hp⟩
    | some i =>
      change r • ((liftRay L (some i)):ℂ) + s • L.ω₁ = 0 at h
      rw [lift_some,Complex.real_smul,Complex.real_smul,←mul_div_assoc] at h
      have hv := LinearIndependent.pair_iff.mp L.indep (r*i.val+s*q) r (by
        simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
        field_simp at h
        linear_combination h)
      have hz := hv.1
      rw [hv.2,zero_mul,zero_add] at hz
      exact ⟨hv.2,(mul_eq_zero.mp hz).resolve_right hp⟩

theorem neighbour_le (l : Option (ZMod q)) : L.lattice ≤ (neighbour L l).lattice := by
  have hp : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  intro z hz
  obtain ⟨m,n,rfl⟩ := mem_lattice.mp hz
  cases l with
  | none =>
    apply mem_lattice.mpr
    refine ⟨m*q,n,?_⟩
    change ((↑(m*q:ℤ)):ℂ) * (liftRay L (none : Option (ZMod q)):ℂ) + n*L.ω₂=_
    rw [lift_none]
    push_cast
    field_simp
  | some i =>
    apply mem_lattice.mpr
    refine ⟨n*q,m-n*i.val,?_⟩
    change ((↑(n*q:ℤ)):ℂ) * (liftRay L (some i):ℂ) + ((↑(m-n*i.val:ℤ)):ℂ)*L.ω₁=_
    rw [lift_some]
    push_cast
    field_simp
    ring

variable {L} (A : Frame ι L a b)

def repRay (L : PeriodPair) (l : Option (ZMod q)) (i : ZMod q) : grid L :=
  i.val • liftRay L l

theorem table_ray (l : Option (ZMod q)) (i : ZMod q) :
    A.D.table ι A.eq (repRay L l i) = A.axis l i := by
  rw [repRay,map_nsmul]
  change i.val • A.axis l 1 = _
  rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]

def coverRay (l : Option (ZMod q)) : Cover L (neighbour L l) (ZMod q) where
  rep i := repRay L l i
  zero := by simp [repRay]
  le := neighbour_le L l
  mem i := (neighbour L l).lattice.toAddSubgroup.nsmul_mem
    (neighbour L l).ω₁_mem_lattice i.val
  add i j := by
    apply (A.D.residue ι A.eq (repRay L l i+repRay L l j) (repRay L l (i+j))).mp
    rw [map_add,table_ray,table_ray,table_ray,map_add]
  sep i hi := by
    apply A.axis_injective l
    rw [map_zero,←table_ray]
    exact (A.D.zero ι A.eq (repRay L l i)).mpr hi
  all z hz := by
    obtain ⟨m,n,rfl⟩ := mem_lattice.mp hz
    refine ⟨(m:ZMod q),?_⟩
    have hm : m • (liftRay L l:ℂ)-(repRay L l (m:ZMod q):ℂ) ∈ L.lattice := by
      apply (A.D.residue ι A.eq (m • liftRay L l) (repRay L l (m:ZMod q))).mp
      rw [map_zsmul,table_ray]
      change m • A.axis l 1 = _
      rw [←map_zsmul,zsmul_eq_mul,mul_one]
    have ho : other L l ∈ L.lattice := by
      cases l
      · exact L.ω₂_mem_lattice
      · exact L.ω₁_mem_lattice
    rw [zsmul_eq_mul] at hm
    change (m:ℂ)*(liftRay L l:ℂ)+(n:ℂ)*other L l-(repRay L l (m:ZMod q):ℂ) ∈ _
    rw [add_sub_right_comm]
    exact L.lattice.add_mem hm (by simpa only [zsmul_eq_mul] using L.lattice.smul_mem n ho)

include A in
theorem other_ray (l d : Option (ZMod q)) (h : (liftRay L l:ℂ) ∈ (neighbour L d).lattice) :
    l=d := by
  obtain ⟨j,hj⟩ := (A.coverRay d).all _ h
  have he := (A.D.residue ι A.eq (liftRay L l) (repRay L d j)).mpr hj
  rw [table_ray] at he
  change A.entry q (ray q l 1)=A.entry q (ray q d j) at he
  have eq := A.independent q he
  have hf := congrArg Prod.fst eq
  have hs := congrArg Prod.snd eq
  cases l <;> cases d <;> simp [ray] at hf hs ⊢
  · simp [hs.symm] at hf
  · simpa [←hs] using hf

include A in
theorem distinct : Function.Injective
    (fun l : Option (ZMod q) => (neighbour L l).lattice) := by
  intro l d h
  apply A.other_ray
  change (neighbour L l).ω₁∈(neighbour L d).lattice
  rw [←show (neighbour L l).lattice=(neighbour L d).lattice from h]
  exact (neighbour L l).ω₁_mem_lattice

theorem actual_child (l : Option (ZMod q)) (hq : 2<q) :
    ∃ B : Frame ι (neighbour L l) a b, B.μ=A.child l A.μ ∧
      (∀ z : ℂ, z∉(neighbour L l).lattice → ∀ t : AA, ι t=WP.x L a b z →
        ι (A.child l t)=WP.x (neighbour L l) a b z) := by
  let C := A.coverRay l
  have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have ht (i : ZMod q) : q • i=0 := by simp [nsmul_eq_mul]
  -- OldStep 2 is used only to preserve the two half-periods; q need not be a unit at ρ.
  have step : OldStep 2 L (neighbour L l) := by
    refine ⟨C.le,q,ho,(fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)),?_⟩
    intro u
    obtain ⟨j,hj⟩ := C.all _ u.property
    have hqj : q • C.rep j ∈ L.lattice := by
      simpa only [ht j,C.zero,sub_zero] using C.nrep q j
    simpa only [smul_sub,sub_add_cancel] using
      L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hj q) hqj
  obtain ⟨H⟩ := step.mark A.D
  have hv (i : ZMod q) (hi : i≠0) :
      ι (xc (A.axis l i))= WP.x L a b (C.rep i) := by
    rw [←table_ray]
    exact A.D.abscissa ι A.eq (repRay L l i) (fun h => hi (C.sep _ h))
  refine ⟨⟨H,A.child l A.μ,(C.linked_mark A.D ho ht ι A.eq hv H).2⟩,rfl,?_⟩
  exact fun _ hz _ h => (C.linked A.D ho ht ι A.eq hv H hz h).2

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
