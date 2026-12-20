import ReciprocalSums.CMForms.CMNeighbour

/-! Multiplicative distribution on the primitive two-marked
coordinates. These are genuine field equalities before specialization;
this is not the additive trace of a point on a modular quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Diophantine.Division
open PeriodPair ReciprocalSums.Selmer ReciprocalSums.Frobenius Finset
open scoped Classical
variable {ι : AA →+* ℂ} {L : PeriodPair} {a b : ℂ} {q : ℕ} [Fact q.Prime]

private theorem first {j : ZMod q} (hj : j≠0) (d : Option (ZMod q)) :
    direction (ray q d j)=d := by
  cases d <;> simp [direction,ray,hj]

omit [Fact q.Prime] in
private theorem ray_inj (d : Option (ZMod q)) : Function.Injective (ray q d) := by
  intro x y h
  cases d
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

-- Both erases use the same proof-irrelevant instance as Norm.old.
theorem collect (f : Plane q → AA) :
    let _ : DecidableEq (ZMod q) := fun i j => Classical.propDecidable (i=j)
    let _ : DecidableEq (Plane q) := fun i j => Classical.propDecidable (i=j)
    (∏ d : Option (ZMod q), ∏ j ∈ univ.erase (0:ZMod q), f (ray q d j)) =
      ∏ v ∈ univ.erase (0:Plane q), f v := by
  let _ : DecidableEq (ZMod q) := fun i j => Classical.propDecidable (i=j)
  let _ : DecidableEq (Plane q) := fun i j => Classical.propDecidable (i=j)
  change (∏ d : Option (ZMod q), ∏ j ∈ univ.erase (0:ZMod q), f (ray q d j)) =
      ∏ v ∈ univ.erase (0:Plane q), f v
  rw [Finset.prod_sigma' (σ:=fun _ : Option (ZMod q) => ZMod q)]
  refine Finset.prod_bij (fun v _ => ray q v.1 v.2) ?_ ?_ ?_ ?_
  · intro v hv
    have h := (mem_erase.mp (mem_sigma.mp hv).2).1
    exact mem_erase.mpr ⟨fun e => h (ray_inj v.1 (e.trans (map_zero _).symm)),mem_univ _⟩
  · rintro ⟨l,j⟩ hj ⟨d,i⟩ hi he
    have hj' : j≠0 := (mem_erase.mp (mem_sigma.mp hj).2).1
    have hi' : i≠0 := (mem_erase.mp (mem_sigma.mp hi).2).1
    change ray q l j = ray q d i at he
    have hd : l=d := (first hj' l).symm.trans ((congrArg direction he).trans (first hi' d))
    subst d
    exact congrArg (fun t => Sigma.mk l t) (ray_inj l he)
  · intro v hv
    obtain ⟨u,hu⟩ := direction_scale (mem_erase.mp hv).1
    refine ⟨⟨direction v,(u : ZMod q)⟩,mem_sigma.mpr
      ⟨mem_univ _,mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩⟩,?_⟩
    rw [←map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val] at hu
    exact hu.symm
  · intro v _
    rfl

theorem collapse (m t : AA) (v : Plane q → AA) :
    (∏ d : Option (ZMod q), push m t (fun j => v (ray q d j))) =
      t^q * push m t v := by
  unfold push old
  rw [prod_div_distrib,prod_mul_distrib,prod_mul_distrib]
  have a := collect (fun i => factor m t (v i))
  have b := collect (fun i => factor m 1 (v i))
  rw [a,b,prod_const,prod_const,card_univ,Fintype.card_option,ZMod.card,
    one_pow,one_mul,pow_succ,←mul_div_assoc,←mul_assoc]

variable (A : Frame ι L a b)
def full (L : PeriodPair) (q : ℕ) [NeZero q] :=
  pull L (q:ℂ) (Nat.cast_ne_zero.mpr (NeZero.ne q))

theorem full_iff (z : ℂ) :
    z∈(full L q).lattice ↔ q • z∈L.lattice := by
  rw [nsmul_eq_mul]
  exact (pull_iff L _ z).symm

def qCover (q : ℕ) [Fact q.Prime] : Cover L (full L q) (Plane q) where
  rep i := divide L q (pick L q i)
  zero := by
    change (↑(pick L q 0):ℂ)/q=0
    simp [pick,latticeEquiv_symm_apply]
  le z hz := (full_iff z).mpr (L.lattice.toAddSubgroup.nsmul_mem hz q)
  mem i := (full_iff _).mpr ((A.D.order ι A.eq _ q).mp (A.torsion i))
  add i j := by
    apply (A.D.residue ι A.eq (divide L q (pick L q i) + divide L q (pick L q j))
      (divide L q (pick L q (i+j)))).mp
    rw [map_add]
    exact (map_add (A.entry q) _ _).symm
  sep i hi := A.independent q (((A.D.zero ι A.eq (divide L q (pick L q i))).mpr hi).trans
    (map_zero _).symm)
  all z hz := by
    let u : grid L := ⟨z,q,(Fact.out : q.Prime).pos,(full_iff _).mp hz⟩
    obtain ⟨i,hi⟩ := A.enumerate (n:=q) u ((full_iff _).mp hz)
    exact ⟨i,(A.D.residue ι A.eq u (divide L q (pick L q i))).mp hi.symm⟩

omit [Fact q.Prime] in
private theorem odd_step {J : Type*} [AddCommGroup J] {M : PeriodPair}
    (C : Cover L M J) (ho : Odd q) (ht : ∀ i : J, q • i=0) : OldStep 2 L M := by
  refine ⟨C.le,q,ho,(fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h)),?_⟩
  intro u
  obtain ⟨j,hj⟩ := C.all _ u.property
  have hqj : q • C.rep j ∈ L.lattice := by
    simpa only [ht j,C.zero,sub_zero] using C.nrep q j
  simpa only [smul_sub,sub_add_cancel] using
    L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hj q) hqj

theorem self_push (hq : 2<q) :
    let v := fun i : Plane q => xc (A.entry q i)
    push A.μ A.μ v=A.μ ∧ push (1-A.μ) (1-A.μ) (fun i => 1-v i)=1-A.μ := by
  let C := A.qCover q
  let v := fun i : Plane q => xc (A.entry q i)
  have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
  have ht (i : Plane q) : q • i=0 := by ext <;> simp [nsmul_eq_mul]
  obtain ⟨H⟩ := (odd_step C ho ht).mark A.D
  have hv (i : Plane q) (hi : i≠0) : ι (v i)=WP.x L a b (C.rep i) :=
    A.D.abscissa ι A.eq (divide L q (pick L q i)) (fun h => hi (C.sep i h))
  obtain ⟨hr,hf⟩ := C.linked_both A.D ho ht ι A.eq hv H
  have hh {u : ℂ} (hu : u+u∈L.lattice) : (q:ℂ)*u-u∈L.lattice := by
    obtain ⟨e,he⟩ := ho
    rw [show (q:ℂ)*u-u=e • (u+u) by rw [nsmul_eq_mul,he];push_cast;ring]
    exact L.lattice.toAddSubgroup.nsmul_mem hu e
  have hm : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have tz : a+b+(a+b)∈L.lattice := by
    rw [show a+b+(a+b)=a+a+(b+b) by abel]
    exact L.lattice.add_mem A.D.ta A.D.tb
  have hz : (q:ℂ)*(a+b)-(a+b)∈L.lattice := hh tz
  have h : push A.μ A.μ v=A.μ := by
    apply ι.injective
    rw [hr,A.eq,H.third_value,A.D.third_value,full,scaled_x hm (pull_iff L hm)
      (hh A.D.ta) (hh A.D.tb)]
    unfold WP.x
    rw [WP.eq_of_period L hz]
  exact ⟨h,hf.trans (congrArg (1-·) h)⟩

theorem product_law (hq : 2<q) :
    (∏ d : Option (ZMod q), A.child d A.μ)=A.μ^(q+1) ∧
    (∏ d : Option (ZMod q), (1-A.child d A.μ))=(1-A.μ)^(q+1) := by
  have h := A.self_push hq
  have hf (d : Option (ZMod q)) :
      1-A.child d A.μ=push (1-A.μ) (1-A.μ) (fun i => 1-xc (A.axis d i)) := by
    let C := A.coverRay d
    have ho := (Fact.out : q.Prime).odd_of_ne_two (by omega)
    have ht (i : ZMod q) : q • i=0 := by simp [nsmul_eq_mul]
    obtain ⟨H⟩ := (odd_step C ho ht).mark A.D
    have hv (i : ZMod q) (hi : i≠0) : ι (xc (A.axis d i))=WP.x L a b (C.rep i) := by
      rw [←table_ray]
      exact A.D.abscissa ι A.eq (repRay L d i) (fun h => hi (C.sep _ h))
    exact (C.linked_both A.D ho ht ι A.eq hv H).2.symm
  constructor
  · exact (collapse A.μ A.μ (fun i => xc (A.entry q i))).trans
      (by rw [h.1,pow_succ])
  · simp_rw [hf]
    exact (collapse (1-A.μ) (1-A.μ) (fun i => 1-xc (A.entry q i))).trans
      (by rw [h.2,pow_succ])

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
