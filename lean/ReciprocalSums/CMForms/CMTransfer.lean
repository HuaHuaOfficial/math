import ReciprocalSums.CMForms.CMLinear
import ReciprocalSums.KummerTheory.Complex

/-! Transport the exact differential and the kernel of
an odd marked self-isogeny across two embeddings of the same algebraic
closure. The target lattice is not assumed to have CM. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Diophantine.Division
open ReciprocalSums.Selmer ReciprocalSums.Frobenius PeriodPair
open scoped Classical
variable {L M P Q : PeriodPair} {a b c d α : ℂ} {ι η : AA →+* ℂ}
    {m : AA} {N : ℕ} {J : Type*} [AddCommGroup J]

namespace Mark

theorem old (D : Mark L a b) : WP.Mark L a b :=
  ⟨D.ha,D.ta,D.hb,D.tb,fun h => D.hd ((WP.nequiv L D.hb D.ha).mpr (.inl h))⟩

theorem another (D : Mark L a b) (h : ι m=WP.lam L a b) (η : AA →+* ℂ) :
    ∃ (M : PeriodPair) (c d : ℂ) (_ : Mark M c d), η m=WP.lam M c d := by
  have hh : m≠0 := fun e => D.valid.1 (by rw [←h,e,map_zero])
  have he : m≠1 := fun e => D.valid.2 (by rw [←h,e,map_one])
  obtain ⟨M,c,d,E,hE⟩ := ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu.complex_target
    (η m) (fun e => hh (η.injective (e.trans (map_zero η).symm)))
    (fun e => he (η.injective (e.trans (map_one η).symm)))
  obtain ⟨D'⟩ := exists_of_periods E.na E.nb E.ta E.tb E.ba
  exact ⟨M,c,d,D',hE.symm⟩

end Mark

namespace Transfer
def grid_mul (h : ∀ z∈L.lattice, α*z∈L.lattice) : grid L →+ grid L where
  toFun t := ⟨α*(t:ℂ), by
    obtain ⟨n,hn,ht⟩ := t.property
    exact ⟨n,hn,by rw [nsmul_eq_mul,mul_left_comm,←nsmul_eq_mul];exact h _ ht⟩⟩
  map_zero' := Subtype.ext (mul_zero _)
  map_add' _ _ := Subtype.ext (mul_add _ _ _)

theorem step (C:Cover L P J) (ho:Odd N) (ht:∀i:J, N • i=0) : OldStep 2 L P := by
  refine ⟨C.le,N,ho,fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h),?_⟩
  intro u
  obtain ⟨j,hj⟩ := C.all _ u.property
  have hqj : N • C.rep j ∈ L.lattice := by
    simpa only [ht j,C.zero,sub_zero] using C.nrep N j
  simpa only [smul_sub,sub_add_cancel] using
    L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hj N) hqj

/-- Data on *one* analytic realization of a fixed algebraic m. -/
structure Reading (D : Mark L a b) (h : ι m=WP.lam L a b) (α : ℂ)
    (P : PeriodPair) (N : ℕ) (F : J →+ Points m) where
  C : Cover L P J
  t : ∀ i:J,N • i=0
  o : Odd N
  kernel : C.kernel D ι h o.pos t = F
  scaled : ∀z:ℂ,α*z∈L.lattice ↔ z∈P.lattice
  first : α*a-a∈L.lattice
  second : α*b-b∈L.lattice

namespace Reading
variable {D:Mark L a b} {h:ι m=WP.lam L a b} {F:J →+ Points m}
variable (r : Reading D h α P N F)
include r

theorem stable : ∀z∈L.lattice,α*z∈L.lattice :=
  fun z hz => (r.scaled z).mpr (r.C.le hz)

theorem rep {i:J} (hi:i≠0) :
    ι (xc (F i))=WP.x L a b (r.C.rep i) := by
  have he := r.C.kernel_coordinate D r.t ι h r.o.pos i hi
  rwa [r.kernel] at he

theorem lattice (s:grid L) : α*(s:ℂ) ∈ L.lattice ↔ D.table ι h s ∈ F.range := by
  rw [r.scaled]
  constructor
  · intro hs
    obtain ⟨i,hi⟩ := r.C.all _ hs
    refine ⟨i,?_⟩
    rw [←r.kernel]
    exact ((D.residue ι h s (r.C.source r.o.pos r.t i)).mpr hi).symm
  · rintro ⟨i,hi⟩
    rw [←r.kernel] at hi
    have hs := (D.residue ι h s (r.C.source r.o.pos r.t i)).mp hi.symm
    change (s:ℂ)-r.C.rep i∈L.lattice at hs
    simpa only [sub_add_cancel] using P.lattice.add_mem (r.C.le hs) (r.C.mem i)

variable [Fintype J]

theorem equation (ha:α≠0) :
    ι (leading m (fun i => xc (F i)))=α^2 ∧ push m m (fun i => xc (F i))=m := by
  obtain ⟨E⟩ := (step r.C r.o r.t).mark D
  exact r.C.eigenvalue D r.o r.t ι h (fun _ hi => r.rep hi) E ha r.scaled r.first r.second

theorem get_x (ha:α≠0) (s:grid L) (hs:D.table ι h s∉F.range) :
    xc (D.table ι h (grid_mul r.stable s)) =
      push m (xc (D.table ι h s)) (fun i => xc (F i)) := by
  obtain ⟨E⟩ := (step r.C r.o r.t).mark D
  have hz : α*(s:ℂ)∉L.lattice := mt (r.lattice s).mp hs
  have hz' : (s:ℂ)∉P.lattice := mt (r.scaled s).mpr hz
  have ht := D.abscissa ι h s (fun he => hz' (r.C.le he))
  apply ι.injective
  change ι (xc (D.table ι h s)) = WP.x L a b (s:ℂ) at ht
  rw [(r.C.linked D r.o r.t ι h (v:=fun j=>xc (F j)) (fun _ hi => r.rep hi)
    E hz' ht).2, Frame.scaled_x ha r.scaled r.first r.second]
  exact D.abscissa ι h (grid_mul r.stable s) hz

theorem copy (ha:α≠0) (E : Mark M c d) (e:η m=WP.lam M c d)
    (hfix:∀u:AA,ι u=α^2 → η u=α^2) :
    ∃ Q : PeriodPair, Nonempty (Reading E e α Q N F) := by
  have hi : Function.Injective F := by
    rw [←r.kernel]
    exact r.C.kernel_injective D r.t ι h r.o.pos
  let B : Frame η M c d := ⟨E,m,e⟩
  obtain ⟨Q,C,hC⟩ := B.quotient F hi r.o.pos r.t
  obtain ⟨E'⟩ := (step C r.o r.t).mark E
  let v i := xc (F i)
  change C.kernel E η e r.o.pos r.t = F at hC
  have hv (i:J) (hi:i≠0) : η (v i)=WP.x M c d (C.rep i) := by
    have eq := C.kernel_coordinate E r.t η e r.o.pos i hi
    rwa [hC] at eq
  obtain ⟨hl,hp⟩ := r.equation ha
  have hs := C.linked_scale E r.o r.t η e hv E'
  have he := (C.linked_mark E r.o r.t η e hv E').2
  change push m m v=m at hp
  rw [hp,e] at he
  rw [show η (leading m v)=α^2 from hfix _ hl] at hs
  obtain ⟨hk,h₁,h₂⟩ := Rigid.scaled E'.old E.old ha he.symm hs.symm
  exact ⟨Q,⟨C,r.t,r.o,hC,hk,h₁,h₂⟩⟩

end Reading

theorem build (D : Mark L a b) (h:ι m=WP.lam L a b) (ho:Odd N)
    (ha:α≠0) (he: α^2= -(N:ℂ)+4*α) (H:∀z∈L.lattice,α*z∈L.lattice)
    (ha₁:α*a-a∈L.lattice) (ha₂:α*b-b∈L.lattice) :
    ∃ (J:Type) (_:AddCommGroup J) (_:Finite J) (P:PeriodPair) (F:J →+ Points m),
      Nonempty (Reading D h α P N F) := by
  let R := pull L α ha
  have hs : ∀ z:ℂ, α*z∈L.lattice ↔ z∈R.lattice := pull_iff L ha
  have hL : L.lattice ≤ R.lattice := fun z hz => (hs z).mp (H z hz)
  have hN (u:R.lattice) : N • (u:ℂ)∈L.lattice := by
    have ht := (hs _).mpr u.2
    have hh : N • (u:ℂ) = (4:ℕ) • (α*(u:ℂ))-α*(α*(u:ℂ)) := by
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      linear_combination (u:ℂ)*he
    rw [hh]
    exact L.lattice.sub_mem (L.lattice.toAddSubgroup.nsmul_mem ht 4) (H _ ht)
  let A : Frame ι L a b := ⟨D,m,h⟩
  obtain ⟨J,inst,fin,hJ,⟨C⟩⟩ := finite_cover A hL ho.pos hN
  exact ⟨J,inst,fin,R,C.kernel D ι h ho.pos hJ,⟨C,hJ,ho,rfl,hs,ha₁,ha₂⟩⟩

open WeierstrassCurve in
private theorem same_x {x y:Points m} (hx:x≠0) (hy:y≠0) (he:xc x=xc y) :
    x=y ∨ x= -y := by
  cases x with
  | zero => exact (hx rfl).elim
  | some x₁ y₁ h₁ =>
    cases y with
    | zero => exact (hy rfl).elim
    | some x₂ y₂ h₂ =>
      exact (Affine.Point.X_eq_iff (h₁:=h₁) (h₂:=h₂)).mp he

namespace Reading
variable {D:Mark L a b} {h:ι m=WP.lam L a b} {E:Mark M c d}
    {e:η m=WP.lam M c d} {F:J →+ Points m} [Fintype J]
    (r : Reading D h α P N F) (t : Reading E e α Q N F)

theorem sign (ha:α≠0) {u:grid L} {v:grid M} (hu:D.table ι h u=E.table η e v) :
    D.table ι h (grid_mul r.stable u)=E.table η e (grid_mul t.stable v) ∨
    D.table ι h (grid_mul r.stable u)= -E.table η e (grid_mul t.stable v) := by
  by_cases hz:D.table ι h u∈F.range
  · left
    exact ((D.zero ι h _).mpr ((r.lattice _).mpr hz)).trans
      ((E.zero η e _).mpr ((t.lattice _).mpr (hu ▸ hz))).symm
  · have hz' : E.table η e v∉F.range := by rwa [←hu]
    apply same_x (mt ((D.zero ι h (grid_mul r.stable u)).mp) (mt (r.lattice u).mp hz))
      (mt ((E.zero η e (grid_mul t.stable v)).mp) (mt (t.lattice v).mp hz'))
    rw [r.get_x ha u hz,t.get_x ha v hz',hu]

end Reading

end Transfer
end ReciprocalSums.ComplexMultiplication.Analytic
end
