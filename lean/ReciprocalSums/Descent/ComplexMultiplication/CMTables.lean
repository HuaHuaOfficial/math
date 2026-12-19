import ReciprocalSums.Descent.ComplexMultiplication.CMVelu
import ReciprocalSums.Descent.Permutation

/-! Fixed torsion diagrams, not unmarked curves. In particular
the domain, the quotient, and the kernel are evaluated in the same
algebraic closure as the two finite plane tables at every old level. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open PeriodPair ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer ReciprocalSums.Frobenius
open ReciprocalSums.ComplexMultiplication.Analytic.Frame
open scoped Classical nonZeroDivisors

variable {L M : PeriodPair} {N : ℕ}
    {ι : AA →+* ℂ} {a b d e : ℂ}
    (C : Cover L M (ZMod N))
    (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e)

def inc : L.lattice →+ M.lattice where
  toFun u := ⟨u.val,C.le u.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def ret : M.lattice →+ L.lattice where
  toFun u := ⟨N • u.val,mult_period C u.property⟩
  map_zero' := Subtype.ext (show N • (0:ℂ)=0 from smul_zero N)
  map_add' u v := Subtype.ext (smul_add N (u:ℂ) (v:ℂ))

section
variable {n : ℕ} (g : L.lattice →+ M.lattice)

theorem factors {u v : L.lattice} (h : label L n u = label L n v) :
    label M n (g u) = label M n (g v) := by
  rw [←sub_eq_zero,←map_sub,labelled_zero] at h
  rw [←sub_eq_zero,←map_sub,←map_sub,labelled_zero]
  obtain ⟨w,hw⟩ := h
  exact ⟨g w,by rw [←map_nsmul,hw]⟩

def push (n : ℕ) [NeZero n] : Plane n →+ Plane n where
  toFun u := label M n (g (pick L n u))
  map_zero' := by
    exact (factors g (u:=pick L n 0) (v:=0) (n:=n)
      (by rw [labelled,map_zero])).trans (by rw [map_zero,map_zero])
  map_add' u v := by
    rw [←map_add,←map_add]
    exact factors g (by rw [labelled,map_add,labelled,labelled])

theorem push_rep [NeZero n] (u : L.lattice) :
    push g n (label L n u) = label M n (g u) :=
  factors g (labelled _)

end

variable {n : ℕ} [NeZero n]
theorem push_pull (t : Plane n) :
    push (ret C) n (push (inc C) n t)=N • t ∧
    push (inc C) n (push (ret C) n t)=N • t := by
  constructor
  · change push (ret C) n (label M n (inc C (pick L n t)))=_
    rw [push_rep,show ret C (inc C (pick L n t))=N • pick L n t from rfl,
      map_nsmul,labelled]
  · change push (inc C) n (label L n (ret C (pick M n t)))=_
    rw [push_rep,show inc C (ret C (pick M n t))=N • pick M n t from rfl,
      map_nsmul,labelled]

theorem push_entry (t : Plane n) :
    B.entry n (push (inc C) n t) =
      B.D.table ι B.eq (forward C (divide L n (pick L n t))) := by
  change B.D.table ι B.eq (divide M n (pick M n (push (inc C) n t))) =
    B.D.table ι B.eq (divide M n (inc C (pick L n t)))
  exact (B.equal _ _).mpr (labelled _)

variable [NeZero N]
def ray : ZMod N →+ Plane N where
  toFun j := label L N ⟨N • C.rep j,rep_period C j⟩
  map_zero' := by
    apply (labelled_zero _).mpr
    exact ⟨0,Subtype.ext (by change N • (0:ℂ)=N • C.rep 0;rw [C.zero])⟩
  map_add' i j := by
    rw [←map_add,←sub_eq_zero,←map_sub,labelled_zero]
    refine ⟨⟨_,L.lattice.neg_mem (C.add i j)⟩,Subtype.ext ?_⟩
    change N • (-(C.rep i+C.rep j-C.rep (i+j)))=
      N • C.rep (i+j)-(N • C.rep i+N • C.rep j)
    rw [neg_sub,smul_sub,smul_add]

theorem ray_entry (j : ZMod N) :
    A.entry N (ray C j) = A.D.table ι A.eq (shift C j) := by
  let u : L.lattice := ⟨N • C.rep j,rep_period C j⟩
  have hu : divide L N u = shift C j := Subtype.ext (by
    change (N • C.rep j)/(N:ℂ)=C.rep j
    rw [nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))])
  rw [←hu]
  exact (A.equal _ _).mpr (labelled _)

theorem ray_injective : Function.Injective (ray C) := by
  intro i j h
  have hz : label L N
      ((⟨N • C.rep i,rep_period C i⟩:L.lattice)-⟨N • C.rep j,rep_period C j⟩)=0 := by
    rw [map_sub]; exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (labelled_zero _).mp hz
  have he : (v:ℂ)=C.rep i-C.rep j := by
    have hq : N • (v:ℂ)=N • C.rep i-N • C.rep j := Subtype.ext_iff.mp hv
    rw [←smul_sub,nsmul_eq_mul,nsmul_eq_mul] at hq
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)) hq
  exact (distinct C _ _).mp (by rw [←he];exact v.property)

include A B in
theorem exact_old (t : Plane N) : push (inc C) N t=0 ↔ ∃ j, ray C j=t := by
  have he := (comparison C A B).choose_spec.2.2 (divide L N (pick L N t))
  rw [←(B.independent N).eq_iff,push_entry, map_zero,he.1]
  exact exists_congr fun j => by
    change A.entry N t=A.D.table ι A.eq (shift C j) ↔ _
    rw [←ray_entry,(A.independent N).eq_iff,eq_comm]


/-- The actual two-coordinate comparison on the finite planes.  Its origin is a
single (2N)-label; neither that label nor the normalising scalar depends on n. -/
theorem planes :
    ∃ (r : AA) (o : Plane (2*N)), r ≠ 0 ∧ ι r=B.D.r/A.D.r ∧
    ∀ (n : ℕ) [NeZero n] (t : Plane n),
      let P := B.entry n (push (inc C) n t)
      let jP := fun j => A.entry n t+A.entry N (ray C j)
      let ref := fun j => A.entry (2*N) o+A.entry N (ray C j)
      (P=0 ↔ ∃ j, A.entry n t = A.entry N (ray C j)) ∧
      (P≠0 → r^2 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1 = (∑ j, (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (jP j)).1) - (∑ j, (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (ref j)).1) ∧
             r^3 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2 = ∑ j, (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (jP j)).2) := by
  obtain ⟨r,hr,hi,H⟩ := comparison C A B
  have ho : (2*N) • ((base C B):ℂ)∈L.lattice := by
    change (2*N) • d∈L.lattice
    rw [mul_comm,mul_smul,two_smul]
    exact mult_period C B.D.ta
  obtain ⟨o,he⟩ := A.enumerate (base C B) ho
  refine ⟨r,o,hr,hi,?_⟩
  intro n _ t
  specialize H (divide L n (pick L n t))
  simp only [push_entry,he,ray_entry]
  rw [show A.entry n t=A.D.table ι A.eq (divide L n (pick L n t)) from rfl]
  simp only [traceX,traceY,map_add] at H
  exact H

structure Tables (ι : AA →+* ℂ) (N : ℕ) where
  src : PeriodPair
  tgt : PeriodPair
  top : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι src (src.ω₁/2) (src.ω₂/2)
  bot : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι tgt (tgt.ω₁/2) (tgt.ω₂/2)
  cover : Cover src tgt (ZMod N)

def Tables.point (T : Tables ι N) : PairClass :=
  Quotient.mk orbit (T.src.lattice.toAddSubgroup,T.tgt.lattice.toAddSubgroup)

open ReciprocalSums.QuadraticOrders
variable {R : Type} [CommRing R] [IsDedekindDomain R] [CharZero R]
    [Ring.HasFiniteQuotients R] [Fintype (ClassGroup R)]
    [Algebra.IsQuadraticExtension ℤ R] [Module.Finite ℤ R]
    {p q : ℕ} [Fact p.Prime] {f : Form p N} {π : R →+* ZMod N}
    {o : Oriented R f} {δ : R →+* ℤ_[2]} {l : ℕ}

/-- The same level points as the primitive-character test. No 2-cleanness
hypothesis on the old kernel ideal is imposed. -/
theorem actual (S : DyadicAt p π) (hp : p%8=7) (hd : 2∣N)
    (D : Fibre δ o l) (B₀ : Reps R N q) (ι : AA →+* ℂ) :
    ∃ T : Disk R l → Tables ι N, (∀ j, (T j).point=D.genuine π B₀ j) ∧
     ∀ (n : ℕ) [NeZero n], ∃ b₁ b₂ : ℕ,
      Protected (fun j => (T j).top) n b₁ ∧ Protected (fun j => (T j).bot) n b₂ := by
  have h (j : Disk R l) : ∃ t : Tables ι N, t.point=D.genuine π B₀ j := by
    let G := D.orbit (B₀.rep j.1).val j.2
    obtain ⟨⟨L,hL,gl⟩,⟨M,hM,gm⟩,_⟩ :=
      Lambda.pair (B₀.rep j.1) S hp (NeZero.pos N) hd D (B₀.hN j.1) j.2
    obtain ⟨F⟩ := realize ι (WP.standard L) (gl (WP.standard L))
    obtain ⟨H⟩ := realize ι (WP.standard M) (gm (WP.standard M))
    obtain ⟨c,_⟩ := of_level o π G (D.cover π hd (B₀.hN j.1) j.2) hL hM
    refine ⟨⟨L,M,F,H,c⟩,?_⟩
    change Quotient.mk orbit (L.lattice.toAddSubgroup,M.lattice.toAddSubgroup) =
      point π o G
    have eL : L.lattice.toAddSubgroup = (level π G).map o.i.toAddMonoidHom :=
      AddSubgroup.ext hL
    have eM : M.lattice.toAddSubgroup = G.map o.i.toAddMonoidHom := AddSubgroup.ext hM
    rw [eL,eM]
    rfl
  choose T ht using h
  refine ⟨T,ht,?_⟩
  intro n _
  obtain ⟨b₁,h₁⟩ := protect (fun j => (T j).top) n
  obtain ⟨b₂,h₂⟩ := protect (fun j => (T j).bot) n
  exact ⟨b₁,b₂,h₁,h₂⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
