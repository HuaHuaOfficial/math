import ReciprocalSums.CMForms.CMFrame
import ReciprocalSums.CMForms.CMExclude
import ReciprocalSums.Descent.ComplexMultiplication.CMHorizontal

/-! A single algebraic embedding for all old CM markings.
The finite bound is chosen before picking the auxiliary primes. Every
marked n-torsion point in the analytic image, not just a generating pair,
is fixed by inertia away from that bound.  The auxiliary CM curve is
not the target curve of the original rational sample. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.Selmer ReciprocalSums.Frobenius
open PeriodPair WeierstrassCurve ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TameLine NumberField
open scoped Classical

variable {L : PeriodPair} {a b : ℂ} {n : ℕ}

def embedding : AA →+* ℂ :=
  (IsAlgClosed.lift : AA →ₐ[ℚ] ℂ).toRingHom

structure Frame (ι : AA →+* ℂ) (L : PeriodPair) (a b : ℂ) where
  D : Mark L a b
  μ : AA
  eq : ι μ=WP.lam L a b

theorem realize (ι : AA →+* ℂ) (h : WP.Mark L a b) (he : IsIntegral ℚ (WP.lam L a b)) :
    Nonempty (Frame ι L a b) := by
  obtain ⟨D⟩ := Mark.exists_of_periods h.na h.nb h.ta h.tb h.ba
  obtain ⟨p,hp,hz⟩ := he
  have hh : ι.comp (algebraMap ℚ AA)=algebraMap ℚ ℂ := Subsingleton.elim _ _
  have hm : WP.lam L a b ∈ ι.range := by
    apply (IsAlgClosed.splits (p.map (algebraMap ℚ AA))).mem_range_of_isRoot
      (Polynomial.map_ne_zero hp.ne_zero)
    rw [Polynomial.map_map,hh,Polynomial.IsRoot,Polynomial.eval_map]
    exact hz
  obtain ⟨m,hmm⟩ := hm
  exact ⟨D,m,hmm⟩

abbrev Plane (n : ℕ) := ZMod n × ZMod n

namespace Frame
variable {ι : AA →+* ℂ} (A : Frame ι L a b)

theorem nz : A.μ≠0 := fun h => A.D.valid.1 (by rw [←A.eq,h,map_zero])
theorem no : A.μ≠1 := fun h => A.D.valid.2 (by rw [←A.eq,h,map_one])

def label (L : PeriodPair) (n : ℕ) : L.lattice →+ Plane n :=
  ((Int.castAddHom (ZMod n)).prodMap (Int.castAddHom (ZMod n))).comp
    L.latticeEquivProd.toAddMonoidHom

def pick (L : PeriodPair) (n : ℕ) (r : Plane n) : L.lattice :=
  L.latticeEquivProd.symm ((r.1.val:ℤ),(r.2.val:ℤ))

variable [NeZero n]

theorem labelled (r : Plane n) : label L n (pick L n r)=r := by
  change (((L.latticeEquivProd (pick L n r)).1:ZMod n),
      ((L.latticeEquivProd (pick L n r)).2:ZMod n))=r
  simp [pick]

omit [NeZero n] in
theorem labelled_zero (u : L.lattice) :
    label L n u=0 ↔ ∃ v : L.lattice, n • v=u := by
  constructor
  · intro h
    have h₁ : ((L.latticeEquivProd u).1 : ZMod n)=0 := congrArg Prod.fst h
    have h₂ : ((L.latticeEquivProd u).2 : ZMod n)=0 := congrArg Prod.snd h
    obtain ⟨r,hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
    obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
    refine ⟨L.latticeEquivProd.symm (r,s),L.latticeEquivProd.injective ?_⟩
    rw [map_nsmul,LinearEquiv.apply_symm_apply]
    exact Prod.ext (by change n • r=_; rw [nsmul_eq_mul,hr])
      (by change n • s=_; rw [nsmul_eq_mul,hs])
  · rintro ⟨v,rfl⟩
    rw [map_nsmul]
    ext <;> simp [nsmul_eq_mul]

def divide (L : PeriodPair) (n : ℕ) [NeZero n] : L.lattice →+ grid L where
  toFun u := ⟨(u:ℂ)/n,n,NeZero.pos _,by
    rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    exact u.2⟩
  map_zero' := Subtype.ext (zero_div _)
  map_add' u v := Subtype.ext (add_div _ _ _)

theorem equal (u v : L.lattice) :
    A.D.table ι A.eq (divide L n u)=A.D.table ι A.eq (divide L n v) ↔
      label L n u=label L n v := by
  rw [←sub_eq_zero,←map_sub,←map_sub,A.D.zero,←sub_eq_zero,←map_sub,labelled_zero]
  have hn : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  change (↑(u-v):ℂ)/n ∈ L.lattice ↔ _
  constructor
  · intro h
    exact ⟨⟨_,h⟩,Subtype.ext (by
      change n • ((↑(u-v):ℂ)/n) = _
      rw [nsmul_eq_mul,mul_div_cancel₀ _ hn])⟩
  · rintro ⟨w,hw⟩
    rw [←hw]
    change (n • (w:ℂ))/(n:ℂ) ∈ L.lattice
    rw [nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hn]
    exact w.2

def entry (n : ℕ) [NeZero n] : Plane n →+ Points A.μ where
  toFun u := A.D.table ι A.eq (divide L n (pick L n u))
  map_zero' := by
    rw [←map_zero (A.D.table ι A.eq),←map_zero (divide L n),A.equal,labelled,map_zero]
  map_add' u v := by
    rw [←map_add,←map_add,A.equal,map_add,labelled,labelled,labelled]

theorem independent (n : ℕ) [NeZero n] : Function.Injective (A.entry n) := by
  intro u v h
  simpa only [labelled] using (A.equal (pick L n u) (pick L n v)).mp h

theorem torsion (r : Plane n) : n • A.entry n r=0 := by
  rw [←map_nsmul]
  have h : n • r=0 := by ext <;> simp [nsmul_eq_mul]
  rw [h,map_zero]

theorem enumerate (t : grid L) (ht : n • (t:ℂ)∈L.lattice) :
    ∃ r : Plane n, A.entry n r=A.D.table ι A.eq t := by
  let u : L.lattice := ⟨_,ht⟩
  have hh : divide L n u=t := Subtype.ext (by
    change (n • (t:ℂ))/(n:ℂ)=(t:ℂ)
    rw [nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))])
  refine ⟨label L n u,?_⟩
  rw [←hh]
  exact (A.equal _ _).mpr (labelled _)

def pair {m : AA} : Points m → AA × AA
  | .zero => (0,0)
  | .some x y _ => (x,y)

def list (n : ℕ) [NeZero n] : Finset AA :=
  insert A.μ (Finset.univ.biUnion (fun r : Plane n =>
    {(pair (A.entry n r)).1,(pair (A.entry n r)).2}))

theorem fixed (g : GI) (hg : ∀ x∈A.list n, g x=x) :
    ∃ h : g A.μ=A.μ, ∀ t : grid L, n • (t:ℂ)∈L.lattice →
      onPoints g.toRingHom h (A.D.table ι A.eq t)=A.D.table ι A.eq t := by
  have h := hg A.μ (Finset.mem_insert_self ..)
  refine ⟨h,?_⟩
  intro t ht
  obtain ⟨r,hr⟩ := A.enumerate t ht
  rw [←hr]
  have hu := hg (pair (A.entry n r)).1 (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_insert_self ..⟩))
  have hv := hg (pair (A.entry n r)).2 (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)⟩))
  cases hh : A.entry n r with
  | zero => rfl
  | some u v he =>
    rw [hh] at hu hv
    erw [onPoints_some,Affine.Point.some.injEq]
    exact ⟨hu,hv⟩

end Frame

variable {ι : AA →+* ℂ} {W : Type} [Fintype W] {P : W → PeriodPair} {a₀ b₀ : W → ℂ}

def Protected (T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)) (n B : ℕ) : Prop :=
  ∀ q : ℕ, B<q → ∀ (k : Type) [Field k] [CharP k q] (ρ : ZI →+* k), ∀ i,
    ReciprocalSums.EllipticCurves.CM.Clean ρ (T i).μ ∧
    ∀ g : GI, Inertia ρ g → ∃ h : g (T i).μ=(T i).μ, ∀ t : grid (P i),
      n • (t:ℂ)∈(P i).lattice →
      onPoints g.toRingHom h ((T i).D.table ι (T i).eq t)=(T i).D.table ι (T i).eq t

theorem protect (T : ∀ i, Frame ι (P i) (a₀ i) (b₀ i)) (n : ℕ) [NeZero n] :
    ∃ B : ℕ, Protected T n B := by
  let S := Finset.univ.biUnion (fun i => (T i).list n)
  obtain ⟨B,hB⟩ := ReciprocalSums.EllipticCurves.CM.initial S
  refine ⟨B,?_⟩
  intro q hq k _ _ ρ i
  obtain ⟨h₁,h₂⟩ := hB q hq k ρ
  have hs (x : AA) (hx : x∈(T i).list n) : x∈S :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩
  exact ⟨h₂ _ (hs _ (Finset.mem_insert_self ..)) (T i).nz (T i).no,
    fun g hg => (T i).fixed g (fun x hx => h₁ g hg x (hs x hx))⟩

open ReciprocalSums.EllipticCurves.Center.Receiver.CM ReciprocalSums.QuadraticOrders
open scoped nonZeroDivisors
variable {A : Type} [CommRing A] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    {p N : ℕ} [Fact p.Prime] {f : Form p N} {πN : A →+* ZMod N}

/-- The actual two horizontal markings and all old level markings.
The bound is uniform in the finite family R and is outside the q quantifier. -/
theorem horizontal (S : DyadicAt p πN) (o : Oriented A f)
    (hp : p%8=7) (R : W → (Ideal A)⁰) (n : ℕ) [NeZero n] :
    ∃ a b : W → ℂ, (∀ i, Lambda.Axis o (R i).val (dyadic (1-S.ω)) (a i) ∧
      Lambda.Axis o (R i).val (dyadic S.ω) (b i)) ∧
    ∃ T : ∀ i, Frame embedding (Lambda.lat o (R i)) (a i) (b i),
    ∃ B : ℕ, Protected T n B := by
  choose a b ha hb hc hd using fun i => Lambda.turn (o:=o) (S:=S) hp (R i)
  let T := fun i => Classical.choice (realize embedding (hc i) (hd i))
  exact ⟨a,b,fun i => ⟨ha i,hb i⟩,T,protect T n⟩

end ReciprocalSums.ComplexMultiplication.Analytic
