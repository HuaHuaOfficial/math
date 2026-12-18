import DotsGoodTriples

/-! Red79. Uniform realization of integral projective words under
simultaneous specialization.  A pair of arbitrary integer multiples
need not remain distinct over the residue field; all three actual
additions below do. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace DotsCurve.FrobProof.Triples
open WeierstrassCurve Filter
open scoped Classical WeierstrassCurve.Projective

variable {R F k K Z : Type} [CommRing R] [Field F] [Field k] [Field K]
  {m : F} {u : k} {v : K}

structure Diagram (R : Type) [CommRing R] (Z : Type) (m : F) (u : k) (v : K) where
  par : R
  loc : Filter Z
  read : Z → R →+* F
  base : R →+* k
  gen : R →+* K
  read_par : ∀ z, read z par=m
  base_par : base par=u
  gen_par : gen par=v
  open_ne : ∀ r : R, base r≠0 → ∀ᶠ z in loc, read z r≠0
  gen_ne : ∀ r : R, base r≠0 → gen r≠0
  rigid : ∀ r : R, (∀ᶠ z in loc, read z r=0) → gen r=0

structure Realizes (D : Diagram R Z m u v) (A : Coord R)
    (f : Z → Points m) (P : Points u) (Q : Points v) : Prop where
  tail : ∀ᶠ z in D.loc, Shows (D.read z ∘ A) (f z)
  centre : Shows (D.base ∘ A) P
  reduced : Shows (D.gen ∘ A) Q

lemma read_neg (φ : R →+* k) {w : R} (hw : φ w=u) {A : Coord R} {P : Points u}
    (hp : Shows (φ ∘ A) P) : Shows (φ ∘ (model w).neg A) (-P) := by
  rw [←change_neg,hw]
  exact hp.neg

lemma read_plus (φ : R →+* k) {w : R} (hw : φ w=u) {A B : Coord R} {P Q : Points u}
    (hp : Shows (φ ∘ A) P) (hq : Shows (φ ∘ B) Q) (hne : φ (cross A B)≠0) :
    Shows (φ ∘ (model w).addXYZ A B) (P+Q) := by
  rw [←change_plus,hw]
  exact hp.plus hq (by rwa [change_cross])

variable {D : Diagram R Z m u v} {A B : Coord R} {f g : Z → Points m}
  {P P' : Points u} {Q Q' : Points v}

lemma Realizes.neg (h : Realizes D A f P Q) :
    Realizes D ((model D.par).neg A) (-f) (-P) (-Q) :=
  ⟨h.tail.mono (fun z hz => read_neg _ (D.read_par z) hz),
    read_neg _ D.base_par h.centre,read_neg _ D.gen_par h.reduced⟩

lemma Realizes.plus (h : Realizes D A f P Q) (h' : Realizes D B g P' Q')
    (he : cross (D.base ∘ A) (D.base ∘ B)≠0) :
    Realizes D ((model D.par).addXYZ A B) (f+g) (P+P') (Q+Q') := by
  rw [change_cross] at he
  refine ⟨?_,read_plus _ D.base_par h.centre h'.centre he,
    read_plus _ D.gen_par h.reduced h'.reduced (D.gen_ne _ he)⟩
  filter_upwards [h.tail,h'.tail,D.open_ne _ he] with z hz gz e
  exact read_plus _ (D.read_par z) hz gz e

def Anchor (D : Diagram R Z m u v) : Prop :=
  ∃ (A : Coord R) (f : Z → Points m) (P : Points u) (Q : Points v), Realizes D A f P Q ∧ P ≠ 0 ∧ yy P ≠ yy (-P)

def Pass (D : Diagram R Z m u v) (f : Z → Points m) (Q : Points v) : Prop :=
  ∃ A, Realizes D A f 0 Q

lemma Pass.zero : Pass D 0 0 := by
  have hz {L : Type} [Field L] (φ : R →+* L) (n : L) :
      Shows (φ ∘ ![(0:R),1,0]) (0:Points n) := by
    rw [show φ ∘ ![(0:R),1,0] = ![(0:L),1,0] by funext i; fin_cases i <;> simp]
    exact Shows.zero
  exact ⟨![(0:R),1,0],Eventually.of_forall (fun _ => hz _ _),hz _ _,hz _ _⟩

lemma Pass.neg (h : Pass D f Q) : Pass D (-f) (-Q) := by
  obtain ⟨A,h⟩ := h
  exact ⟨_,by simpa only [neg_zero] using h.neg⟩

lemma Pass.add (h : Pass D f Q) (h' : Pass D g Q') (ht : Anchor D) :
    Pass D (f+g) (Q+Q') := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := h'
  obtain ⟨W,t,T,U,hw,ht,hy⟩ := ht
  have l := ha.plus hw (ha.centre.zero_left hw.centre ht)
  have r := hb.plus hw.neg (hb.centre.zero_left hw.neg.centre (neg_ne_zero.mpr ht))
  rw [zero_add] at l r
  have h := l.plus r (l.centre.diff r.centre ht (neg_ne_zero.mpr ht) hy)
  rw [add_neg_cancel,add_add_add_comm f t g (-t),add_neg_cancel,add_zero,
    add_add_add_comm Q U Q' (-U),add_neg_cancel,add_zero] at h
  exact ⟨_,h⟩

lemma Pass.zero_of_tail (h : Pass D f Q) (he : ∀ᶠ z in D.loc, f z=0) :
    Q=0 := by
  obtain ⟨A,h⟩ := h
  exact h.reduced.z.mp (D.rigid _ (by
    filter_upwards [h.tail,he] with z hz h₀
    exact hz.z.mpr h₀))

lemma Pass.unique (h : Pass D f Q) (h' : Pass D g Q') (ht : Anchor D)
    (he : f =ᶠ[D.loc] g) : Q=Q' := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  refine (h.add h'.neg ht).zero_of_tail ?_
  filter_upwards [he] with z hz
  rw [Pi.add_apply,Pi.neg_apply,hz,add_neg_cancel]

lemma Pass.nsmul (h : Pass D f Q) (ht : Anchor D) (n : ℕ) :
    Pass D (n • f) (n • Q) := by
  induction n with
  | zero => rw [zero_smul,zero_smul]; exact Pass.zero
  | succ n ih => rw [succ_nsmul,succ_nsmul]; exact ih.add h ht

lemma Pass.zsmul (h : Pass D f Q) (ht : Anchor D) (n : ℤ) :
    Pass D (n • f) (n • Q) := by
  cases n with
  | ofNat n =>
    change Pass D ((n:ℤ) • f) ((n:ℤ) • Q)
    rw [natCast_zsmul,natCast_zsmul]
    exact h.nsmul ht n
  | negSucc n =>
    rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg_smul,neg_smul,natCast_zsmul,natCast_zsmul]
    exact (h.nsmul ht _).neg

lemma Pass.sum {I : Type} (s : Finset I) (x : I → Z → Points m)
    (y : I → Points v) (ht : Anchor D) (hxy : ∀ i ∈ s, Pass D (x i) (y i)) :
    Pass D (∑ i∈s, x i) (∑ i∈s, y i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Pass.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hxy i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hxy j (Finset.mem_insert_of_mem hj))) ht

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.Pass.add
#print axioms DotsCurve.FrobProof.Triples.Pass.unique
#print axioms DotsCurve.FrobProof.Triples.Pass.zsmul
#print axioms DotsCurve.FrobProof.Triples.Pass.sum