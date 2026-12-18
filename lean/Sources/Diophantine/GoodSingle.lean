import DotsGoodLeading

/-! Red83a. Every pivot lives in the *same* old denominator chart d
and reduces to an actual formal point. The normalization d was
chosen before the new prime and never changes between rows. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open DotsMod.Projector DotsMod.Projector.HeckeSpan UpperHalfPlane Inert TateImage
open Center.Receiver.CM.QSeries.Wheel
open scoped Classical

variable {S k K : Type} [CommRing S] [Field k] [Field K]
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    {e : S →+* ℂ} {π : S →+* k} {p d M : ℕ}
    {c : ℂ} {u : k} {v : K} {m : ℚ} {b : ℕ → ℚ}
    {F : ℍ → ℂ} {A : Coord IntCoord}

def readRow (U : ℂ →+ Points c) (hd : d≠0) : (ℍ → ℂ) →+ (ℍ → Points c) where
  toFun X z := U (X (dil d hd z))
  map_zero' := by funext z; exact map_zero U
  map_add' X Y := by funext z; exact map_add U _ _

lemma read_defect (U : ℂ →+ Points c) (hd : d≠0) [Fact p.Prime] :
    readRow U hd (defect m p F) = sumAt m p (fun z => U (F z)) d hd := by
  funext z
  change U (defect m p F (dil d hd z))=_
  simp only [defect,map_sub,map_sum,map_zsmul,sumAt,Pi.sub_apply,Finset.sum_apply,
    Function.comp_apply,Pi.smul_apply]

lemma read_expand (U : ℂ →+ Points c) (hd : d≠0) [hp : Fact p.Prime] :
    (readRow U hd F ∘ tile p none) =
      readRow U (mul_ne_zero hp.out.ne_zero hd) F := by
  have he : dil d hd ∘ tile p none = dil (p*d) (mul_ne_zero hp.out.ne_zero hd) := by
    funext z
    exact (dil_tile (p:=p) hd z).symm
  exact congrArg (fun f : ℍ → ℍ => fun z => U (F (f z))) he

theorem Chart.combo (U : ℂ →+ Points c)
    (h : Chart A (fun z => U (F z))) (D : System e π c u v)
    (ht : Anchor D.diagram) (hr : Roots e)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    (hd : d≠0) {x : Row} (hx : x∈space m F b M d) :
    ∃ P : Points v, Pass D.diagram (readRow U hd x.1) P := by
  unfold space at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q,hq,_,hq',rfl⟩ := hx
    change ∃ P : Points v, Pass D.diagram (readRow U hd (defect m q F)) P
    rw [read_defect]
    exact h.older D ht hr hy m hd hq'
  | zero =>
    rw [show (0:Row).1=0 from rfl,map_zero]
    exact ⟨0,Pass.zero⟩
  | neg x _ ih =>
    obtain ⟨P,hP⟩ := ih
    rw [show (-x).1 = -x.1 from rfl,map_neg]
    exact ⟨-P,hP.neg⟩
  | add x y _ _ ih ik =>
    obtain ⟨P,hP⟩ := ih
    obtain ⟨Q,hQ⟩ := ik
    rw [show (x+y).1 = x.1+y.1 from rfl,map_add]
    exact ⟨P+Q,hP.add hQ ht⟩

variable {I : Type} [Fintype I]
def rows {A : Type} [AddCommGroup A] (P : I → A) : (I → ℤ) →+ A where
  toFun n := ∑ i, n i • P i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

lemma Pass.rows {P : I → Points v} {X : I → ℍ → ℂ} {U : ℂ →+ Points c}
    {D : System e π c u v} {hd : d≠0}
    (hp : ∀ i, Pass D.diagram (readRow U hd (X i)) (P i))
    (ht : Anchor D.diagram) (n : I → ℤ) :
    Pass D.diagram (readRow U hd (∑ i, n i • X i)) (Triples.rows P n) := by
  simp only [map_sum,map_zsmul]
  exact Pass.sum Finset.univ (fun i => n i • readRow U hd (X i))
    (fun i => n i • P i) ht (fun i _ => (hp i).zsmul ht _)

variable [hpr : Fact p.Prime] [CharP K p] [CharP k p]

theorem vanish_row (U : ℂ →+ Points c)
    (h : Chart A (fun z => U (F z)))
    (D : System e π c u (subfield K (muBar m p)))
    (ht : Anchor D.diagram) (hr : Roots e)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    (hl : 2<p) (hΔ : (E (subfield K (muBar m p))).Δ ≠ 0)
    {hd : d≠0} {P : I → Fiber K (muBar m p)} {X : I → ℍ → ℂ}
    (hp : ∀ i, Pass D.diagram (readRow U hd (X i)) (P i))
    {a : ℤ} {n : I → ℤ} (he : a • defect m p F = ∑ i, n i • X i) : rows P n=0 := by
  refine D.pull_zero p ht (Pass.rows hp ht n) ?_
  rw [←he,read_expand,map_zsmul,read_defect]
  simpa only [smul_zero] using
    (h.newprime m D ht hr hy hl hΔ hd).zsmul ht a

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.Chart.combo
#print axioms DotsCurve.FrobProof.Triples.vanish_row
end

/-! Red83b. At a single sufficiently large prime, no nonzero integral
combination of the finite pivots can die on reduction. This includes
the case of arbitrarily high common p-divisibility of their coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1110000
noncomputable section
namespace DotsCurve.FrobProof.Triples
open DotsMod.Projector DotsMod.Projector.HeckeSpan UpperHalfPlane Inert TateImage
open Center.Receiver Center.Receiver.CM Center.Receiver.CM.Return.Landing
open scoped Classical

variable {S k K : Type} [CommRing S] [Field k] [Field K]
    [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
    {e : S →+* ℂ} {π : S →+* k} {p d M : ℕ}
    [hpr : Fact p.Prime] [CharP K p] [CharP k p]
    {u : k} {m : ℚ} {b : ℕ → ℚ} {F : ℍ → ℂ} {A : Coord IntCoord}
    {L : PeriodPair} {α β : ℂ} (H : DotsCM.Analytic.Mark L α β)
    (he : WP.lam L α β=(m:ℂ))
    [Fintype (Orders (freq m F b M))]

local notation "V" => freq m F b M
local notation "J" => Orders V

lemma residue_injective
    (D : System e π (m:ℂ) u (subfield K (muBar m p)))
    (ht : Anchor D.diagram)
    (hl : 2<p) (hΔ : (E (subfield K (muBar m p))).Δ ≠ 0)
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0)
    {hd : d≠0}
    (hsz : ∀ i : J,d*i.val<p)
    (hn : ∀ i : J, Preserved e π (V (pivot V i) i.val))
    {P : J → Fiber K (muBar m p)}
    (hp : ∀ i, Pass D.diagram
        (readRow (periodMap H he) hd (pivot V i).val.1) (P i))
    (z : J → ℤ) (hz' : rows P z = 0) : z=0 := by
  let X := fun i : J => (pivot V i).val.1
  have hpass (y : J → ℤ) :
      Pass D.diagram (readRow (periodMap H he) hd (∑ i, y i • X i)) (rows P y) :=
    Pass.rows (X:=X) hp ht y
  refine detects (k:=k) hl hΔ (rows P) (fun y => D.tiny (hpass y)) ?_ z hz'
  intro y hy hprim
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => y i ≠ 0) (fun i : J => i.val) (by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩)
  have hi' := (Finset.mem_filter.mp hi).2
  obtain ⟨hstart,hcoef⟩ := starts_sum V Finset.univ y i (Finset.mem_univ i) hi'
    (fun j hj hj' => hmin j (Finset.mem_filter.mpr ⟨hj,hj'⟩))
  let w := ∑ j, y j • pivot V j
  have hw := all_rows hF hs hz w.property
  have hnz : i.val≠0 := by
    intro he'
    apply hstart.1
    change w.val.2 i.val=0
    rw [he',hw.2.1]
  have hh : Preserved e π (w.val.2 i.val) := by
    change Preserved e π (V w i.val)
    rw [hcoef]
    exact Preserved.scale (p:=p) (hn i) (hprim i hi')
  have heq : w.val.1=∑ j, y j • X j := by
    let r : space m F b M 0 →+ (ℍ → ℂ) :=
      { toFun := fun x => x.val.1
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change r (∑ j, y j • pivot V j) = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  refine System.first_of_series H he D hw.2.2 hd hnz (hsz i) hstart.2 hh ?_
  rw [heq]
  exact hpass y

theorem prime_identity (h : Chart A (fun z => periodMap H he (F z)))
    (D : System e π (m:ℂ) u (subfield K (muBar m p)))
    (ht : Anchor D.diagram) (hr : Roots e)
    (hy : ((PowerSeries.constantCoeff (analytic.formal (Int.castRingHom ℂ) (A 1)):ℤ):k)≠0)
    (hl : 2<p) (hΔ : (E (subfield K (muBar m p))).Δ ≠ 0)
    (hF : F∈lifted M L) (hs : series (fun n => (b n:ℂ)/H.r) F) (hz : b 0=0)
    (hd : d≠0) (hc : ∀ i : J, (pivot V i).val ∈ space m F b M d)
    (hsz : ∀ i : J,d*i.val<p)
    (hn : ∀ i : J, Preserved e π (V (pivot V i) i.val))
    (hnp : ¬p∣M) :
    defect m p F = 0 := by
  obtain ⟨a,n,ha,heq⟩ := represent_prime (m:=m) hF hs hz hnp
  let X := fun i : J => (pivot V i).val.1
  choose P hp using fun i : J => Chart.combo (periodMap H he) h D ht hr hy hd (hc i)
  have hv := vanish_row (X:=X) (P:=P) (hd:=hd) (periodMap H he) h D ht hr hy hl hΔ hp heq
  have hz' := residue_injective H he D ht hl hΔ hF hs hz hsz hn hp n hv
  rw [hz'] at heq
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] at heq
  funext z
  have hval := congrFun heq z
  change a • defect m p F z = (0:ℂ) at hval
  rw [zsmul_eq_mul] at hval
  exact (mul_eq_zero.mp hval).resolve_left (Int.cast_ne_zero.mpr ha)

end DotsCurve.FrobProof.Triples
#print axioms DotsCurve.FrobProof.Triples.residue_injective
#print axioms DotsCurve.FrobProof.Triples.prime_identity
end
