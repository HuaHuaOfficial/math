import ReciprocalSums.Descent.ComplexMultiplication.CMVertical
import ReciprocalSums.CMForms.CMFixed
import ReciprocalSums.CMForms.CMNorm

/-! The inclusion of the actual CM level pair, in algebraic coordinates.
Both Legendre charts are independent. In particular the level may be even and
the half periods on the target are NOT the images of the half periods on the
source. Sums are on the actual N-element subgroup with no choice of signs. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
open ReciprocalSums.Frobenius PeriodPair ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm ReciprocalSums.Selmer WeierstrassCurve
open scoped Classical

variable {L M : PeriodPair} {N : ℕ}

theorem of_level {A : Type} [CommRing A] {p : ℕ} {f : Form p N} (o : Oriented A f)
    (π : A →+* ZMod N) (G : AddSubgroup A) (hg : covered π G)
    (hL : ∀ z : ℂ, z∈L.lattice ↔ z∈(level π G).map o.i.toAddMonoidHom)
    (hM : ∀ z : ℂ, z∈M.lattice ↔ z∈G.map o.i.toAddMonoidHom) :
    ∃ C : Cover L M (ZMod N), ∀ j, ∃ t ∈ G, π t = j ∧ o.i t = C.rep j := by
  choose s hs hp using hg
  let r := fun i => s i-s 0
  have hr (i) : r i ∈ G := G.sub_mem (hs i) (hs 0)
  have he (i) : π (r i)=i := by rw [show r i=s i-s 0 from rfl,map_sub,hp,hp,sub_zero]
  refine ⟨⟨fun j => o.i (r j),?_,?_,?_,?_,?_,?_⟩,fun j => ⟨r j,hr j,he j,rfl⟩⟩
  · change o.i (s 0-s 0) = 0
    rw [sub_self,map_zero]
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hL z).mp hz
    exact (hM _).mpr ⟨x,hx.1,rfl⟩
  · exact fun j => (hM _).mpr ⟨r j,hr j,rfl⟩
  · intro i j
    refine (hL _).mpr ⟨r i+r j-r (i+j),
      ⟨G.sub_mem (G.add_mem (hr i) (hr j)) (hr _),?_⟩,?_⟩
    · change π (r i+r j-r (i+j))=0
      rw [map_sub,map_add,he,he,he,sub_self]
    · change o.i (r i+r j-r (i+j))=_
      rw [map_sub,map_add]
  · intro i hi
    obtain ⟨x,hx,heq⟩ := (hL _).mp hi
    have hri : x=r i := o.inj heq
    exact (he i).symm.trans (by rw [←hri];exact hx.2)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (hM _).mp hz
    refine ⟨π x,(hL _).mpr ⟨x-r (π x),⟨G.sub_mem hx (hr _),?_⟩,map_sub o.i _ _⟩⟩
    change π (x-r (π x))=0
    rw [map_sub,he,sub_self]

variable (C : Cover L M (ZMod N))

theorem distinct (i j : ZMod N) : C.rep i-C.rep j ∈ L.lattice ↔ i=j := by
  constructor
  · intro h
    have ha := C.add (i-j) j
    rw [sub_add_cancel] at ha
    apply sub_eq_zero.mp
    apply C.sep
    simpa only [show C.rep (i-j)+C.rep j-C.rep i+(C.rep i-C.rep j)=C.rep (i-j)
      by abel] using L.lattice.add_mem ha h
  · rintro rfl
    rw [sub_self]
    exact L.lattice.zero_mem

private def index : ZMod N × L.lattice → M.lattice :=
  fun u => ⟨u.2.val-C.rep u.1,M.lattice.sub_mem (C.le u.2.property) (C.mem _)⟩

private theorem bij : Function.Bijective (index C) := by
  constructor
  · rintro ⟨i,s⟩ ⟨j,t⟩ he
    have hh : s.val-C.rep i=t.val-C.rep j := Subtype.ext_iff.mp he
    have hij : i=j := by
      apply (distinct C i j).mp
      have eq : C.rep i-C.rep j=s.val-t.val := by
        calc
          _ = s.val-t.val - ((s.val-C.rep i)-(t.val-C.rep j)) := by abel
          _ = _ := by rw [hh,sub_self,sub_zero]
      rw [eq]
      exact L.lattice.sub_mem s.property t.property
    subst j
    exact Prod.ext rfl (Subtype.ext (sub_left_inj.mp hh))
  · intro s
    obtain ⟨j,hj⟩ := C.all (-s.val) (M.lattice.neg_mem s.property)
    have hm : s.val+C.rep j ∈ L.lattice := by
      rw [show s.val+C.rep j= -(-s.val-C.rep j) by abel]
      exact L.lattice.neg_mem hj
    exact ⟨(j,⟨_,hm⟩),Subtype.ext (add_sub_cancel_right s.val (C.rep j))⟩

variable [NeZero N]

theorem periods (z w : ℂ) :
    ℘[M] z-℘[M] w = ∑ j, (℘[L] (z+C.rep j)-℘[L] (w+C.rep j)) := by
  let e := Equiv.ofBijective (index C) (bij C)
  have h := e.hasSum_iff.mpr ((M.hasSum_weierstrassP z).sub (M.hasSum_weierstrassP w))
  refine HasSum.unique (HasSum.prod_fiberwise h ?_)
    (hasSum_fintype (fun j => ℘[L] (z+C.rep j)-℘[L] (w+C.rep j)))
  intro j
  refine ((L.hasSum_weierstrassP (z+C.rep j)).sub
    (L.hasSum_weierstrassP (w+C.rep j))).congr_fun ?_
  intro t
  change 1/(z-(t.val-C.rep j))^2-1/(t.val-C.rep j)^2-
      (1/(w-(t.val-C.rep j))^2-1/(t.val-C.rep j)^2)=
    1/(z+C.rep j-t.val)^2-1/t.val^2-(1/(w+C.rep j-t.val)^2-1/t.val^2)
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
    show z-(t.val-C.rep j)=z+C.rep j-t.val by abel,
    show w-(t.val-C.rep j)=w+C.rep j-t.val by abel]

theorem deriv (z : ℂ) :
    ℘'[M] z = ∑ j, ℘'[L] (z+C.rep j) := by
  let e := Equiv.ofBijective (index C) (bij C)
  have h := e.hasSum_iff.mpr (M.hasSum_derivWeierstrassP z)
  refine HasSum.unique (HasSum.prod_fiberwise h ?_)
    (hasSum_fintype (fun j => ℘'[L] (z+C.rep j)))
  intro j
  refine (L.hasSum_derivWeierstrassP (z+C.rep j)).congr_fun ?_
  intro t
  change -2/(z-(t.val-C.rep j))^3= -2/(z+C.rep j-t.val)^3
  rw [show z-(t.val-C.rep j)=z+C.rep j-t.val by abel]

variable {ι : AA →+* ℂ} {a b d e : ℂ} (A : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι L a b) (B : ReciprocalSums.ComplexMultiplication.Analytic.Frame ι M d e)

theorem affine (z : ℂ) :
    (B.D.r/A.D.r)^2 * WP.x M d e z =
      (∑ j, WP.x L a b (z+C.rep j)) - ∑ j, WP.x L a b (d+C.rep j) := by
  simp only [WP.x, ←Finset.sum_div, ←sub_div, ←Finset.sum_sub_distrib,
    sub_sub_sub_cancel_right]
  rw [←periods C,div_pow,B.D.sq,A.D.sq]
  have h := sub_ne_zero.mpr B.D.hd
  have k := sub_ne_zero.mpr A.D.hd
  field_simp

theorem ordinate (z : ℂ) :
    (B.D.r/A.D.r)^3 * B.D.y z = ∑ j, A.D.y (z+C.rep j) := by
  simp only [ReciprocalSums.ComplexMultiplication.Analytic.Mark.y,←Finset.sum_div]
  rw [←deriv C,←A.D.sq,←B.D.sq]
  have ha := A.D.rne
  have hb := B.D.rne
  field_simp

theorem coords (t : grid L) (ht : (t:ℂ)∉L.lattice) :
    ι (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (A.D.table ι A.eq t)).1 = WP.x L a b t ∧
    ι (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (A.D.table ι A.eq t)).2 = A.D.y t := by
  have h := A.D.square ι A.eq t
  change _=A.D.point t at h
  rw [A.D.off ht] at h
  cases hp : A.D.table ι A.eq t with
  | zero => exact (ht ((A.D.zero ι A.eq t).mp hp)).elim
  | some u v hv =>
    rw [hp,onPoints_some,Affine.Point.some.injEq] at h
    exact h

omit [NeZero N] in
theorem rep_period (j : ZMod N) : N • C.rep j ∈ L.lattice := by
  have ht (n : ℕ) : n • C.rep j - C.rep (n • j) ∈ L.lattice := by
    induction n with
    | zero => simp [C.zero]
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul,
        show n • C.rep j+C.rep j-C.rep (n • j+j) =
          (n • C.rep j-C.rep (n • j))+(C.rep (n • j)+C.rep j-C.rep (n • j+j))
          by abel]
      exact L.lattice.add_mem ih (C.add _ _)
  have hz : N • j=0 := by simp [nsmul_eq_mul]
  simpa only [hz,C.zero,sub_zero] using ht N

include C in
omit [NeZero N] in
theorem mult_period {z : ℂ} (hz : z∈M.lattice) : N • z ∈ L.lattice := by
  obtain ⟨i,hi⟩ := C.all z hz
  have h' := L.lattice.toAddSubgroup.nsmul_mem hi N
  rw [smul_sub] at h'
  simpa only [sub_add_cancel] using L.lattice.add_mem h' (rep_period C i)

def shift (j : ZMod N) : grid L := ⟨C.rep j,N,NeZero.pos _,rep_period C j⟩

def forward : grid L →+ grid M where
  toFun t := ⟨t.val,by
    obtain ⟨n,hn,h⟩ := t.property
    exact ⟨n,hn,C.le h⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def back : grid M →+ grid L where
  toFun t := ⟨t.val,by
    obtain ⟨n,hn,h⟩ := t.property
    exact ⟨N*n,Nat.mul_pos (NeZero.pos _) hn,by rw [mul_smul];exact mult_period C h⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def traceX (t : grid L) : AA :=
  ∑ j, (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (A.D.table ι A.eq (t+shift C j))).1

def traceY (t : grid L) : AA :=
  ∑ j, (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair (A.D.table ι A.eq (t+shift C j))).2

def base : grid L :=
  back C (⟨d,2,by decide,by rw [two_smul];exact B.D.ta⟩ : grid M)

def unit : grid L :=
  back C (⟨e,2,by decide,by rw [two_smul];exact B.D.tb⟩ : grid M)

theorem away {t : grid L} (h : (t:ℂ)∉M.lattice) (i : ZMod N) :
    ((t+shift C i : grid L):ℂ)∉L.lattice := by
  intro he
  apply h
  simpa only [add_sub_cancel_right] using M.lattice.sub_mem
    (C.le (show (t:ℂ)+C.rep i∈L.lattice from he)) (C.mem i)

theorem embedX (t : grid L) (h : (t:ℂ)∉M.lattice) :
    ι (traceX C A t-traceX C A (base C B)) =
      (B.D.r/A.D.r)^2 * WP.x M d e t := by
  have hn : ((base C B):ℂ) ∉ M.lattice := B.D.ha
  rw [affine C A B, map_sub, traceX, traceX, map_sum, map_sum]
  exact congrArg₂ (·-·)
    (Finset.sum_congr rfl fun j _ => (coords A _ (away C h j)).1)
    (Finset.sum_congr rfl fun j _ => (coords A _ (away C hn j)).1)

theorem embedY (t : grid L) (h : (t:ℂ)∉M.lattice) :
    ι (traceY C A t) = (B.D.r/A.D.r)^3 * B.D.y t := by
  rw [ordinate C A B,traceY,map_sum]
  exact Finset.sum_congr rfl fun j _ => (coords A _ (away C h j)).2

include C in
theorem scale : ∃ r : AA, r≠0 ∧ ι r = B.D.r/A.D.r := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq
    (traceX C A (unit C B)-traceX C A (base C B)) (show 0<2 by decide)
  have hz : ι v ^2 = (B.D.r/A.D.r)^2 := by
    rw [←map_pow,hv,embedX C A B _ (show ((unit C B):ℂ)∉M.lattice from B.D.hb)]
    change _ * ((℘[M] e-℘[M] d)/(℘[M] e-℘[M] d))=_
    rw [div_self (sub_ne_zero.mpr B.D.hd),mul_one]
  have hr : ∃ r, ι r = B.D.r/A.D.r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h|h
    · exact ⟨v,h⟩
    · exact ⟨-v,by rw [map_neg,h,neg_neg]⟩
  obtain ⟨r,hr⟩ := hr
  exact ⟨r,fun he => (div_ne_zero B.D.rne A.D.rne)
    (by rw [←hr,he,map_zero]),hr⟩

/-- One algebraic scale for both coordinates, for all levels at once. -/
theorem comparison :
    ∃ r : AA, r≠0 ∧ ι r = B.D.r/A.D.r ∧ ∀ t : grid L,
      let P := B.D.table ι B.eq (forward C t)
      (P=0 ↔ ∃ j, A.D.table ι A.eq t=A.D.table ι A.eq (shift C j)) ∧
      (P≠0 → r^2 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).1 = traceX C A t-traceX C A (base C B) ∧
             r^3 * (ReciprocalSums.ComplexMultiplication.Analytic.Frame.pair P).2 = traceY C A t) := by
  obtain ⟨r,hr,hι⟩ := scale C A B
  refine ⟨r,hr,hι,fun t => ⟨?_,?_⟩⟩
  · rw [B.D.zero]
    change (t:ℂ)∈M.lattice ↔ _
    constructor
    · intro ht
      obtain ⟨j,hj⟩ := C.all _ ht
      exact ⟨j,(A.D.residue ι A.eq _ _).mpr hj⟩
    · rintro ⟨j,hj⟩
      have hh : (t:ℂ)-C.rep j ∈ L.lattice := (A.D.residue ι A.eq _ _).mp hj
      simpa only [sub_add_cancel] using M.lattice.add_mem (C.le hh) (C.mem j)
  · intro h
    have hn : (t:ℂ)∉M.lattice := fun he => h ((B.D.zero ι B.eq (forward C t)).mpr he)
    obtain ⟨hx,hy⟩ := coords B (forward C t) hn
    constructor
    · apply ι.injective
      rw [map_mul,map_pow,hι,hx]
      exact (embedX C A B _ hn).symm
    · apply ι.injective
      rw [map_mul,map_pow,hι,hy]
      exact (embedY C A B _ hn).symm

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Velu
