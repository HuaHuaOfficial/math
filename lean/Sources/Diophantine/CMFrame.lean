import AstraGeometric
import Mathlib.Data.Fintype.Pigeonhole
import ReceiverWeierstrass
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! From the marked analytic lattice to the actual Legendre group.
The ordinate is fixed by one choice of square root per frame, not
chosen independently at different torsion points. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace DotsCM.Analytic
open DotsCurve DotsCurve.Center.Receiver.WP PeriodPair Filter WeierstrassCurve
open scoped Topology Classical

variable {L : PeriodPair} {z w a b : ℂ}

theorem addy (hz : z∉L.lattice) (hw : w∉L.lattice) (hn : ℘[L] z≠℘[L] w) :
    ℘'[L] (z+w) = -℘'[L] w-2*((℘'[L] z-℘'[L] w)/(2*(℘[L] z-℘[L] w)))*
      (℘[L] (z+w)-℘[L] w) := by
  have hs : z+w∉L.lattice := fun h => hn ((nequiv L hz hw).mpr (.inr h))
  have he : (fun t => ℘[L] (t+w)) =ᶠ[𝓝 z] addP L (℘[L] w) (℘'[L] w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      (L.analyticOnNhd_weierstrassP _ hz).continuousAt.eventually_ne hn] with t ht hte
    exact addx L ht hw hte
  have hp := (diff₁ L hs).comp_add_const z w
  have hq := (add_ode_at L (L.derivWeierstrassP_sq w hw) hz hn).1
  have hu := hp.unique (hq.congr_of_eventuallyEq he)
  rw [addx L hz hw hn]
  exact hu

structure Mark (L : PeriodPair) (a b : ℂ) where
  ha : a∉L.lattice
  hb : b∉L.lattice
  ta : a+a∈L.lattice
  tb : b+b∈L.lattice
  hd : ℘[L] b≠℘[L] a
  r : ℂ
  sq : r^2=℘[L] b-℘[L] a

namespace Mark
theorem exists_of_periods (ha : a∉L.lattice) (hb : b∉L.lattice)
    (ta : a+a∈L.lattice) (tb : b+b∈L.lattice) (hd : ℘[L] b≠℘[L] a) :
    Nonempty (Mark L a b) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (℘[L] b-℘[L] a) (show 0<2 by decide)
  exact ⟨⟨ha,hb,ta,tb,hd,r,hr⟩⟩

variable (H : Mark L a b)
include H

theorem rne : H.r≠0 := fun h =>
  sub_ne_zero.mpr H.hd (by rw [←H.sq,h,pow_two,zero_mul])

theorem third : a+b∉L.lattice ∧ ℘[L] (a+b)≠℘[L] a ∧ ℘[L] b≠℘[L] (a+b) := by
  have hc : a+b∉L.lattice := fun h => H.hd ((nequiv L H.hb H.ha).mpr
    (.inr (by rwa [add_comm])))
  refine ⟨hc,?_,?_⟩
  · intro he
    apply H.hb
    rcases (nequiv L hc H.ha).mp he with h|h
    · simpa using h
    · convert L.lattice.sub_mem h H.ta using 1
      abel
  · intro he
    apply H.ha
    rcases (nequiv L H.hb hc).mp he with h|h
    · convert L.lattice.neg_mem h using 1
      abel
    · convert L.lattice.sub_mem h H.tb using 1
      abel

theorem third_value : lam L a b=x L a b (a+b) := by
  obtain ⟨hc,hn,hn'⟩ := H.third
  have ht : a+b+(a+b)∈L.lattice := by
    convert L.lattice.add_mem H.ta H.tb using 1
    abel
  exact lam_eq L H.ha H.ta H.hb H.tb hc ht H.hd hn hn'

theorem valid : lam L a b≠0 ∧ lam L a b≠1 := by
  rw [H.third_value,x]
  refine ⟨div_ne_zero (sub_ne_zero.mpr H.third.2.1) (sub_ne_zero.mpr H.hd),?_⟩
  intro h
  exact H.third.2.2 ((sub_left_inj.mp ((div_eq_one_iff_eq (sub_ne_zero.mpr H.hd)).mp h)).symm)

theorem trace : 1+lam L a b = -3*℘[L] a/(℘[L] b-℘[L] a) := by
  have h := tr_cubic L H.ha H.ta H.hb
  rw [zero_two L H.tb,pow_two,zero_mul] at h
  have hh := (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (by norm_num : (4:ℂ)≠0) (sub_ne_zero.mpr H.hd))
  let d := ℘[L] b-℘[L] a
  have hd : d≠0 := sub_ne_zero.mpr H.hd
  have he : 3*(℘[L] a)^2-L.g₂/4 = -3*℘[L] a*d-d^2 := by
    unfold d
    linear_combination hh
  unfold lam
  rw [he]
  change 1+(-3*℘[L] a*d-d^2)/d^2= -3*℘[L] a/d
  field_simp
  ring

def y (z : ℂ) := (℘'[L] z/(℘[L] b-℘[L] a))/(2*H.r)

theorem regular (hz : z∉L.lattice) :
    (E (lam L a b)).Nonsingular (x L a b z) (H.y z) := by
  rw [smooth H.valid.1 H.valid.2,y,div_pow,mul_pow,H.sq,cubic_x L H.ha H.ta H.hb H.tb H.hd hz]
  have hd := sub_ne_zero.mpr H.hd
  field_simp
  ring

def point (z : ℂ) : Points (lam L a b) :=
  if hz : z∈L.lattice then 0 else .some _ _ (H.regular hz)

theorem off (hz : z∉L.lattice) :
    H.point z=.some (x L a b z) (H.y z) (H.regular hz) := by
  rw [point,dite_eq_right hz]

theorem zero_iff : H.point z=0 ↔ z∈L.lattice := by
  by_cases hz : z∈L.lattice
  · simp [point,hz]
  · rw [H.off hz]
    exact iff_of_false (Affine.Point.some_ne_zero _) hz

theorem periodic (h : w∈L.lattice) (z : ℂ) : H.point (z+w)=H.point z := by
  by_cases hz : z∈L.lattice
  · rw [H.zero_iff.mpr (L.lattice.add_mem hz h),H.zero_iff.mpr hz]
  have hs : z+w∉L.lattice := fun hm => hz (by
    simpa only [add_sub_cancel_right] using L.lattice.sub_mem hm h)
  rw [H.off hs,H.off hz,Affine.Point.some.injEq]
  have hp : ℘[L] (z+w)=℘[L] z := L.weierstrassP_add_coe z ⟨w,h⟩
  have hq : ℘'[L] (z+w)=℘'[L] z := L.derivWeierstrassP_add_coe z ⟨w,h⟩
  simp only [x,y,hp,hq,and_self]

theorem negative (z : ℂ) : H.point (-z)= -H.point z := by
  by_cases hz : z∈L.lattice
  · rw [H.zero_iff.mpr (L.lattice.neg_mem hz),H.zero_iff.mpr hz,neg_zero]
  rw [H.off (show -z∉L.lattice by simpa using hz),H.off hz,Affine.Point.neg_some,
    Affine.Point.some.injEq,neg_y]
  simp only [x,y,L.weierstrassP_neg,L.derivWeierstrassP_neg,neg_div,and_self]

theorem chord (hz : z∉L.lattice) (hw : w∉L.lattice) (hn : ℘[L] z≠℘[L] w) :
    H.point (z+w)=H.point z+H.point w := by
  have hsum : z+w∉L.lattice := fun h => hn ((nequiv L hz hw).mpr (.inr h))
  have hd := sub_ne_zero.mpr H.hd
  have hr := H.rne
  have hp := sub_ne_zero.mpr hn
  have hsep : x L a b w≠x L a b z := by
    unfold x
    exact fun h => hn (sub_left_inj.mp ((div_left_inj₀ hd).mp h)).symm
  let g := (℘'[L] z-℘'[L] w)/(2*(℘[L] z-℘[L] w))
  have he : (E (lam L a b)).slope (x L a b w) (x L a b z) (H.y w) (H.y z)=g/H.r := by
    rw [Affine.slope_of_X_ne hsep,div_eq_iff (sub_ne_zero.mpr hsep)]
    unfold x y g
    field_simp
    ring
  have hs : (E (lam L a b)).addX (x L a b w) (x L a b z) (g/H.r)=x L a b (z+w) := by
    change (g/H.r)^2+0*_- (-(1+lam L a b))-x L a b w-x L a b z=_
    rw [zero_mul,add_zero,sub_neg_eq_add,H.trace,div_pow,H.sq]
    unfold x g
    rw [addx L hz hw hn]
    ring
  rw [H.off hsum,H.off hz,H.off hw,add_comm (Affine.Point.some _ _ (H.regular hz)),
    Affine.Point.add_some (fun h => hsep h.1),Affine.Point.some.injEq,he,hs]
  refine ⟨rfl,?_⟩
  rw [Affine.addY,neg_y,Affine.negAddY,hs]
  change H.y (z+w)= - (g/H.r*(x L a b (z+w)-x L a b w)+H.y w)
  unfold y x g
  rw [addy hz hw hn]
  ring

omit H in
private theorem partner (hz : z∉L.lattice) :
    ∃ t : ℂ, t∉L.lattice ∧ t+t∉L.lattice ∧ z+t∉L.lattice ∧ z-t∉L.lattice := by
  have hx : ContinuousAt (fun t : ℂ => t+t) 0 := by fun_prop
  have hn : ContinuousAt (fun t : ℂ => z+t) 0 := by fun_prop
  have hm : ContinuousAt (fun t : ℂ => z-t) 0 := by fun_prop
  have d := hx.preimage_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds (0+0))
  have n := hn.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds
    (show z+0∉L.lattice by simpa using hz))
  have m := hm.preimage_mem_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds
    (show z-0∉L.lattice by simpa using hz))
  have hv : ∀ᶠ t in 𝓝[≠] (0:ℂ), t∉L.lattice ∧ t+t∉L.lattice ∧
      z+t∉L.lattice ∧ z-t∉L.lattice := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds d,
      mem_nhdsWithin_of_mem_nhds n,mem_nhdsWithin_of_mem_nhds m] with t ht hd hn hm
    have ht' : t≠0 := ht
    have hne : t+t≠0+0 := by
      rw [add_zero,←two_mul]
      exact mul_ne_zero two_ne_zero ht'
    have ho : t+t∉L.lattice := fun h => hd ⟨h,hne⟩
    exact ⟨fun h => ho (L.lattice.add_mem h h),ho,hn,hm⟩
  exact hv.exists

theorem twice (hz : z∉L.lattice) (h2 : z+z∉L.lattice) :
    H.point (z+z)=H.point z+H.point z := by
  obtain ⟨t,ht,h2t,hp,hm⟩ := partner hz
  have hneq : ℘[L] z≠℘[L] t :=
    fun h => (nequiv L hz ht).mp h |>.elim hm hp
  have hg : ℘[L] (z+t)≠℘[L] (z-t) := by
    intro he
    rcases (nequiv L hp hm).mp he with h|h
    · apply h2t
      convert h using 1
      abel
    · apply h2
      convert h using 1
      abel
  have h₁ := H.chord hz ht hneq
  have h₂ := H.chord hz (show -t∉L.lattice by simpa using ht)
    (by rw [L.weierstrassP_neg];exact hneq)
  rw [←sub_eq_add_neg,H.negative] at h₂
  have hall := H.chord hp hm hg
  rw [show z+t+(z-t)=z+z by abel,h₁,h₂] at hall
  rw [hall]
  abel

theorem eq_of_diff (hd : z-w∈L.lattice) : H.point z=H.point w := by
  simpa using H.periodic hd w

theorem additive (z w : ℂ) : H.point (z+w)=H.point z+H.point w := by
  by_cases hz : z∈L.lattice
  · rw [H.zero_iff.mpr hz,zero_add,add_comm z w,H.periodic hz]
  by_cases hw : w∈L.lattice
  · rw [H.zero_iff.mpr hw,add_zero,H.periodic hw]
  by_cases hs : z+w∈L.lattice
  · have he : z-(-w)∈L.lattice := by rwa [sub_neg_eq_add]
    rw [H.zero_iff.mpr hs,H.eq_of_diff he,H.negative,neg_add_cancel]
  by_cases hn : ℘[L] z=℘[L] w
  · have hd := ((nequiv L hz hw).mp hn).resolve_right hs
    have ht : z+z∉L.lattice := by
      intro hh
      apply hs
      convert L.lattice.sub_mem hh hd using 1
      abel
    have he : z+w-(z+z)∈L.lattice := by
      convert L.lattice.neg_mem hd using 1
      abel
    rw [H.eq_of_diff he,H.twice hz ht,H.eq_of_diff hd]
  · exact H.chord hz hw hn

def map : ℂ →+ Points (lam L a b) where
  toFun := H.point
  map_zero' := H.zero_iff.mpr (L.lattice.zero_mem)
  map_add' := H.additive

theorem kernel : H.map.ker=L.lattice.toAddSubgroup := by
  ext z
  exact H.zero_iff

theorem congruence (z w : ℂ) : H.map z=H.map w ↔ z-w∈L.lattice := by
  rw [←sub_eq_zero,←map_sub,← AddMonoidHom.mem_ker,H.kernel]
  rfl

theorem torsion (n : ℕ) (z : ℂ) : n • H.map z=0 ↔ n • z∈L.lattice := by
  rw [←map_nsmul]
  exact H.zero_iff

end Mark

/-! The coefficients of division polynomials are not needed to descend
a marked torsion table.  Under the transcendence assumption, every
doubling iterate stays affine and the iterates have distinct slopes at
infinity: U has leading coefficient 1 and V has leading coefficient 4^j.
This really uses characteristic zero.  It makes no integrality claim. -/
namespace Doubling
open Polynomial
variable {K : Type*} [Field K] {U V : K[X]}

private theorem sub_monic (hd : V.natDegree < U.natDegree) (hu : U.leadingCoeff=1) :
    (U-V).leadingCoeff=1 :=
  (leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans hu

private theorem refine_deg (m : K) (j : ℕ)
    (hd : V.natDegree < U.natDegree) (hu : U.leadingCoeff=1) (hv : V.leadingCoeff=4^j) :
    let P := (U^2-C m*V^2)^2
    let Q := C 4 * U * (U-V) * (U-C m*V) * V
    Q.natDegree < P.natDegree ∧ P.leadingCoeff=1 ∧ Q.leadingCoeff=4^(j+1) := by
  have hq : (C m*V).natDegree < U.natDegree := (natDegree_C_mul_le ..).trans_lt hd
  have hp : (C m*V^2).natDegree < (U^2).natDegree := by
    apply (natDegree_C_mul_le ..).trans_lt
    rw [natDegree_pow,natDegree_pow]
    omega
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [natDegree_pow,natDegree_sub_eq_left_of_natDegree_lt hp,natDegree_pow]
    have ha := natDegree_mul_le (p:=C (4:K) * U * (U-V) * (U-C m*V)) (q:=V)
    have hb := natDegree_mul_le (p:=C (4:K) * U * (U-V)) (q:=U-C m*V)
    have hc := natDegree_mul_le (p:=C (4:K)*U) (q:=U-V)
    have hh := natDegree_C_mul_le (4:K) U
    rw [natDegree_sub_eq_left_of_natDegree_lt hq] at hb
    rw [natDegree_sub_eq_left_of_natDegree_lt hd] at hc
    omega
  · rw [leadingCoeff_pow,sub_monic hp (by rw [leadingCoeff_pow,hu,one_pow]),one_pow]
  · simp only [leadingCoeff_mul,leadingCoeff_C,hu,hv,sub_monic hd hu,sub_monic hq hu,
      mul_one,pow_succ']

private theorem grows (D : Mark L a b) (m : K)
    (φ : K[X] →+* ℂ) (hφ : Function.Injective φ) (hmc : φ (C m)=lam L a b)
    (hz : z∉L.lattice) (hX : φ X=x L a b z) (j : ℕ) :
    (2^j:ℕ) • z ∉ L.lattice ∧
    ∃ U V : K[X], V.natDegree<U.natDegree ∧ U.leadingCoeff=1 ∧
      V.leadingCoeff=4^j ∧ φ U = φ V * x L a b ((2^j:ℕ) • z) := by
  induction j with
  | zero =>
    rw [pow_zero,one_smul]
    refine ⟨hz,X,1,?_,leadingCoeff_X,?_,?_⟩ <;> simp [hX]
  | succ j hj =>
    obtain ⟨ht,U,V,hd,hu,hv,he⟩ := hj
    let t := (2^j:ℕ) • z
    have hh : ∀ c : K, x L a b t ≠ φ (C c) := by
      intro c hf
      change φ U=φ V*x L a b t at he
      rw [hf,mul_comm,←map_mul] at he
      have hn := (natDegree_C_mul_le c V).trans_lt hd
      exact (ne_of_lt hn) (congrArg natDegree (hφ he).symm)
    have hx0 : x L a b t ≠ 0 := by simpa using hh 0
    have hx1 : x L a b t ≠ 1 := by simpa using hh 1
    have hxm : x L a b t ≠ lam L a b := hmc ▸ hh m
    have h2t : t+t∉L.lattice := by
      intro h
      have hq := cubic_x L D.ha D.ta D.hb D.tb D.hd (show t∉L.lattice from ht)
      have hm := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℂ)≠0) hx0)
        (sub_ne_zero.mpr hx1)) (sub_ne_zero.mpr hxm)
      rw [zero_two L h,zero_div,zero_pow (by decide : 2≠0)] at hq
      exact (mul_ne_zero (sub_ne_zero.mpr D.hd) hm) hq.symm
    rw [pow_succ',mul_smul,two_smul]
    obtain ⟨hdeg,h₁,h₂⟩ := refine_deg m j hd hu hv
    refine ⟨h2t,_,_,hdeg,h₁,h₂,?_⟩
    have hq := double L D.ha D.ta D.hb D.tb D.hd (show t∉L.lattice from ht) h2t
    simp only [map_pow,map_sub,map_mul,map_ofNat,hmc,he]
    unfold t at hq
    linear_combination -(φ V)^4 * hq

theorem in_field [CharZero K] [IsAlgClosed K] (D : Mark L a b) (ι : K →+* ℂ)
    (m : K) (hm : ι m=lam L a b) {n : ℕ} (hn : 0<n)
    (hz : z∉L.lattice) (ht : n • z∈L.lattice) :
    ∃ u v : K, ι u = x L a b z ∧ ι v = D.y z ∧ v^2=u*(u-1)*(u-m) := by
  have hx : x L a b z∈ι.range := by
    by_contra h
    let φ := eval₂RingHom ι (x L a b z)
    have hinj : Function.Injective φ := by
      apply (injective_iff_map_eq_zero φ).mpr
      intro p he
      by_contra hp
      apply h
      apply (IsAlgClosed.splits p).mem_range_of_isRoot hp
      rw [IsRoot,Polynomial.eval_map]
      exact he
    have hc : φ (C m)=lam L a b := by
      change eval₂ ι (x L a b z) (C m)=_
      rw [eval₂_C,hm]
    have hX : φ X=x L a b z := eval₂_X ..
    obtain ⟨i,j,hij,hmod⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => (⟨2^i%n,Nat.mod_lt _ hn⟩ : Fin n))
    have hh : (2^i:ℕ)%n=(2^j:ℕ)%n := congrArg Fin.val hmod
    obtain ⟨hi,U,V,_,hu,hv,he⟩ := grows D m φ hinj hc hz hX i
    obtain ⟨hj,P,Q,_,hp,hq,hf⟩ := grows D m φ hinj hc hz hX j
    have hzero := (D.torsion n z).mpr ht
    have hg : D.point ((2^i:ℕ) • z) = D.point ((2^j:ℕ) • z) := by
      change D.map _ = D.map _
      rw [map_nsmul,map_nsmul,nsmul_eq_mod_nsmul _ hzero,hh,←nsmul_eq_mod_nsmul _ hzero]
    rw [D.off hi,D.off hj,Affine.Point.some.injEq] at hg
    have hf' : U*Q=P*V := by
      apply hinj
      rw [map_mul,map_mul,he,hf,hg.1]
      ring
    have ht' := congrArg leadingCoeff hf'
    rw [leadingCoeff_mul,leadingCoeff_mul,hu,hp,hq,hv,one_mul,one_mul] at ht'
    have ht'' : (4:ℕ)^j=4^i := by exact_mod_cast ht'
    exact hij ((pow_right_strictMono₀ (by decide : (1:ℕ)<4)).injective ht'').symm
  obtain ⟨u,hu⟩ := hx
  have hp := (smooth D.valid.1 D.valid.2).mp (D.regular hz)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (u*(u-1)*(u-m)) (show 0<2 by decide)
  have hg : (ι v)^2=(D.y z)^2 := by
    rw [←map_pow,hv,map_mul,map_mul,map_sub,map_sub,map_one,hu,hm,hp]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with he|he
  · exact ⟨u,v,hu,he,hv⟩
  · exact ⟨u,-v,hu,by rw [map_neg,he,neg_neg],by rw [neg_sq,hv]⟩

end Doubling


/-- Points of the original torus killed by a positive integer, before taking
the period quotient.  The graph constructed below uses one fixed embedding
and one common ordinate normalization for this entire group. -/
def grid (L : PeriodPair) : AddSubgroup ℂ where
  carrier := {t | ∃ n : ℕ, 0<n ∧ n • t∈L.lattice}
  zero_mem' := ⟨1,Nat.one_pos,by rw [smul_zero];exact L.lattice.zero_mem⟩
  add_mem' := by
    rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩
    refine ⟨i*j,Nat.mul_pos hi hj,?_⟩
    rw [smul_add,mul_comm i j,mul_smul,mul_comm j i,mul_smul]
    exact L.lattice.add_mem (L.lattice.toAddSubgroup.nsmul_mem hx j)
      (L.lattice.toAddSubgroup.nsmul_mem hy i)
  neg_mem' := by
    rintro x ⟨i,hi,hx⟩
    exact ⟨i,hi,by rw [smul_neg];exact L.lattice.neg_mem hx⟩

namespace Mark
open AstraSelmer

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (D : Mark L a b) (f : K →+* ℂ) {m : K} (hm : f m=lam L a b)

theorem graph (t : grid L) : ∃ Q : Points m, onPoints f hm Q=D.map t := by
  by_cases h : (t:ℂ)∈L.lattice
  · exact ⟨0,D.zero_iff.mpr h |>.symm⟩
  obtain ⟨n,hn,ht⟩ := t.property
  obtain ⟨u,v,hu,hv,he⟩ := Doubling.in_field D f m hm hn h ht
  have h0 : m≠0 := fun e => D.valid.1 (by rw [←hm,e,map_zero])
  have h1 : m≠1 := fun e => D.valid.2 (by rw [←hm,e,map_one])
  refine ⟨.some u v ((smooth h0 h1).mpr he),?_⟩
  rw [onPoints_some]
  change _=D.point t
  rw [D.off h,Affine.Point.some.injEq]
  exact ⟨hu,hv⟩

variable [DecidableEq K]
def table : grid L →+ Points m where
  toFun t := (D.graph f hm t).choose
  map_zero' := by
    apply onPoints_injective f hm
    rw [(D.graph f hm _).choose_spec,onPoints_zero]
    exact map_zero D.map
  map_add' s t := by
    apply onPoints_injective f hm
    rw [(D.graph f hm _).choose_spec,onPoints_add,
      (D.graph f hm _).choose_spec,(D.graph f hm _).choose_spec]
    exact map_add D.map (s:ℂ) (t:ℂ)

theorem square (t : grid L) : onPoints f hm (D.table f hm t)=D.map t :=
  (D.graph f hm t).choose_spec

theorem zero (t : grid L) : D.table f hm t=0 ↔ (t:ℂ)∈L.lattice := by
  rw [←(onPoints_injective f hm).eq_iff,square,onPoints_zero]
  exact D.zero_iff

theorem residue (s t : grid L) : D.table f hm s=D.table f hm t ↔
    (s:ℂ)-(t:ℂ)∈L.lattice := by
  rw [←sub_eq_zero,←map_sub,D.zero]
  rfl

theorem order (t : grid L) (n : ℕ) :
    n • D.table f hm t=0 ↔ n • (t:ℂ)∈L.lattice := by
  rw [←map_nsmul,D.zero]
  rfl

theorem abscissa (t : grid L) (ht : (t:ℂ)∉L.lattice) :
    f ((D.table f hm t).xRep 0)=x L a b t := by
  have h := D.square f hm t
  change _=D.point t at h
  rw [D.off ht] at h
  cases hp : D.table f hm t with
  | zero => exact (ht ((D.zero f hm t).mp hp)).elim
  | some u v hv =>
    rw [hp,onPoints_some,Affine.Point.some.injEq] at h
    exact h.1

end Mark

end DotsCM.Analytic
#print axioms DotsCM.Analytic.addy
#print axioms DotsCM.Analytic.Mark.valid
#print axioms DotsCM.Analytic.Mark.additive
#print axioms DotsCM.Analytic.Mark.kernel
#print axioms DotsCM.Analytic.Mark.congruence
#print axioms DotsCM.Analytic.Mark.torsion

#print axioms DotsCM.Analytic.Doubling.in_field

#print axioms DotsCM.Analytic.Mark.graph
#print axioms DotsCM.Analytic.Mark.square
#print axioms DotsCM.Analytic.Mark.residue
#print axioms DotsCM.Analytic.Mark.order
#print axioms DotsCM.Analytic.Mark.abscissa
