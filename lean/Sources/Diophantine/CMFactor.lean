import DotsCMFrame
import DotsCMNorm

/-! Exact old/isogeny and inert-kernel x-coordinate formulas.
We pair all nonzero elements with their negatives in the same finite
odd-order quotient. No sign, missing rational factor, or unchosen
normalization remains. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section
namespace DotsCM.Norm
open DotsCurve.Center.Receiver.WP DotsCM.Analytic PeriodPair Finset
open scoped Classical

variable {L M : PeriodPair} {a b z : ℂ}
variable {J : Type*} [AddCommGroup J] [Fintype J]

omit [Fintype J] in
private theorem even_product (f g : J → ℂ) (s : Finset J)
    (h : ∀ i ∈ s, -i∈s) (ho : ∀ i ∈ s, -i≠i)
    (hp : ∀ i ∈ s, f i*f (-i)=g i*g (-i)) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rfl
    have he : -i ∈ s.erase i := mem_erase.mpr ⟨ho i hi,h i hi⟩
    let t := (s.erase i).erase (-i)
    have ht : t ⊂ s := ssubset_iff_exists_subset_erase.mpr ⟨i,hi,erase_subset ..⟩
    have hc : ∀ j∈t,-j∈t := by
      intro j hj
      simp only [t,mem_erase] at hj ⊢
      exact ⟨fun hu => hj.2.1 (neg_injective hu),
        fun hu => hj.1 (by rw [←hu,neg_neg]),h j hj.2.2⟩
    have hk := ih t ht hc (fun j hj => ho j (ht.1 hj)) (fun j hj => hp j (ht.1 hj))
    rw [←mul_prod_erase s f hi,←mul_prod_erase s g hi,←mul_prod_erase _ f he,
      ←mul_prod_erase _ g he,←mul_assoc,←mul_assoc,hp i hi,hk]

def factor {K : Type*} [Field K] (m u v : K) := (u*v-m)/(u-v)

def old {K : Type*} [Field K] (m t : K) (v : J → K) :=
  t * (∏ i ∈ univ.erase (0:J),factor m t (v i))

namespace Cover
variable (C : Cover L M J) (H : Mark L a b)
  {N : ℕ} (ho : Odd N) (ht : ∀ i : J, N • i=0)

omit [Fintype J] in
theorem opposite (j : J) : C.rep (-j)+C.rep j∈L.lattice := by
  simpa only [neg_add_cancel,C.zero,sub_zero] using C.add (-j) j

omit [Fintype J] in
theorem distinct {i : J} (hi : i≠0) (hz : z∉M.lattice) :
    ℘[L] z≠℘[L] (C.rep i) := by
  intro hh
  rcases (nequiv L (fun h => hz (C.le h)) (fun h => hi (C.sep i h))).mp hh with h|h
  · exact hz (by simpa only [sub_add_cancel] using M.lattice.add_mem (C.le h) (C.mem i))
  · exact hz (by simpa only [add_sub_cancel_right] using M.lattice.sub_mem (C.le h) (C.mem i))

include H ho ht in
theorem pairing (hz : z∉M.lattice) :
    (∏ i : J, x L a b (z+C.rep i)) =
      old (lam L a b) (x L a b z) (fun j => x L a b (C.rep j)) := by
  have hz' : z∉L.lattice := fun h => hz (C.le h)
  rw [←mul_prod_erase univ (fun i => x L a b (z+C.rep i)) (mem_univ 0),C.zero,add_zero,old]
  refine congrArg (x L a b z * ·) (even_product _ _ _ (fun j hj => by simpa using hj) ?_ ?_)
  · intro i hi he
    have hi' : i≠0 := (mem_erase.mp hi).1
    have h₂ : (2:ℕ) • i=0 := by
      rw [two_smul]
      exact Eq.trans (congrArg (i+·) he.symm) (add_neg_cancel i)
    obtain ⟨k,hk⟩ := ho
    have h₁ := ht i
    rw [hk,add_smul,mul_comm 2 k,mul_smul,h₂,smul_zero,zero_add,one_smul] at h₁
    exact hi' h₁
  · intro i hi
    have hi' : i≠0 := (mem_erase.mp hi).1
    have hiL : C.rep i∉L.lattice := fun h => hi' (C.sep i h)
    have hrep : ℘[L] (C.rep (-i))=℘[L] (C.rep i) :=
      (nequiv L (fun h => (neg_ne_zero.mpr hi') (C.sep _ h)) hiL).mpr (.inr (C.opposite i))
    have shift : x L a b (z+C.rep (-i)) = x L a b (z-C.rep i) := by
      have hp := L.weierstrassP_add_coe (z-C.rep i) ⟨_,C.opposite i⟩
      change ℘[L] (z-C.rep i + (C.rep (-i)+C.rep i))=℘[L] (z-C.rep i) at hp
      rw [show z-C.rep i + (C.rep (-i)+C.rep i)=z+C.rep (-i) by abel] at hp
      unfold x
      rw [hp]
    have he : x L a b (C.rep (-i))=x L a b (C.rep i) := by unfold x;rw [hrep]
    rw [shift,he,←pow_two]
    exact prod_pair L H.ha H.ta H.hd hz' hiL (C.distinct hi' hz)

include H in
theorem nonvanishing (HM : Mark M a b) :
    (∏ i : J,x L a b (b+C.rep i))≠0 := by
  refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
  have ht : b+C.rep j∉L.lattice :=
    fun h => HM.hb (by simpa only [add_sub_cancel_right] using M.lattice.sub_mem (C.le h) (C.mem j))
  apply div_ne_zero _ (sub_ne_zero.mpr H.hd)
  apply sub_ne_zero.mpr
  intro h
  apply HM.hd
  apply (nequiv M HM.hb HM.ha).mpr
  rcases (nequiv L ht H.ha).mp h with he|he
  · left
    convert M.lattice.sub_mem (C.le he) (C.mem j) using 1
    abel
  · right
    convert M.lattice.sub_mem (C.le he) (C.mem j) using 1
    abel

include ho ht H in
theorem image (HM : Mark M a b) (hz : z∉M.lattice) :
    let v := fun j => x L a b (C.rep j)
    old (lam L a b) 1 v ≠ 0 ∧
    x M a b z = old (lam L a b) (x L a b z) v / old (lam L a b) 1 v := by
  have hb : x L a b b = 1 := div_self (sub_ne_zero.mpr H.hd)
  have hbase := C.pairing H ho ht HM.hb
  rw [hb] at hbase
  have hn := C.nonvanishing H HM
  rw [hbase] at hn
  refine ⟨hn,?_⟩
  rw [eq_div_iff hn,mul_comm,←hbase,←C.pairing H ho ht hz]
  exact (C.marked_product a HM.ha HM.hb hz H.hd HM.hd).symm

omit [Fintype J] in
theorem nrep (n : ℕ) (j : J) : n • C.rep j-C.rep (n • j)∈L.lattice := by
  induction n with
  | zero => simp [C.zero]
  | succ n ih =>
    convert L.lattice.add_mem ih (C.add (n • j) j) using 1
    simp only [succ_nsmul]
    abel

def source (hn : 0<N) (h : ∀ j : J, N • j=0) (j : J) : grid L :=
  ⟨C.rep j,N,hn,by simpa only [h j,C.zero,sub_zero] using C.nrep N j⟩

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
variable (f : K →+* ℂ) {m : K} (hm : f m=lam L a b)

def kernel (hn : 0<N) (h : ∀ j : J, N • j=0) : J →+ DotsCurve.Points m where
  toFun j := H.table f hm (C.source hn h j)
  map_zero' := by
    apply (H.zero f hm _).mpr
    change C.rep 0∈L.lattice
    rw [C.zero]
    exact L.lattice.zero_mem
  map_add' i j := by
    rw [←map_add]
    exact ((H.residue f hm _ _).mpr (C.add i j)).symm

omit [Fintype J] in
theorem kernel_injective (hn : 0<N) :
    Function.Injective (C.kernel H f hm hn ht) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro j h
  exact C.sep j ((H.zero f hm (C.source hn ht j)).mp h)

omit [Fintype J] in
theorem kernel_coordinate (hn : 0<N) (j : J) (hj : j≠0) :
    f ((C.kernel H f hm hn ht j).xRep 0) = x L a b (C.rep j) :=
  H.abscissa f hm (C.source hn ht j) (fun h => hj (C.sep j h))

end Cover

variable {K R : Type*} [Field K] [Field R] {m t : K} {v : J → K}

def push (m t : K) (v : J → K) := old m t v / old m 1 v

theorem map_old (f : K →+* R) {v' : J → R}
    (hv : ∀ i : J, i≠0 → f (v i)=v' i) (m t : K) :
    f (old m t v) = old (f m) (f t) v' := by
  rw [old,map_mul,map_prod,old]
  refine congrArg (f t * ·) (prod_congr rfl ?_)
  intro i hi
  rw [factor,map_div₀,map_sub,map_sub,map_mul,hv i (mem_erase.mp hi).1,factor]

theorem map_push (f : K →+* R) {v' : J → R}
    (hv : ∀ i : J, i≠0 → f (v i)=v' i) (m t : K) :
    f (push m t v) = push (f m) (f t) v' := by
  rw [push,map_div₀,map_old f hv,map_old f hv,map_one,push]

theorem permute (π : Equiv.Perm J) (hπ : π 0=0) {v' : J → K}
    (hv : ∀ i : J, i≠0 → v i=v' (π i)) (m t : K) :
    old m t v = old m t v' := by
  refine congrArg (t * ·) ?_
  refine prod_bij (fun i _ => π i) ?_ (fun _ _ _ _ h => π.injective h) ?_ ?_
  · exact fun i hi => mem_erase.mpr
      ⟨fun he => (mem_erase.mp hi).1 (π.injective (he.trans hπ.symm)),mem_univ _⟩
  · intro j hj
    refine ⟨π.symm j,mem_erase.mpr ⟨?_,mem_univ _⟩,π.apply_symm_apply _⟩
    intro h
    apply (mem_erase.mp hj).1
    rw [←π.apply_symm_apply j,h,hπ]
  · intro i hi
    rw [hv _ (mem_erase.mp hi).1]

namespace Cover
variable (C : Cover L M J) (H : Mark L a b)
  {N : ℕ} (ho : Odd N) (ht : ∀ i : J, N • i=0)
  (f : K →+* ℂ) (hm : f m=lam L a b)
  (hv : ∀ i : J, i≠0 → f (v i)=x L a b (C.rep i))

include H ho ht hm hv in
theorem linked (HM : Mark M a b) (hz : z∉M.lattice) (hy : f t=x L a b z) :
    old m 1 v≠0 ∧ f (push m t v) = x M a b z := by
  obtain ⟨h₁,h₂⟩ := C.image H ho ht HM hz
  constructor
  · intro h
    apply h₁
    have he := congrArg f h
    rw [map_zero,map_old f hv,hm,map_one] at he
    exact he
  · rw [map_push f hv,hm,hy]
    exact h₂.symm

include H ho ht hm hv in
theorem linked_mark (HM : Mark M a b) :
    old m 1 v≠0 ∧ f (push m m v) = lam M a b := by
  rw [HM.third_value]
  exact C.linked H ho ht f hm hv HM HM.third.1 (hm.trans H.third_value)

omit [Fintype J] in
theorem swap_x (z : ℂ) (H : Mark L a b) :
    x L b a z=1-x L a b z := by
  have h := sub_ne_zero.mpr H.hd
  have h' := sub_ne_zero.mpr H.hd.symm
  unfold x
  field_simp
  ring

include H ho ht hm hv in
theorem linked_both (HM : Mark M a b) :
    let d := push m m v
    let e := push (1-m) (1-m) (fun j => 1-v j)
    f d = lam M a b ∧ e=1-d := by
  obtain ⟨F⟩ := Mark.exists_of_periods H.hb H.ha H.tb H.ta H.hd.symm
  obtain ⟨FM⟩ := Mark.exists_of_periods HM.hb HM.ha HM.tb HM.ta HM.hd.symm
  have hm' : f (1-m)=lam L b a := by
    rw [map_sub,map_one,hm,H.third_value,F.third_value,add_comm b a,swap_x _ H]
  have hv' (i : J) (hi : i≠0) : f (1-v i)=x L b a (C.rep i) := by
    rw [map_sub,map_one,hv i hi,swap_x _ H]
  have h₁ := (C.linked_mark H ho ht f hm hv HM).2
  have h₂ := (C.linked_mark F ho ht f hm' (v:=fun i => 1-v i) hv' FM).2
  refine ⟨h₁,f.injective ?_⟩
  rw [h₂,map_sub,map_one,h₁,HM.third_value,FM.third_value,add_comm b a,swap_x _ HM]

end Cover
end DotsCM.Norm
#print axioms DotsCM.Norm.Cover.image
#print axioms DotsCM.Norm.Cover.kernel_injective
#print axioms DotsCM.Norm.Cover.kernel_coordinate
#print axioms DotsCM.Norm.map_push
#print axioms DotsCM.Norm.permute
#print axioms DotsCM.Norm.Cover.linked
#print axioms DotsCM.Norm.Cover.linked_both
