import DotsCTNormal
import ReceiverSplitCocycle

/-!
# The integral unramified address operator

At a finite tame address, expansion in a genuine trace-one generator
reduces all equivariant unramified rows to ground-field coefficients.
Both directions preserve the sup norm, even for non-surjective addresses.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le sub_norm_le two_norm)
open AstraSelmer Finset Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {x:L} {h:ℕ}
variable {B:Type*} [AddCommGroup B]



def cluster (g:G) (x:L) (h:ℕ) (c:ℕ→k) : L :=
  ∑j∈range h,atStep g j x*algebraMap k L (c j)

def back (h:ℕ) (c:ℕ→k) (j:ℕ) : k := if j=0 then c (h-1) else c (j-1)

theorem cluster_next (hh:0<h) (hx:atStep g h x=x) (c:ℕ→k) :
    run g (cluster g x h c)=cluster g x h (back h c) := by
  have hn(j:ℕ):run g (atStep g j x)=atStep g (j+1) x :=by
    rw [add_comm,←through,show atStep g 1=run g by rw [atStep,pow_one]]
  have hk(a:k):run g (algebraMap k L a)=algebraMap k L a :=
    Subtype.ext (g.commutes a)
  obtain ⟨h,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hh.ne'
  unfold cluster
  rw [map_sum,sum_range_succ,sum_range_succ' (fun j=>atStep g j x*algebraMap k L (back (h+1) c j))]
  simp only [map_mul,hn,hx,hk,zero_step,back,ite_true,ite_false,Nat.add_sub_cancel,
    Nat.succ_ne_zero]

theorem cluster_exists (hg:cyclo 2 g) (n:ℕ) (hx:Normal g (2^n) x) {y:L}
    (hy:atStep g (2^n) y=y) : ∃c:ℕ→k,y=cluster g x (2^n) c := by
  obtain ⟨a,ha,_⟩:=solve hg n hx hy
  refine ⟨fun i=>if hi:i<2^n then a ⟨i,hi⟩ else 0,?_⟩
  unfold cluster
  rw [←Fin.sum_univ_eq_sum_range]
  simpa only [dite_eq_left (Fin.isLt _)] using ha

theorem cluster_order (g:G) (x:L) (h:ℕ) (c:ℕ→k) (j:ℕ) :
    form g x h (fun i=>toC (algebraMap k L (c i))) j=toC (atStep g j (cluster g x h c)) := by
  have hk(a:k):atStep g j (algebraMap k L a)=algebraMap k L a :=
    Subtype.ext ((g^j).commutes a)
  simp only [form,cluster,map_sum,map_mul,through,hk]

theorem cluster_iff (n:ℕ) (hx:Normal g (2^n) x) (c:ℕ→k) {r:ℝ} (hr:0≤r) :
    ‖toC (cluster g x (2^n) c)‖≤r ↔ ∀j<2^n,‖c j‖≤r := by
  constructor
  · intro hs j hj
    rw [←input_norm]
    exact isometry n hx (fun j=>toC (algebraMap k L (c j))) hr (fun b _=>by rw [cluster_order,preserve];exact hs) j hj
  intro h
  unfold cluster
  refine norm_fin _ _ hr fun j hj=>?_
  rw [map_mul,norm_mul,preserve,hx.unit,one_mul,input_norm]
  exact h j (mem_range.mp hj)

theorem cluster_eq (n:ℕ) (hx:Normal g (2^n) x) {a b:ℕ→k}
    (he:cluster g x (2^n) a=cluster g x (2^n) b) {j:ℕ} (hj:j<2^n) : a j=b j := by
  have e:cluster g x (2^n) (a-b)=0 := by
    simp only [cluster,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  have ee:‖toC (cluster g x (2^n) (a-b))‖≤0:=by rw [e,map_zero,norm_zero]
  have e':= (cluster_iff n hx _ le_rfl).mp ee _ hj
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (show ‖a j-b j‖≤0 from e'))

def weave (g:G) (x:L) (h:ℕ) (d:B) (c:B→k) (i:B) : L :=
  cluster g x h (fun j=>c (i-j•d))

theorem weave_next (hh:0<h) (hx:atStep g h x=x) {d:B} (hd:h•d=0) (c:B→k) (i:B) :
    run g (weave g x h d c i)=weave g x h d c (i+d) := by
  unfold weave
  rw [cluster_next hh hx]
  congr 1
  funext j
  cases j with
  | zero =>
    have h₁:(h-1)•d+d=0 :=by rw [←succ_nsmul,Nat.sub_add_cancel hh,hd]
    have h₂:(h-1)•d= -d:=eq_neg_of_add_eq_zero_left h₁
    simp [back,h₂]
  | succ j =>
    simp only [back,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,succ_nsmul]
    rw [show i+d-(j•d+d)=i-j•d by abel]

theorem weave_law (hg:cyclo 2 g) (hh:0<h) (hx:atStep g h x=x)
    (t:G→*Multiplicative B) (ht:IsLocallyConstant t) (hi:∀σ∈inertia,t σ=1)
    (hd:h•(t g).toAdd=0) (c:B→k) :
    ∀σ:G,∀i,run σ (weave g x h (t g).toAdd c i)=weave g x h (t g).toAdd c (i+(t σ).toAdd) :=
  propagate hg t ht hi _ (weave_next hh hx hd c)

theorem represent (hg:cyclo 2 g) (n:ℕ) (hx:Normal g (2^n) x) {d:B} (hd:(2:ℕ)^n•d=0)
    (X:B→L) (hf:∀i,run g (X i)=X (i+d)) :
    ∃! c:B→k, X=weave g x (2^n) d c := by
  have h (i:B):atStep g (2^n) (X i)=X i :=by rw [orbit_step hf,hd,add_zero]
  choose a ha using fun i=>cluster_exists hg n hx (h i)
  have he (i:B) (j:ℕ) (hj:j<2^n) : a i j=a (i-j•d) 0 := by
    induction j generalizing i with
    | zero => simp
    | succ j ih =>
      have hE:cluster g x (2^n) (a i)=cluster g x (2^n) (back (2^n) (a (i-d))) := by
        rw [←ha,←cluster_next (by positivity) hx.fixed,←ha,hf,sub_add_cancel]
      have ee:=cluster_eq n hx hE hj
      simp only [back,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ee
      rw [ee,ih _ (by omega),succ_nsmul,show i-d-j•d=i-(j•d+d) by abel]
  refine ⟨fun i=>a i 0,?_,?_⟩
  · funext i
    rw [ha,weave]
    unfold cluster
    exact sum_congr rfl fun j hj=>by rw [he i j (mem_range.mp hj)]
  intro c hc
  funext i
  have hE:cluster g x (2^n) (fun j=>c (i-j•d))=cluster g x (2^n) (a i) :=
    (congrFun hc.symm i).trans (ha i)
  simpa using cluster_eq n hx hE (j:=0) (by positivity)

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.cluster_next
#print axioms DotsCT.LocalTwo.Unram.Generator.cluster_iff
#print axioms DotsCT.LocalTwo.Unram.Generator.cluster_eq
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_law
#print axioms DotsCT.LocalTwo.Unram.Generator.represent
end

/-!
# Compatibility with true label quotients

The same generator tower works at all dyadic tame conductors.  Pushing
a coefficient row through any additive map is literally the geometric
pile operation. No surjectivity and no division by an index.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace DotsCT.LocalTwo.Unram.Generator
open DotsCurve.Center.Receiver
open CM.Tate (add_norm_le sub_norm_le two_norm)
open AstraSelmer Finset Filter
open scoped Classical Topology
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
variable {g:G} {x:L} {h:ℕ}
open CM.AxisPair
variable {B D:Type} [AddCommGroup B] [AddCommGroup D]


theorem weave_lower (g:G) (y:L) {d:B} (hd:h•d=0) (c:B→k) :
    weave g y (h+h) d c=weave g (y+atStep g h y) h d c := by
  funext i
  unfold weave cluster
  rw [sum_range_add]
  simp only [map_add,through,add_mul,sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _=>?_
  rw [add_smul,hd,zero_add,add_comm j h]

def Compatible (g:G) (v:ℕ→L) : Prop :=
  v 0=1 ∧ ∀n,Normal g (2^n) (v n) ∧
    v (n+1)+atStep g (2^n) (v (n+1))=v n

theorem weave_tower {v:ℕ→L} (hv:Compatible g v) {b n:ℕ} (hn:b≤n)
    {d:B} (hd:(2:ℕ)^b•d=0) (c:B→k) :
    weave g (v n) (2^n) d c=weave g (v b) (2^b) d c := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hh:(2:ℕ)^n•d=0:=by
      rw [←Nat.sub_add_cancel hn,pow_add,mul_smul,hd,smul_zero]
    rw [pow_succ,Nat.mul_two,weave_lower g _ hh,(hv.2 n).2,ih]

variable [Fintype B]
theorem weave_pile (π:B→+D) (d:B) (c:B→k) :
    Integral.pile π (weave g x h d c)=weave g x h (π d) (Integral.pile π c) := by
  funext j
  unfold weave cluster Integral.pile
  simp only [map_sum,mul_sum,apply_ite (algebraMap k L),map_zero,mul_ite,mul_zero]
  have hdist (i:B) :
      (if π i=j then ∑v∈range h,atStep g v x*algebraMap k L (c (i-v•d)) else 0)=
      ∑v∈range h,if π i=j then atStep g v x*algebraMap k L (c (i-v•d)) else 0 := by
    by_cases he:π i=j <;> simp [he]
  simp only [hdist]
  rw [sum_comm]
  refine sum_congr rfl fun v _=>?_
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight (v•d))]
  refine sum_congr rfl fun i _=>?_
  simp only [Equiv.coe_addRight,add_sub_cancel_right,map_add,map_nsmul,eq_sub_iff_add_eq]

theorem pile_down {v:ℕ→L} (hv:Compatible g v) {b n:ℕ} (hn:b≤n)
    (π:B→+D) (d:B) (hd:(2:ℕ)^b•(π d)=0) (c:B→k) :
    Integral.pile π (weave g (v n) (2^n) d c)=weave g (v b) (2^b) (π d) (Integral.pile π c) := by
  rw [weave_pile,weave_tower hv hn hd]

theorem weave_total {v:ℕ→L} (hv:Compatible g v) (n:ℕ) (d:B) (c:B→k) :
    (∑i,weave g (v n) (2^n) d c i)=algebraMap k L (∑i,c i) := by
  have ho:=congrFun (pile_down hv (Nat.zero_le n) (0:B→+B) d (by simp) c) 0
  simpa [weave,cluster,hv.1,Integral.pile,zero_step] using ho

end DotsCT.LocalTwo.Unram.Generator
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_lower
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_tower
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_pile
#print axioms DotsCT.LocalTwo.Unram.Generator.pile_down
#print axioms DotsCT.LocalTwo.Unram.Generator.weave_total
end