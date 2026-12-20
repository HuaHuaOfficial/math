import ReciprocalSums.LocalOperators.Beam
import ReciprocalSums.DescentCohomology.CTBoard

/-!
# The honest binary T-axis on the strict cochain window
The number n is a length: positions 0 through n−1. The action is
the actual truncated binomial action, not the elementary abelian
quotient detected by the linear character alone.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Horizontal
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.OnePlace ReciprocalSums.DescentCohomology.Block ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Repair
open ReciprocalSums.EllipticCurves.Tower Filter
open scoped Classical Topology

variable {K:Type} [Field K] {h n b c:ℕ}
    {W:Window (Γ K)} {ξ:Γ K→*Digit h}

def spanAt (n:ℕ) : AddSubgroup (ℕ→ZMod 2) where
  carrier:={v | ∀ i, n ≤ i → v i = 0}
  zero_mem':=fun _ _=>rfl
  add_mem':=by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  neg_mem':=by
    intro x hx i hi
    rw [Pi.neg_apply,hx i hi,neg_zero]

abbrev Axis (n:ℕ):=↥(spanAt n)

def pos (i:ℕ) : Axis n→+ZMod 2 where
  toFun x:=x.val i
  map_zero':=rfl
  map_add' _ _:=rfl

def advance : Module.End ℤ (Axis n):=AddMonoidHom.toIntLinearMap {
  toFun x:=⟨fun i=>x.val (i+1),fun i hi=>x.property _ (by omega)⟩
  map_zero':=rfl
  map_add' _ _:=rfl}

theorem iterate (x:Axis n) (r i:ℕ) :
    pos i ((advance^r) x)=x.val (i+r):=by
  induction r generalizing i with
  | zero=>rfl
  | succ r ih=>
    rw [pow_succ',mul_apply_eq_comp]
    change pos (i+1) ((advance^r) x)=_
    rw [ih,show i+1+r=i+(r+1) by omega]

theorem nil (x:Axis n) (hc:n≤c) : (advance^c) x=0:=by
  apply Subtype.ext
  funext i
  exact (iterate x c i).trans (x.property _ (by omega))

theorem killed (x:Axis n) : (2:ℕ)^1 • x=0:=by
  apply Subtype.ext
  funext i
  change (2:ℕ)^1 • x.val i=0
  rw [pow_one,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

def roll (ξ:Γ K→*Digit h) (hn:1+n≤h) : Action (Γ K) (Axis n) where
  toFun g:=(1+advance)^ReciprocalSums.DescentCohomology.Artin.project ξ g
  map_one':=by rw [ReciprocalSums.DescentCohomology.Artin.project,map_one,show (1:Digit h).toAdd.val=0 from ZMod.val_zero,pow_zero]
  map_mul' g s:=by
    rw [←pow_add]
    exact LinearMap.ext fun x=>clock_mod advance x hn (killed x) (nil x le_rfl) (project_mul ξ g s)

theorem roll_apply (hn:1+n≤h) (g:Γ K) (x:Axis n) (i:ℕ) (hb:n≤b+1) :
    (roll ξ hn g x).val i=
      ∑j∈Finset.range (b+1),(ReciprocalSums.DescentCohomology.Artin.project ξ g).choose j • x.val (i+j):=by
  change pos i (((1+advance)^ReciprocalSums.DescentCohomology.Artin.project ξ g) x)=_
  rw [clip advance x (nil x hb),map_sum]
  exact Finset.sum_congr rfl fun j _=>by rw [map_nsmul,iterate]

theorem admitted (ho:∀g∈W.outside,ξ g=1) (hc:Loc ξ) (hn:1+n≤h) :
    Admits W (roll ξ hn):=by
  constructor
  · intro g hg
    change (1+(advance:Module.End ℤ (Axis n)))^ReciprocalSums.DescentCohomology.Artin.project ξ g=1
    rw [ReciprocalSums.DescentCohomology.Artin.project,ho g hg,show (1:Digit h).toAdd.val=0 from ZMod.val_zero,pow_zero]
  intro x g
  filter_upwards [hc g] with f hf
  change ((1+advance)^(ξ f).toAdd.val) x=((1+advance)^(ξ g).toAdd.val) x
  rw [hf]

def grow (hb:n≤b) : Axis n→+Axis b where
  toFun x:=⟨x.val,fun i hi=>x.property i (by omega)⟩
  map_zero':=rfl
  map_add' _ _:=rfl

theorem grow_inj (hb:n≤b) : Function.Injective (grow hb):=by
  intro x y h
  exact Subtype.ext (congrArg (fun x:Axis b=>x.val) h)

theorem grow_roll (hb:n≤b) (hn:1+n≤h) (hl:1+b≤h) (g:Γ K) (x:Axis n) :
    grow hb (roll ξ hn g x)=roll ξ hl g (grow hb x):=by
  apply Subtype.ext
  funext i
  exact (roll_apply (ξ:=ξ) hn g x i (show n≤b+1 by omega)).trans
    (roll_apply (ξ:=ξ) hl g (grow hb x) i (Nat.le_succ b)).symm

def single (ξ:Γ K→*Digit h) (hl:1+(n+1)≤h) :
    Short (roll ξ (by omega:1+n≤h)) (roll ξ hl) (binary K) where
  i:=grow (Nat.le_succ n)
  p:=pos n
  inj:=grow_inj _
  sur:=fun a=>⟨⟨fun i=>if i=n then a else 0,
    fun i hi=>ite_eq_right (by omega:¬i=n)⟩,ite_eq_left rfl⟩
  ker:=by
    intro x
    constructor
    · intro hx
      refine ⟨⟨x.val,?_⟩,rfl⟩
      intro i hi
      rcases hi.eq_or_lt with he|he
      · subst i;exact hx
      exact x.property _ he
    rintro ⟨y,rfl⟩
    exact y.property n le_rfl
  left:=grow_roll (ξ:=ξ) _ _ _
  right:=by
    intro g x
    change (roll ξ hl g x).val n=x.val n
    rw [roll_apply hl g x n (le_refl (n+1)),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)),
      Nat.choose_zero_right,one_smul]
    all_goals first | rfl | exact fun j _ hj=>by rw [x.property (n+j) (by omega),smul_zero]

theorem axis_euler (h0:Euler W (binary K)) (ho:∀g∈W.outside,ξ g=1)
    (hc:Loc ξ) (hn:1+n≤h) : Euler W (roll ξ hn):=by
  induction n with
  | zero=>
    let _ : Subsingleton (Axis 0):=⟨fun x y=>Subtype.ext (funext fun i=>
      (x.property i (Nat.zero_le i)).trans (y.property i (Nat.zero_le i)).symm)⟩
    refine ⟨inferInstance,⟨⟨fun _=>default,?_⟩⟩⟩
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ _
    have hh:x=y:=Subsingleton.elim _ _
    subst y
    rfl
  | succ n ih=>
    exact (single ξ hn).euler (admitted ho hc hn) (ih (by omega)) h0

end ReciprocalSums.DescentCohomology.Horizontal
end
