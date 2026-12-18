import DotsCTOrdLift
import DotsCTClock
import DotsCTCurb

/-!
A window of n coefficients of a true finite address-table.  All
reindexings use the period only on the actual 2^e-torsion subgroup.
The roots defining a Kummer representative need not be torsion.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace DotsCT.Bank.FiniteRow
open DotsCurve AstraSelmer Finset Artin
open scoped Classical

variable {A M:Type} [AddCommGroup A] [AddCommGroup M] {h n e:ℕ}
abbrev Index (h:ℕ) := ZMod (2^h)

private lemma sum_at {ι:Type} (s:Finset ι) (f:ι→ℕ→A) (j:ℕ) :
    (∑i∈s,f i) j=∑i∈s,f i j:=by
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>rw [sum_insert hi,sum_insert hi,Pi.add_apply,ih]

def shift (A:Type) [AddCommGroup A] : Module.End ℤ (ℕ→A) where
  toFun x j:=x (j+1)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem shifted (x:ℕ→A) (l j:ℕ) : ((shift A)^l) x j=x (j+l):=by
  induction l generalizing j with
  | zero =>rfl
  | succ l ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change ((shift A)^l) x (j+1)=_
    rw [ih,show j+1+l=j+(l+1) by omega]

def tip (n:ℕ) : A→+(ℕ→A) where
  toFun x j:=if j+1=n then x else 0
  map_zero':=by funext;simp
  map_add' x y:=by funext j;simp only [Pi.add_apply];split <;> simp

theorem tip_apply (n j:ℕ) (x:A) : tip n x j=if j+1=n then x else 0:=rfl

theorem tip_kill (n:ℕ) (x:A) : ((shift A)^n) (tip n x)=0:=by
  funext j
  rw [shifted,tip_apply,if_neg (by omega)]
  rfl

theorem tip_next (n:ℕ) (x:A) : shift A (tip (n+1) x)=tip n x:=by
  funext j
  change tip (n+1) x (j+1)=_
  simp only [tip_apply,Nat.succ.injEq]

def atom (n r:ℕ) : A→+(ℕ→A):=
  (((1+shift A)^r).toAddMonoidHom).comp (tip n)

theorem atom_apply (n r:ℕ) (x:A) :
    atom n r x=((1+shift A)^r) (tip n x):=rfl

theorem atom_at (n r j:ℕ) (x:A) :
    atom n r x j=if j<n then r.choose (n-1-j) • x else 0:=by
  cases n with
  | zero =>
    have h:tip 0 x=0:=by funext i;simp [tip_apply]
    rw [atom_apply,h,map_zero,if_neg (Nat.not_lt_zero _)]
    rfl
  | succ n =>
    rw [atom_apply,clip _ _ (tip_kill _ _) _,sum_at]
    split
    next h =>
      rw [sum_eq_single_of_mem (n+1-1-j) (mem_range.mpr (by omega))]
      · rw [Pi.smul_apply,shifted,tip_apply,if_pos (by omega)]
      intro l _ hl
      rw [Pi.smul_apply,shifted,tip_apply,if_neg (by omega),smul_zero]
    next h =>
      apply sum_eq_zero
      intro l _
      rw [Pi.smul_apply,shifted,tip_apply,if_neg (by omega),smul_zero]

theorem atom_advance (n r:ℕ) (x:A) :
    shift A (atom (n+1) r x)=atom n r x:=by
  rw [atom_apply,←mul_apply_eq_comp,(((Commute.one_right (shift A)).add_right
    (Commute.refl _)).pow_right r).eq,mul_apply_eq_comp,tip_next,atom_apply]

theorem atom_reindex {x:A} (hh:e+n≤h) (hx:(2:ℕ)^e • x=0)
    (i:Index h) (b:ℕ) :
    atom n (i+b).val x=((1+shift A)^b) (atom n i.val x):=by
  rw [atom_apply,atom_apply,←mul_apply_eq_comp,←pow_add]
  apply clock_mod _ _ hh (by rw [←map_nsmul,hx,map_zero]) (tip_kill n x)
  rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,Nat.cast_add,
    ZMod.natCast_zmod_val,add_comm]

def read (n:ℕ) : (Index h→A)→+(ℕ→A) where
  toFun v:=∑i:Index h,atom n i.val (v i)
  map_zero':=by simp
  map_add' v w:=by simp only [Pi.add_apply,map_add,sum_add_distrib]

theorem read_at (n j:ℕ) (v:Index h→A) :
    read n v j=if j<n then ∑i:Index h,i.val.choose (n-1-j) • v i else 0:=by
  change (∑i:Index h,atom n i.val (v i)) j=_
  rw [sum_at]
  simp only [atom_at]
  split <;> simp_all only [↓reduceIte,sum_const_zero]

theorem read_top (n:ℕ) (v:Index h→A) :
    read (n+1) v n=∑i,v i:=by
  simp [read_at]

theorem read_limit (v:Index h→A) {j:ℕ} (hj:n≤j) : read n v j=0:=by
  rw [read_at,if_neg (not_lt.mpr hj)]

theorem read_map (n:ℕ) (f:A→+M) (v:Index h→A) :
    read n (f ∘ v)=f ∘ read n v:=by
  funext j
  rw [Function.comp_apply,read_at,read_at]
  split
  · simp only [Function.comp_apply,map_sum,map_nsmul]
  rw [map_zero]

theorem read_trunc (n b:ℕ) (v:Index h→A) (j:ℕ) :
    read (n+b) v (j+b)=read n v j:=by
  rw [read_at,read_at,show n+b-1-(j+b)=n-1-j by omega]
  simp only [Nat.add_lt_add_iff_right]

def pull (a:Index h) : (Index h→A)→+(Index h→A) where
  toFun v i:=v (i-a)
  map_zero':=rfl
  map_add' _ _:=rfl

theorem read_pull (hh:e+n≤h) {v:Index h→A} (hv:∀i,(2:ℕ)^e • v i=0) (b:ℕ) :
    read n (pull (b:Index h) v)=((1+shift A)^b) (read n v):=by
  change ∑i:Index h,atom n i.val (v (i-b)) =
    ((1+shift A)^b) (∑i:Index h,atom n i.val (v i))
  rw [←Equiv.sum_comp (Equiv.addRight (b:Index h)),map_sum]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_sub_cancel_right,atom_reindex hh (hv i)]

def diff (v:Index h→A) : Index h→A:=pull 1 v-v

theorem read_diff (hh:e+(n+1)≤h) {v:Index h→A} (hv:∀i,(2:ℕ)^e • v i=0) :
    read (n+1) (diff v)=read n v:=by
  unfold diff
  rw [map_sub,←Nat.cast_one (R:=Index h),read_pull hh hv,pow_one]
  change read (n+1) v+shift A (read (n+1) v)-read (n+1) v=_
  rw [add_sub_cancel_left]
  change shift A (∑i:Index h,atom (n+1) i.val (v i))=∑i:Index h,atom n i.val (v i)
  rw [map_sum]
  exact sum_congr rfl (fun _ _=>atom_advance _ _ _)

theorem read_lift (n:ℕ) (hh:e+n≤h) (x:ℕ→A)
    (hx:∀j,n≤j→x j=0) (ha:∀j,(2:ℕ)^e • x j=0) :
    ∃v:Index h→A,(∀i,(2:ℕ)^e • v i=0) ∧ read n v=x:=by
  induction n generalizing x with
  | zero => exact ⟨0,fun _=>smul_zero _,by rw [map_zero];funext j;exact (hx j (Nat.zero_le _)).symm⟩
  | succ n ih =>
    let v:Index h→A:=fun i=>if i=0 then x n else 0
    have hv:∀i,(2:ℕ)^e • v i=0:=by intro i;unfold v;split;exact ha n;exact smul_zero _
    have hk:(2:ℕ)^e • read (n+1) v=0:=by
      rw [←map_nsmul,show (2:ℕ)^e • v=0 from funext hv,map_zero]
    let y:=x-read (n+1) v
    have hy:∀j,n≤j→y j=0:=by
      intro j hj
      change x j-read (n+1) v j=0
      rcases hj.eq_or_lt with rfl|h
      · rw [read_top]
        simp [v]
      rw [hx _ h,read_limit _ h,sub_self]
    have hy':∀j,(2:ℕ)^e • y j=0:=by
      intro j
      change ((2:ℕ)^e • (x-read (n+1) v)) j=0
      rw [smul_sub,hk,sub_zero]
      exact ha j
    obtain ⟨w,hw,hw'⟩:=ih (by omega) y hy hy'
    refine ⟨diff w+v,?_,?_⟩
    · intro i
      change (2:ℕ)^e • ((w (i-1)-w i)+v i)=0
      rw [smul_add,smul_sub,hw,hw,hv,sub_zero,add_zero]
    rw [map_add,read_diff hh hw,hw',sub_add_cancel]

section
variable {K:Type} [Field K] {m:K} {t:Γ K→ℕ}

def charge (m:K) (t:Γ K→ℕ) (h:ℕ) (σ:Γ K) :
    (Index h→Geom m)→+(Index h→Geom m) where
  toFun d i:=act m σ (d (i-t σ))-d i
  map_zero':=by funext;simp
  map_add' x y:=by funext i;simp only [Pi.add_apply,act_add,add_sub_add_comm]

def paint (m:K) (t:Γ K→ℕ) (h n:ℕ) : (Index h→Geom m)→+Row m where
  toFun d σ:=read n (charge m t h σ d)
  map_zero':=by funext;simp
  map_add' x y:=by funext σ;simp only [map_add] <;> rfl

theorem change_clock (t:Γ K→ℕ) (n:ℕ) (σ:Γ K) {v:ℕ→Geom m}
    (hv:∀j,n≤j→v j=0) :
    ((1+shift (Geom m))^(t σ)) (actHom m σ ∘ v)=skew m t n σ v:=by
  have hk:((shift (Geom m))^n) (actHom m σ ∘ v)=0:=by
    funext j
    rw [shifted,Function.comp_apply,hv _ (by omega),map_zero]
    rfl
  cases n with
  | zero =>
    have hv':v=0:=funext fun i=>hv i (by omega)
    rw [hv',map_zero,show actHom m σ ∘ (0:ℕ→Geom m)=0 from funext (fun _=>map_zero _),map_zero]
  | succ n =>
    rw [clip _ _ hk _]
    funext j
    rw [sum_at,skew_apply]
    simp only [Pi.smul_apply,shifted,Function.comp_apply] <;> rfl

theorem paint_wall (hh:e+n≤h) {d:Index h→Geom m}
    (hd:∀i,(2:ℕ)^e • d i=0) :
    paint m t h n d=edge m t n (read n d):=by
  funext σ
  have ha:∀i,(2:ℕ)^e • (actHom m σ ∘ d) i=0:=by
    intro i
    rw [Function.comp_apply,←map_nsmul,hd,map_zero]
  change read n (pull (t σ:Index h) (actHom m σ ∘ d)-d)=_
  rw [map_sub,read_pull hh ha,read_map,
    change_clock t n σ (fun _ hj=>read_limit d hj)]
  rfl

theorem lift_wall (hh:e+n≤h) {y:Row m} (hy:y∈Walls m t n e) :
    ∃d:Index h→Geom m,(∀i,(2:ℕ)^e • d i=0) ∧ paint m t h n d=y:=by
  obtain ⟨x,hx,ha,rfl⟩:=hy
  obtain ⟨d,hd,he⟩:=read_lift n hh x hx ha
  exact ⟨d,hd,by rw [paint_wall hh hd,he]⟩

theorem charge_diff (t:Γ K→ℕ) (σ:Γ K) (d:Index h→Geom m) :
    charge m t h σ (diff d)=diff (charge m t h σ d):=by
  funext i
  change act m σ (d (i-t σ-1)-d (i-t σ))-(d (i-1)-d i)=
    (act m σ (d (i-1-t σ))-d (i-1))-(act m σ (d (i-t σ))-d i)
  rw [sub_right_comm i (t σ:Index h) 1,act_sub]
  abel

theorem paint_diff (hh:e+(n+1)≤h) {d:Index h→Geom m}
    (hd:∀σ i,(2:ℕ)^e • charge m t h σ d i=0) :
    paint m t h (n+1) (diff d)=paint m t h n d:=by
  funext σ
  change read (n+1) (charge m t h σ (diff d))=read n (charge m t h σ d)
  rw [charge_diff,read_diff hh (hd σ)]

theorem paint_shift (t:Γ K→ℕ) (n b:ℕ) (d:Index h→Geom m) :
    move m b (paint m t h (n+b) d)=paint m t h n d:=by
  funext σ j
  exact read_trunc n b (charge m t h σ d) j

theorem paint_top (t:Γ K→ℕ) (n:ℕ) (d:Index h→Geom m) (σ:Γ K) :
    paint m t h (n+1) d σ n=act m σ (∑i,d i)-∑i,d i:=by
  change read (n+1) (charge m t h σ d) n=_
  rw [read_top]
  change ∑i:Index h,(actHom m σ (d (i-t σ))-d i)=actHom m σ _-_
  rw [sum_sub_distrib,map_sum]
  exact congrArg (·-∑i,d i)
    ((Equiv.subRight (t σ:Index h)).sum_comp (fun i=>actHom m σ (d i)))

end
#print axioms atom_at
#print axioms read_at
#print axioms read_pull
#print axioms read_diff
#print axioms read_lift
#print axioms lift_wall
#print axioms paint_diff
#print axioms paint_shift
#print axioms paint_top
end DotsCT.Bank.FiniteRow
end

/-! The ordinary local window is the actual projected Kummer
subgroup, using one address height h and one torsion precision e.
No triviality of the Frobenius translation is used. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace DotsCT.Bank
open DotsCurve DotsCurve.Center.Receiver Tube AstraSelmer
open LocalTwo LocalTwo.Unram LocalTwo.Unram.Generator
open FiniteRow Finset
open scoped Classical
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]

variable {m ε:ℚ} {K h n e b:ℕ} {t:G→ℕ}

def paid (m:ℚ) (t:G→ℕ) (h e:ℕ) : AddSubgroup (Index h→Geom (m:k)) where
  carrier:={d| (∀σ i,(2:ℕ)^e • FiniteRow.charge (m:k) t h σ d i=0) ∧
    ∀{K:ℕ} {ε:ℚ},Sample K ε m→∀i,thin m ((2:ℕ)^e • d i)}
  zero_mem':=by
    constructor
    · intro σ i
      rw [map_zero,Pi.zero_apply,smul_zero]
    intro _ _ _ i
    rw [Pi.zero_apply,smul_zero]
    unfold thin
    rw [map_zero]
    exact Tube.zero_in (by norm_num)
  add_mem':=by
    rintro u v ⟨hu,hp⟩ ⟨hv,hq⟩
    constructor
    · intro σ i
      rw [map_add,Pi.add_apply,smul_add,hu,hv,add_zero]
    intro K ε s i
    unfold thin
    rw [Pi.add_apply,smul_add,map_add]
    exact (Tube.sum (Tube.sample_bound s) (by norm_num) (hp s i) (hq s i)).1
  neg_mem':=by
    rintro u ⟨hu,hp⟩
    constructor
    · intro σ i
      rw [map_neg,Pi.neg_apply,smul_neg,hu,neg_zero]
    intro K ε s i
    unfold thin
    rw [Pi.neg_apply,smul_neg,map_neg]
    exact Tube.neg (by norm_num) (hp s i)

def Native (m:ℚ) (t:G→ℕ) (h n e:ℕ) : AddSubgroup (Row (m:k)):=
  (paid m t h e).map (paint (m:k) t h n)

theorem Native.tail {y:Row (m:k)} (hy:y∈Native m t h n e) : y∈lane (m:k) n:=by
  obtain ⟨d,_,rfl⟩:=hy
  exact fun σ j hj=>read_limit (FiniteRow.charge (m:k) t h σ d) hj

theorem Native.kill {y:Row (m:k)} (hy:y∈Native m t h n e) : (2:ℕ)^e • y=0:=by
  obtain ⟨d,hd,rfl⟩:=hy
  funext σ
  change (2:ℕ)^e • read n (FiniteRow.charge (m:k) t h σ d)=0
  have H:(2:ℕ)^e • FiniteRow.charge (m:k) t h σ d=0:=funext (hd.1 σ)
  rw [←map_nsmul,H,map_zero]

theorem Native.wall (m:ℚ) (t:G→ℕ) (hh:e+n≤h) :
    Walls (m:k) t n e≤Native m t h n e:=by
  intro y hy
  obtain ⟨d,hd,he⟩:=lift_wall hh hy
  refine ⟨d,⟨?_,?_⟩,he⟩
  · intro σ i
    rw [←Pi.smul_apply,←map_nsmul,show (2:ℕ)^e • d=0 from funext hd,map_zero]
    rfl
  intro K ε s i
  rw [hd]
  unfold thin
  rw [map_zero]
  exact Tube.zero_in (by norm_num)

theorem Native.rise (m:ℚ) (t:G→ℕ) (hh:e+(n+1)≤h) :
    Native m t h n e≤Native m t h (n+1) e:=by
  rintro _ ⟨d,hd,rfl⟩
  refine ⟨FiniteRow.diff d,⟨?_,?_⟩,paint_diff hh hd.1⟩
  · intro σ i
    rw [charge_diff]
    let v:=FiniteRow.charge (m:k) t h σ d
    change (2:ℕ)^e • (v (i-1)-v i)=0
    rw [smul_sub,show (2:ℕ)^e • v (i-1)=0 from hd.1 σ _,show (2:ℕ)^e • v i=0 from hd.1 σ _,sub_zero]
  intro K ε s i
  change thin m ((2:ℕ)^e • (d (i-1)-d i))
  unfold thin
  rw [smul_sub,map_sub]
  exact diff_small s (hd.2 s _) (hd.2 s _)

theorem Native.mono (m:ℚ) (t:G→ℕ) (hj:n≤b) (hh:e+b≤h) :
    Native m t h n e≤Native m t h b e:=by
  induction b, hj using Nat.le_induction with
  | base =>exact le_rfl
  | succ b hj ih =>exact (ih (by omega)).trans (Native.rise m t hh)

theorem Native.shift {y:Row (m:k)} (hy:y∈Native m t h (n+b) e) :
    move (m:k) b y∈Native m t h n e:=by
  obtain ⟨d,hd,rfl⟩:=hy
  exact ⟨d,hd,(paint_shift t n b d).symm⟩

theorem Native.step {y:Row (m:k)} (hy:y∈Native m t h n e) (hh:e+n≤h) (b:ℕ) :
    move (m:k) b y∈Native m t h n e:=by
  by_cases hb:b≤n
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le' hb
    exact Native.mono m t (show a≤a+b by omega) hh (Native.shift hy)
  rw [show move (m:k) b y=0 from funext fun σ=>funext fun j=>Native.tail hy σ _ (by omega)]
  exact AddSubgroup.zero_mem _

#print axioms Native.wall
#print axioms Native.rise
#print axioms Native.mono
#print axioms Native.shift
#print axioms Native.step
end DotsCT.Bank
