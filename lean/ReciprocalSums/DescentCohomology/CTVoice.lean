import ReciprocalSums.LocalOperators.Loss

/-!
# Centre of the actual finite strict group

After the exact size statement, the dual probes on the strict group
are freely prescribable. Killing all positive T probes realizes every
central vector, and the U action is precisely the reversed sign of
the doubly constant part of the very same relation matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Centre
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Scarcity
open PowerSeries Matrix
open scoped Classical

variable {a b n:ℕ} {J M:Type} [AddCommGroup M] [Fintype J]
local notation "O" => ℤ_[2]

def voice (a:ℕ) : ZMod (2^a) →+ Dual.Circle where
  toFun x:=x.val • pulse a
  map_zero' := by simp
  map_add' x y:=by
    rw [ZMod.val_add,←add_nsmul]
    simpa only [order_pulse] using mod_addOrderOf_nsmul (pulse a) (x.val+y.val)

theorem faithful (a:ℕ) : Function.Injective (voice a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  have hd:=addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    (show x.val • pulse a=0 from h)
  rw [order_pulse] at hd
  exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hd x.val_lt)

def note (a:ℕ) : O →+ Dual.Circle := (voice a).comp (PadicInt.toZModPow a).toAddMonoidHom

theorem note_eq (x y:O) : note a x=note a y ↔
    PadicInt.toZModPow a x=PadicInt.toZModPow a y := (faithful a).eq_iff

theorem prescribe (A:Module.End ℤ M) (l:J→Dual.Char M)
    (h2:∀x:M,(2:ℕ)^a • x=0)
    (hi:Function.Injective (probes A l b))
    (hc:Nat.card M=(2^a)^(Fintype.card J*b))
    (v:J×Fin b→O) :
    ∃x:M,∀q,probes A l b x q=note a (v q) := by
  have ht (x:M) (q:J×Fin b):(2:ℕ)^a • probes A l b x q=0 := by
    rw [←Pi.smul_apply,←map_nsmul,h2,map_zero]
    rfl
  choose d hd using fun x q=>packed _ (ht x q)
  have hι:Function.Injective d:=by
    intro x y he
    apply hi
    funext q
    rw [←hd x q,←hd y q,he]
  let : Fintype M:=Fintype.ofInjective d hι
  have hs:Function.Surjective d:=by
    apply ((Fintype.bijective_iff_injective_and_card d).mpr ?_).2
    refine ⟨hι,?_⟩
    simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin] using hc
  obtain ⟨x,hx⟩:=hs (fun q=>⟨(PadicInt.toZModPow a (v q)).val,(PadicInt.toZModPow a (v q)).val_lt⟩)
  exact ⟨x,fun q=>by rw [←hd,hx];rfl⟩

variable {K:Type} [Field K] {m D:K} {s w:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}

def Realizes (l:J→Dual.Char (Cell m D s w I F a b n)) (x:(Cell m D s w I F a b n)) (v:J→O) : Prop :=
  (Artin.T (K:=K)) x=0 ∧ ∀j,l j x=note a (v j)

variable {l:J→Dual.Char (Cell m D s w I F a b n)} {x y:(Cell m D s w I F a b n)} {v u:J→O}

theorem realize_vector (hi:Function.Injective (probes (Artin.T (K:=K)) l (b+1)))
    (hc:Nat.card (Cell m D s w I F a b n)=(2^a)^(Fintype.card J*(b+1))) (v:J→O) :
    ∃x:(Cell m D s w I F a b n),Realizes (K:=K) l x v := by
  obtain ⟨x,hx⟩:=prescribe (a:=a) (M:=Cell m D s w I F a b n) (b:=b+1) (Artin.T (K:=K)) l (Artin.killed (K:=K)) hi hc
    (fun q=>if q.2=0 then v q.1 else 0)
  refine ⟨x,?_,fun j=>?_⟩
  · apply hi
    rw [map_zero]
    funext q
    change l q.1 ((((Artin.T (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^q.2.val) ((Artin.T (K:=K)) x))=0
    rw [←mul_apply_eq_comp,←pow_succ]
    by_cases he:q.2.val=b
    · rw [he,t_zero]
      exact map_zero _
    let j:Fin (b+1):=⟨q.2.val+1,by omega⟩
    have hj:j≠0:=fun h=>Nat.succ_ne_zero _ (congrArg Fin.val h)
    have h:=hx (q.1,j)
    simp only [hj,ite_false,map_zero] at h
    exact h
  · have h:=hx (j,0)
    change l j ((((Artin.T (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^0) x)=note a (if (0:Fin (b+1))=0 then v j else 0) at h
    rwa [pow_zero,one_apply_eq_self,ite_eq_left rfl] at h

theorem upper_zero (hx:(Artin.T (K:=K)) x=0) (i:ℕ) : (((Artin.T (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^(i+1)) x=0 := by
  rw [pow_succ,mul_apply_eq_comp,hx,map_zero]

theorem matched (hi:Function.Injective (probes (Artin.T (K:=K)) l (b+1)))
    (hx:Realizes (K:=K) l x v) (hy:Realizes (K:=K) l y u)
    (he:∀i,PadicInt.toZModPow a (v i)=PadicInt.toZModPow a (u i)) : x=y := by
  apply hi
  funext q
  change l q.1 ((((Artin.T (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^q.2.val) x)=l q.1 ((((Artin.T (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^q.2.val) y)
  cases q.2.val with
  | zero =>
    rw [pow_zero,one_apply_eq_self,one_apply_eq_self,hx.2,hy.2]
    exact (note_eq _ _).mpr (he _)
  | succ i => rw [upper_zero hx.1,upper_zero hy.1]

omit [Fintype J] in
theorem Realizes.sum (hx:Realizes (K:=K) l x v) (hy:Realizes (K:=K) l y u) :
    Realizes (K:=K) l (x+y) (v+u) :=
  ⟨by rw [map_add,hx.1,hy.1,add_zero], fun j=>by rw [map_add,hx.2,hy.2,Pi.add_apply,map_add]⟩

omit [Fintype J] in
theorem Realizes.multiple (hx:Realizes (K:=K) l x v) (t:ℕ) :
    Realizes (K:=K) l (t • x) (t • v) :=
  ⟨by rw [map_nsmul,hx.1,smul_zero], fun j=>by rw [map_nsmul,hx.2,Pi.smul_apply,map_nsmul]⟩

theorem Realizes.read (hx:Realizes (K:=K) l x v) (r:J×Fin (b+1)→ℕ) :
    Dual.read (Artin.T (K:=K)) l (b+1) r x=∑j,r (j,0) • note a (v j) := by
  rw [Dual.read,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Fin.val_zero,pow_zero,one_apply_eq_self,hx.2]
  intro t _ ht
  obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero (show t.val≠0 from fun h=>ht (Fin.ext h))
  rw [hi,upper_zero hx.1,map_zero,smul_zero]

def pin (A:Matrix J J (ZMod 2)) (g:J→J×Fin (b+1)→ℕ) : Matrix J J O :=
  Matrix.of fun i j=>((A i j).val:O)+2*(g i (j,0):O)

variable [DecidableEq J] {A:Matrix J J (ZMod 2)} {g k:J→J×Fin (b+1)→ℕ}

omit [DecidableEq J] in
theorem Realizes.advance (hx:Realizes (K:=K) l x v) (hr:Resolves (K:=K) A g k l) :
    Realizes (K:=K) l ((Artin.U (K:=K)) x) (pin A g *ᵥ v) := by
  refine ⟨by rw [commute,hx.1,map_zero],fun j=>?_⟩
  have hz:Dual.read (Artin.T (K:=K)) l (b+1) (k j) (0:(Cell m D s w I F a b n))=0:=by simp [Dual.read]
  rw [hr.2.2,hx.read,hx.1,hz,add_zero,Finset.smul_sum,←Finset.sum_add_distrib,
    Matrix.mulVec,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [hx.2,pin,Matrix.of_apply,add_mul,mul_assoc,map_add,←nsmul_eq_mul,
    ←nsmul_eq_mul,show (2:O)*((g j (i,0)) • v i)=(2:ℕ) • (g j (i,0) • v i) by
      rw [two_smul,two_mul],map_nsmul,map_nsmul,map_nsmul]

theorem Realizes.steps (hx:Realizes (K:=K) l x v) (hr:Resolves (K:=K) A g k l) (i:ℕ) :
    Realizes (K:=K) l ((((Artin.U (K:=K)):Module.End ℤ (Cell m D s w I F a b n))^i) x) (pin A g ^ i *ᵥ v) := by
  induction i with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,Matrix.one_mulVec];exact hx
  | succ i ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,←Matrix.mulVec_mulVec]
    exact ih.advance hr

theorem pin_sheet (A:Matrix J J (ZMod 2)) (g k:J→J×Fin (b+1)→ℕ) :
    constantCoeff.mapMatrix (sheet A g k)=
    (X:PowerSeries O) • (1:Matrix J J (PowerSeries O)) - (C:O→+*PowerSeries O).mapMatrix (pin A g) := by
  have hrow (j:J) (d:J×Fin (b+1)→ℕ) :
      constantCoeff (rowSeries d j)=(d (j,0):PowerSeries O):=by
    rw [rowSeries,map_sum,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · simp
    intro p _ hp
    have hp':p.val≠0:=fun h=>hp (Fin.ext h)
    simp [hp']
  apply Matrix.ext
  intro i j
  simp only [sheet,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,map_sub,
    Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_add,map_ofNat,map_natCast,
    constantCoeff_C,constantCoeff_X,zero_mul,add_zero,hrow,pin]
  simp [Matrix.one_apply]


end ReciprocalSums.DescentCohomology.Centre
end
