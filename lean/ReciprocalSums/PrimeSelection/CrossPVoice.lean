import ReciprocalSums.GaloisActions.CrossGLift
import ReciprocalSums.DescentCohomology.CTVoice

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Centre
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.DescentCohomology.Dual
open ReciprocalSums.DescentCohomology.Centre (note note_eq prescribe pin)
open Matrix
open scoped Classical
local notation "O" => ℤ_[2]
open ReciprocalSums.CrossPrime.Triad.Artin
variable {a b n:ℕ} {J:Type} [Fintype J]
variable {K:Type} [Field K] {m D:K} {s w:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}

def Realizes (l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s w I F a b n)) (x:(Cell m D s w I F a b n)) (v:J→O) : Prop :=
  (Artin.T (K:=K)) x=0 ∧ ∀j,l j x=note a (v j)

variable {l:J→ReciprocalSums.DescentCohomology.Dual.Char (Cell m D s w I F a b n)} {x y:(Cell m D s w I F a b n)} {v u:J→O}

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
    ReciprocalSums.DescentCohomology.Dual.read (Artin.T (K:=K)) l (b+1) r x=∑j,r (j,0) • note a (v j) := by
  rw [ReciprocalSums.DescentCohomology.Dual.read,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _=>?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Fin.val_zero,pow_zero,one_apply_eq_self,hx.2]
  intro t _ ht
  obtain ⟨i,hi⟩:=Nat.exists_eq_succ_of_ne_zero (show t.val≠0 from fun h=>ht (Fin.ext h))
  rw [hi,upper_zero hx.1,map_zero,smul_zero]

variable [DecidableEq J] {A:Matrix J J (ZMod 2)} {g k:J→J×Fin (b+1)→ℕ}

omit [DecidableEq J] in
theorem Realizes.advance (hx:Realizes (K:=K) l x v) (hr:Resolves (K:=K) A g k l) :
    Realizes (K:=K) l ((Artin.U (K:=K)) x) (pin A g *ᵥ v) := by
  refine ⟨by rw [commute,hx.1,map_zero],fun j=>?_⟩
  have hz:ReciprocalSums.DescentCohomology.Dual.read (Artin.T (K:=K)) l (b+1) (k j) (0:(Cell m D s w I F a b n))=0:=by simp [ReciprocalSums.DescentCohomology.Dual.read]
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


end ReciprocalSums.CrossPrime.Triad.Centre
end
