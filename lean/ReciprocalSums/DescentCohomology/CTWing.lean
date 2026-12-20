import ReciprocalSums.DescentCohomology.CTWidth

/-!
# Lifting prescribed strict relations off the tame-zero edge

For each finite Artin precision, two commuting shifts act on the **same**
strict cochains. Rows prescribed on ker U extend without changing their
u=0 specializations. If the genuine (2,t)-socle is killed by U^h, the
lifts can simultaneously be chosen with a determinant surviving at
(2,t) through u^((h+1)d). There is no minimality assumption on the
observation coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wing
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual PowerSeries Matrix ReciprocalSums.TameSymbols
open scoped Classical

structure Datum (M : Type) [AddCommGroup M] where
  a : ℕ
  b : ℕ
  n : ℕ
  T : Module.End ℤ M
  U : Module.End ℤ M
  killed : ∀ x : M, (2:ℕ)^a • x = 0
  tzero : T^(b+1)=0
  uzero : U^(n+1)=0
  swap : Commute T U

variable {M : Type} [AddCommGroup M] (D : Datum M) {J : Type}

section Pair

def digitAct (x : M) : ℤ_[2] →+ M := by
  letI : Module (ZMod (2^D.a)) M := AddCommGroup.zmodModule D.killed
  exact {
    toFun w := PadicInt.toZModPow D.a w • x
    map_zero' := by rw [map_zero,zero_smul]
    map_add' y z := by rw [map_add,add_smul] }

theorem digitAct_nat (x : M) (k : ℕ) : digitAct D x k=k • x := by
  let : Module (ZMod (2^D.a)) M := AddCommGroup.zmodModule D.killed
  change PadicInt.toZModPow D.a (k:ℤ_[2]) • x=_
  rw [map_natCast,Nat.cast_smul_eq_nsmul]

theorem digitAct_val (x : M) (w : ℤ_[2]) :
    digitAct D x w=(PadicInt.toZModPow D.a w).val • x := by
  let : Module (ZMod (2^D.a)) M := AddCommGroup.zmodModule D.killed
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^D.a)), ZMod.natCast_zmod_val]
  rfl

def paired (l : Dual.Char M) (x : M) : Sheet →+ Dual.Circle where
  toFun w := ∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i w)))
  map_zero' := by simp
  map_add' y z := by simp only [map_add,Finset.sum_add_distrib]

variable (l : Dual.Char M) (x : M)

theorem paired_step (w : Sheet) : paired D l x (X*w) = paired D l (D.T x) w := by
  change (∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i (X*w))))) =
      ∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
        l (digitAct D ((D.U^j) ((D.T^i) (D.T x))) (coeff j (coeff i w)))
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=D.b)]
  simp only [coeff_zero_X_mul,
    coeff_succ_X_mul,map_zero,Finset.sum_const_zero]
  have ht : (D.T^D.b) (D.T x)=0 := by rw [←mul_apply_eq_comp,←pow_succ,D.tzero];rfl
  simp only [ht,map_zero,digitAct_val,smul_zero,Finset.sum_const_zero,add_zero,
    pow_succ,mul_apply_eq_comp]

theorem paired_pow (w : Sheet) (i : ℕ) :
    paired D l x (X^i*w)=paired D l ((D.T^i) x) w := by
  induction i generalizing x with
  | zero => rw [pow_zero,one_mul,pow_zero];rfl
  | succ i ih =>
    rw [pow_succ',mul_assoc,paired_step,ih,pow_succ,mul_apply_eq_comp]

theorem paired_const (w : PowerSeries ℤ_[2]) :
    paired D l x (C w)= ∑ j ∈ Finset.range (D.n+1), l (digitAct D ((D.U^j) x) (coeff j w)) := by
  change (∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i (C w)))))=_
  rw [Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero];rfl
  · intro i _ hi
    simp [coeff_C,hi]
  simp

theorem paired_nat (k : ℕ) : paired D l x k=k • l x := by
  rw [←map_natCast (C : PowerSeries ℤ_[2] →+* Sheet),paired_const,
    ←map_natCast (C : ℤ_[2] →+* PowerSeries ℤ_[2]),Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero,digitAct_nat,map_nsmul];rfl
  · intro j _ hj
    rw [coeff_C,ite_eq_right hj,map_zero,map_zero]
  simp


theorem paired_u (w : Sheet) :
    paired D l x (C X*w) = paired D l (D.U x) w := by
  change (∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
    l (digitAct D ((D.U^j) ((D.T^i) x)) (coeff j (coeff i (C X*w))))) =
      ∑ i ∈ Finset.range (D.b+1), ∑ j ∈ Finset.range (D.n+1),
        l (digitAct D ((D.U^j) ((D.T^i) (D.U x))) (coeff j (coeff i w)))
  apply Finset.sum_congr rfl
  intro i _
  have hs : (D.T^i) (D.U x)=D.U ((D.T^i) x) := by
    rw [←mul_apply_eq_comp,←mul_apply_eq_comp,(D.swap.pow_left i).eq]
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=D.n)]
  have hu : (D.U^D.n) (D.U ((D.T^i) x))=0 := by
    rw [←mul_apply_eq_comp,←pow_succ,D.uzero];rfl
  simp only [hs,coeff_C_mul,coeff_zero_X_mul,coeff_succ_X_mul,
    hu,map_zero,digitAct_val,smul_zero,add_zero,pow_succ,mul_apply_eq_comp]

theorem paired_upow (w : Sheet) (i : ℕ) :
    paired D l x ((C X)^i*w)=paired D l ((D.U^i) x) w := by
  induction i generalizing x with
  | zero => rw [pow_zero,one_mul,pow_zero];rfl
  | succ i ih =>
    rw [pow_succ',mul_assoc,paired_u,ih,pow_succ,mul_apply_eq_comp]

end Pair

variable (L : J → Dual.Char M)
def Sees : Prop :=
  ∀ x : M, (2:ℕ) • x=0 → D.T x=0 → D.U x=0 → (∀ i, L i x=0) → x=0

theorem sees_t (h : Sees D L) :
    Dual.Sees D.T (fun q : J × Fin (D.n+1) =>
      (L q.1).comp (D.U^q.2.val).toAddMonoidHom) := by
  intro x hx ht hl
  have aux (i : ℕ) (hi : i ≤ D.n+1) : (D.U^(D.n+1-i)) x=0 := by
    induction i with
    | zero => rw [Nat.sub_zero,D.uzero];rfl
    | succ i ih =>
      apply h
      · rw [←map_nsmul,hx,map_zero]
      · rw [←mul_apply_eq_comp,(D.swap.pow_right _).eq,mul_apply_eq_comp,ht,map_zero]
      · rw [←mul_apply_eq_comp D.U,←pow_succ',show D.n+1-(i+1)+1=D.n+1-i by omega]
        exact ih (by omega)
      exact fun j => hl (j,⟨D.n+1-(i+1),by omega⟩)
  simpa using aux (D.n+1) le_rfl

variable [Fintype J]

def row (w : J → Sheet) : Dual.Char M where
  toFun x := ∑ i, paired D (L i) x (w i)
  map_zero' := by
    simp only [paired,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_zero,digitAct_val,
      smul_zero,Finset.sum_const_zero]
  map_add' x y := by
    simp only [paired,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_add,digitAct_val,
      smul_add,Finset.sum_add_distrib]

theorem span (h : Sees D L) (f : Dual.Char M) :
    ∃ w : J → Sheet, ∀ x, row D L w x=f x := by
  obtain ⟨d,hd⟩ := Dual.span D.T _ (sees_t D L h) D.killed D.tzero f
  refine ⟨fun i => ∑ k : Fin (D.n+1), ∑ p : Fin (D.b+1),
    X^p.val*((C X)^k.val*(d ((i,k),p) : Sheet)),fun x => ?_⟩
  rw [hd]
  simp only [row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,paired_pow,paired_upow,
    paired_nat,Dual.read,Fintype.sum_prod_type,AddMonoidHom.comp_apply,
    LinearMap.toAddMonoidHom_coe]

theorem lift (h : Sees D L) (w : J → Sheet)
    (hw : ∀ x, D.U x=0 → row D L w x=0) :
    ∃ z : J → Sheet, (∀ j, C X ∣ z j-w j) ∧ ∀ x, row D L z x=0 := by
  obtain ⟨f,hf⟩ := Dual.descend D.U.toAddMonoidHom (row D L w) hw
  obtain ⟨r,hr⟩ := span D L h f
  refine ⟨fun j => w j-C X*r j,fun j => ⟨-r j, by ring⟩,fun x => ?_⟩
  change (∑ i, paired D (L i) x (w i-C X*r i))=0
  simp only [map_sub,paired_u,Finset.sum_sub_distrib]
  change row D L w x-row D L r (D.U x)=0
  rw [hr]
  exact sub_eq_zero.mpr (hf x).symm

variable [DecidableEq J]

/-- Multilinearity, not an enumeration of substitutions.  Maintain a
single prescribed residue digit as each row is put into its target coset. -/
theorem choose_rows (A B : Matrix J J Sheet) (q : ℕ)
    (h : coeff q (Nine.residual A.det)=1) :
    ∃ R : Matrix J J Sheet, (∀ i, R i=B i ∨ R i=B i+A i) ∧
      coeff q (Nine.residual R.det)=1 := by
  suffices aux : ∀ s : Finset J, ∃ R : Matrix J J Sheet,
      (∀ i∈s, R i=B i ∨ R i=B i+A i) ∧ (∀ i∉s, R i=A i) ∧
      coeff q (Nine.residual R.det)=1 by
    obtain ⟨R,hR,_,hc⟩ := aux Finset.univ
    exact ⟨R,fun i => hR i (Finset.mem_univ i),hc⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨A,by simp,fun _ _ => rfl,h⟩
  | @insert i s hi ih =>
    obtain ⟨R,hR,hA,hc⟩ := ih
    have d : ∃ z : J → Sheet, (z=B i ∨ z=B i+A i) ∧
        coeff q (Nine.residual (R.updateRow i z).det)=1 := by
      rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide)
        (coeff q (Nine.residual (R.updateRow i (B i)).det)) with hz|hz
      · refine ⟨B i+A i,Or.inr rfl,?_⟩
        rw [Matrix.det_updateRow_add,←hA i hi,Matrix.updateRow_eq_self,map_add,map_add,hz,
          zero_add,hc]
      exact ⟨B i,Or.inl rfl,hz⟩
    obtain ⟨z,hz,hz'⟩ := d
    refine ⟨R.updateRow i z,?_,?_,hz'⟩
    · intro j hj
      by_cases he : j=i
      · subst j
        rw [Matrix.updateRow_self]
        exact hz
      rw [Matrix.updateRow_ne he]
      exact hR j ((Finset.mem_insert.mp hj).resolve_left he)
    intro j hj
    have hx : j≠i := fun e => hj (Finset.mem_insert.mpr (.inl e))
    rw [Matrix.updateRow_ne hx]
    exact hA j (fun hs => hj (Finset.mem_insert.mpr (.inr hs)))

set_option maxHeartbeats 750000 in
/-- Any matrix A of genuine annihilators with one surviving transverse
digit can be used. B need only annihilate the subgroup killed by U. -/
theorem mingle (h : Sees D L) (A B : Matrix J J Sheet) (q : ℕ)
    (hA : ∀ i x, row D L (A i) x=0)
    (ha : coeff q (Nine.residual A.det)=1)
    (hB : ∀ i x, D.U x=0 → row D L (B i) x=0) :
    ∃ R : Matrix J J Sheet, (∀ i x, row D L (R i) x=0) ∧
      (∀ i j, C X ∣ R i j-B i j) ∧
      coeff (Fintype.card J+q) (Nine.residual R.det)=1 := by
  choose w hw hk using fun i => lift D L h (B i) (hB i)
  let G : Matrix J J Sheet := Matrix.of fun i j => C X*A i j
  have hG : G=(C X:Sheet) • A := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    rfl
  have hg : coeff (Fintype.card J+q) (Nine.residual G.det)=1 := by
    have hu : Nine.residual (C X)=X := by simp [Nine.residual]
    rw [hG,Matrix.det_smul,map_mul,map_pow,hu,
      Nat.add_comm (Fintype.card J) q,coeff_X_pow_mul,ha]
  obtain ⟨R,hR,hd⟩ := choose_rows G (Matrix.of w) (Fintype.card J+q) hg
  refine ⟨R,?_,?_,hd⟩
  · intro i x
    rcases hR i with he|he
    · rw [he]; exact hk i x
    rw [he]
    simp only [row,AddMonoidHom.coe_mk,ZeroHom.coe_mk,G,Pi.add_apply,Matrix.of_apply,
      map_add,paired_u,Finset.sum_add_distrib]
    change row D L (w i) x+row D L (A i) (D.U x)=0
    rw [hk,hA,zero_add]
  intro i j
  rcases hR i with he|he
  · rw [he];exact hw i j
  rw [he]
  simp only [G,Pi.add_apply,Matrix.of_apply]
  rw [add_sub_right_comm]
  exact dvd_add (hw i j) (dvd_mul_right _ _)

theorem transverse (h : Sees D L) (q : ℕ)
    (hk : ∀ x, (2:ℕ) • x=0 → D.T x=0 → (D.U^q) x=0) :
    ∃ A : Matrix J J Sheet, (∀ i x, row D L (A i) x=0) ∧
      A.map Nine.residual=(X:PS)^q • (1:Matrix J J PS) := by
  let f (i : J) : Dual.Char M := (L i).comp (D.U^q).toAddMonoidHom
  have hf (i : J) (x : M) (h2 : (2:ℕ) • x=0) (ht : D.T x=0) : f i x=0 := by
    change L i ((D.U^q) x)=0
    rw [hk x h2 ht,map_zero]
  choose g k hg using fun i => Dual.split D.T (f i) (hf i)
  choose y hy using fun i => span D L h (g i)
  choose z hz using fun i => span D L h (k i)
  let A : Matrix J J Sheet := Matrix.of fun i j =>
    (C X)^q*(1:Matrix J J Sheet) i j-(2*y i j+X*z i j)
  refine ⟨A,?_,?_⟩
  · intro i x
    have hv : (∑ j, paired D (L j) x ((C X)^q*(1:Matrix J J Sheet) i j))=f i x := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [Matrix.one_apply_eq,paired_upow]
        simpa only [f,AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
          Nat.cast_one,one_smul] using paired_nat D (L i) ((D.U^q) x) 1
      intro j _ hj
      rw [Matrix.one_apply_ne (Ne.symm hj),mul_zero,map_zero]
    change (∑ j, paired D (L j) x (A i j))=0
    simp only [A,Matrix.of_apply,map_sub,Finset.sum_sub_distrib,hv,two_mul,
      map_add,paired_step,Finset.sum_add_distrib]
    change f i x-(row D L (y i) x+row D L (y i) x+row D L (z i) (D.T x))=0
    rw [hy,hz,hg,two_smul,sub_self]
  have ht : Nine.residual X=0 := by simp [Nine.residual]
  have hu : Nine.residual (C X)=X := by simp [Nine.residual]
  have h₂ : Nine.residual 2=0 := by
    rw [map_ofNat,←map_ofNat (C : ZMod 2 →+* PS),show (2 : ZMod 2)=0 by decide,map_zero]
  apply Matrix.ext
  intro i j
  simp only [A,Matrix.of_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_sub,map_pow,map_mul,map_add,hu,h₂,ht,zero_mul,add_zero,sub_zero]
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

theorem integral (h : Sees D L) (q : ℕ)
    (hk : ∀ x, (2:ℕ) • x=0 → D.T x=0 → (D.U^q) x=0)
    (B : Matrix J J Sheet) (hB : ∀ i x, D.U x=0 → row D L (B i) x=0) :
    ∃ R : Matrix J J Sheet, (∀ i x, row D L (R i) x=0) ∧
      (∀ i j, C X ∣ R i j-B i j) ∧
      coeff (Fintype.card J+q*Fintype.card J) (Nine.residual R.det)=1 := by
  obtain ⟨A,hA,ht⟩ := transverse D L h q hk
  refine mingle D L h A B _ hA ?_ hB
  rw [RingHom.map_det,RingHom.mapMatrix_apply,ht,Matrix.det_smul,Matrix.det_one,
    mul_one,←pow_mul,coeff_X_pow_self]
end ReciprocalSums.DescentCohomology.Wing
end

/-!
In the nonsplit J tower of Stage, the genuine pencil has order d (not
8d). Apply the construction with that pencil, retaining the same
characters and all original Galois and local conditions.
-/
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]

def shifts (m D : K) (s v : Γ K → ℕ) (I : Set (Γ K)) (F : K →+* ℚ_[2])
    (a b n : ℕ) : Wing.Datum (Cell m D s v I F a b n) where
  a := a
  b := b
  n := n
  T := T
  U := U
  killed := killed
  tzero := t_zero
  uzero := u_zero
  swap := LinearMap.ext commute

set_option maxHeartbeats 800000 in
theorem extend_prescribed
    {e : (J → ZMod 2) ≃ₗ[ZMod 2] Jet m D (pattern v) I F 8}
    (h : Stage.Presentation m D s v I F a b n e) :
    ∃ l : J → Dual.Char (Cell m D s v I F a b n),
      Ideal.span (maximal l)=Ideal.span {(X:PS)^Fintype.card J} ∧
      ∀ B : Matrix J J Sheet, (∀ i (x : Cell m D s v I F a b n), U x=0 →
        ∑ j, paired (l j) x (B i j)=0) →
      ∃ R : Matrix J J Sheet, (∀ i, IntegralRow l (R i)) ∧
        (∀ i j, C X ∣ R i j-B i j) ∧
        coeff (Fintype.card J+Fintype.card J) (Nine.residual R.det)=1 := by
  obtain ⟨_,l,g,k,hr,_,hd,hf⟩ := h
  refine ⟨l,hf,fun B hB => ?_⟩
  let W := shifts m D s v I F a b n
  have hs : Wing.Sees W l := by
    intro x _ ht _ hx
    apply (injective_iff_map_eq_zero _).mp hr.1
    funext j
    change l j.1 ((T^j.2.val) x)=0
    change T x=0 at ht
    rcases Nat.eq_zero_or_pos j.2.val with h₀|h₀
    · rw [h₀,pow_zero];exact hx _
    obtain ⟨r,he⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
    rw [he,pow_succ,mul_apply_eq_comp,ht,map_zero,map_zero]
  have hq : coeff (Fintype.card J) (Nine.residual (sheet (block e) g k).det)=1 := by
    rw [hd,coeff_X_pow_self]
  exact Wing.mingle W l hs _ B _ (sheet_relation l hr) hq hB
end ReciprocalSums.DescentCohomology.Artin
end
