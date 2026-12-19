import ReciprocalSums.DescentCohomology.CTFitting
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Evaluating a full integral two-variable row

Here t and u act by the actual two shifts on geometric cochains. This
pairing reduces the (possibly infinite) two-variable series against a
finite precision, but does not reduce its coefficients modulo two first.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]

section Eval


def digitAct (x : (Cell m D s v I F a b n)) : ℤ_[2] →+ (Cell m D s v I F a b n) := by
  letI : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  exact {
    toFun w := PadicInt.toZModPow a w • x
    map_zero' := by rw [map_zero,zero_smul]
    map_add' y z := by rw [map_add,add_smul] }

theorem digitAct_nat (x : (Cell m D s v I F a b n)) (k : ℕ) : digitAct x k=k • x := by
  let : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  change PadicInt.toZModPow a (k:ℤ_[2]) • x=_
  rw [map_natCast,Nat.cast_smul_eq_nsmul]

theorem digitAct_val (x : (Cell m D s v I F a b n)) (w : ℤ_[2]) :
    digitAct x w=(PadicInt.toZModPow a w).val • x := by
  let : Module (ZMod (2^a)) (Cell m D s v I F a b n) := AddCommGroup.zmodModule killed
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^a)), ZMod.natCast_zmod_val]
  rfl

theorem digitAct_soc (x : (Cell m D s v I F a b n)) (w : ℤ_[2]) (hx : (2:ℕ) • x=0) :
    digitAct x w=(PadicInt.toZMod w).val • x := by
  have hv : ((2:ℕ):ℤ_[2]) ∣ w-(PadicInt.toZMod w).val := by
    rw [←PadicInt.norm_lt_one_iff_dvd,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
      ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
  obtain ⟨z,hz⟩ := hv
  norm_num only [Nat.cast_ofNat] at hz
  rw [←digitAct_nat,←sub_eq_zero,←map_sub,hz,two_mul,map_add,←two_smul ℕ,
    digitAct_val,smul_comm,hx,smul_zero]

def paired (l : Dual.Char (Cell m D s v I F a b n)) (x : (Cell m D s v I F a b n)) : Sheet →+ Dual.Circle where
  toFun w := ∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i w)))
  map_zero' := by simp
  map_add' y z := by simp only [map_add,Finset.sum_add_distrib]

variable (l : Dual.Char (Cell m D s v I F a b n)) (x : (Cell m D s v I F a b n))

theorem paired_step (w : Sheet) : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x (X*w) = paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l (T x) w := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (X*w))))) =
      ∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) (T x))) (coeff j (coeff i w)))
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=b)]
  simp only [coeff_zero_X_mul,
    coeff_succ_X_mul,map_zero,Finset.sum_const_zero]
  have ht : (T^b) (T x)=0 := by rw [←mul_apply_eq_comp,←pow_succ,t_zero];rfl
  simp only [ht,map_zero,digitAct_val,smul_zero,Finset.sum_const_zero,add_zero,
    pow_succ,mul_apply_eq_comp]

theorem paired_pow (w : Sheet) (i : ℕ) :
    paired l x (X^i*w)=paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l ((T^i) x) w := by
  induction i generalizing x with
  | zero => rw [pow_zero,one_mul,pow_zero];rfl
  | succ i ih =>
    rw [pow_succ',mul_assoc,paired_step,ih,pow_succ,mul_apply_eq_comp]

theorem paired_const (w : PowerSeries ℤ_[2]) :
    paired l x (C w)= ∑ j ∈ Finset.range (n+1), l (digitAct ((U^j) x) (coeff j w)) := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C w)))))=_
  rw [Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero];rfl
  · intro i _ hi
    simp [coeff_C,hi]
  simp

theorem paired_nat (k : ℕ) : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x k=k • l x := by
  rw [←map_natCast (C : PowerSeries ℤ_[2] →+* Sheet),paired_const,
    ←map_natCast (C : ℤ_[2] →+* PowerSeries ℤ_[2]),Finset.sum_eq_single 0]
  · rw [coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero,digitAct_nat,map_nsmul];rfl
  · intro j _ hj
    rw [coeff_C,ite_eq_right hj,map_zero,map_zero]
  simp

theorem paired_U : paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) l x (C X)=l (U x) := by
  rw [paired_const]
  by_cases hn : 1≤n
  · rw [Finset.sum_eq_single 1]
    · rw [coeff_X,ite_eq_left rfl,pow_one]
      simpa using congrArg l (digitAct_nat (U x) 1)
    · intro j _ hj
      simp [coeff_X,hj]
    simp; omega
  have hzero : n=0 := by omega
  subst n
  have hu : U x=0 := by
    have h : (U : Module.End ℤ (Cell m D s v I F a b 0))=0 := by
      simpa using (u_zero (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=0))
    rw [h];rfl
  rw [hu,map_zero,Finset.sum_range_one,coeff_X,ite_eq_right (by decide : (0:ℕ)≠1),map_zero,map_zero]

omit [Fintype J] [DecidableEq J] in
theorem paired_row (w : J × Fin (b+1) → ℕ) (j : J) :
    paired l x (rowSeries w j)=∑ p : Fin (b+1), w (j,p) • l ((T^p.val) x) := by
  rw [rowSeries,map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm,paired_pow,paired_nat]

end Eval
end ReciprocalSums.DescentCohomology.Artin

end

/-!
# Integral rows and all maximal minors

An integral row is required to annihilate the genuine geometric
cochains before reducing coefficients. The characteristic order at
(2,t) is the minimum over these rows, attained by the constructed lift.
This is not a comparison with a separate global H² determinant.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K : Type} [Field K] {m D : K} {s v : Γ K → ℕ}
    {I : Set (Γ K)} {F : K →+* ℚ_[2]} {a b n : ℕ}
    {J : Type} [Fintype J] [DecidableEq J]


variable (l : J → Dual.Char (Cell m D s v I F a b n))

def IntegralRow (w : J → Sheet) : Prop :=
  ∀ x : (Cell m D s v I F a b n), ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x (w j) = 0

theorem paired_soc (f : Dual.Char (Cell m D s v I F a b n)) (x : Soc m D s v I F a b n) (w : Sheet) :
    paired f x.val w=∑ j ∈ Finset.range (n+1),
      (coeff j (Nine.residual w)).val • f ((U^j) x.val) := by
  change (∑ i ∈ Finset.range (b+1), ∑ j ∈ Finset.range (n+1),
    f (digitAct ((U^j) ((T^i) x.val)) (coeff j (coeff i w))))=_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos b))]
  · rw [pow_zero,coeff_zero_eq_constantCoeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h₂ : (2:ℕ) • ((U^j) x.val)=0 := by rw [←map_nsmul,x.property.1,map_zero]
    change f (digitAct ((U^j) x.val) _) = _
    rw [digitAct_soc _ _ h₂,map_nsmul,Nine.residual,RingHom.comp_apply,coeff_map]
  · intro i _ hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp only [pow_succ,mul_apply_eq_comp,x.property.2,map_zero,digitAct_val,
      smul_zero,Finset.sum_const_zero]

omit [DecidableEq J] in
theorem reduce_integral (w : J → Sheet) (h : IntegralRow l w) :
    IsRow l (fun j => Nine.residual (w j)) := by
  apply (row_iff l _).mpr
  intro x
  have hx := h x.val
  simp only [paired_soc] at hx
  exact hx

omit [DecidableEq J] in
theorem eval_read (d : J × Fin (b+1) → ℕ) (x : (Cell m D s v I F a b n)) :
    ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x (rowSeries d j)=Dual.read T l (b+1) d x := by
  simp only [paired_row,Dual.read,Fintype.sum_prod_type]

theorem sheet_relation {A : Matrix J J (ZMod 2)}
    {g k : J → J × Fin (b+1) → ℕ} (hr : Resolves A g k l) (i : J) :
    IntegralRow l (sheet A g k i) := by
  intro x
  have hδ : ∑ j, paired (K:=K) (m:=m) (D:=D) (s:=s) (v:=v) (I:=I) (F:=F) (a:=a) (b:=b) (n:=n) (l j) x ((C X:Sheet)*(1:Matrix J J Sheet) i j)=l i (U x) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.one_apply_eq,mul_one,paired_U]
    intro j _ hj
    rw [Matrix.one_apply_ne (Ne.symm hj),mul_zero,map_zero]
  simp only [sheet,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
    map_sub,Finset.sum_sub_distrib,map_add,paired_nat,two_mul,paired_step,
    Finset.sum_add_distrib,hδ,eval_read]
  rw [sub_eq_zero,hr.2.2 i x,two_smul]

theorem order_integral {d : ℕ}
    (hf : Ideal.span (maximal l)=Ideal.span {(X:PS)^d})
    (B : Matrix J J Sheet) (hB : ∀ i, IntegralRow l (B i)) :
    (X:PS)^d ∣ Nine.residual B.det := by
  apply Ideal.mem_span_singleton.mp
  rw [←hf]
  exact Ideal.subset_span ⟨B.map Nine.residual,fun i => reduce_integral l (B i) (hB i),
    by rw [RingHom.map_det,RingHom.mapMatrix_apply]⟩

def minors (l : J → Dual.Char (Cell m D s v I F a b n)) : Set PS :=
  { f | ∃ B : Matrix J J Sheet, (∀ i, IntegralRow l (B i)) ∧ f=Nine.residual B.det }

theorem integral_fitting {A : Matrix J J (ZMod 2)} {d : ℕ}
    {g k : J → J × Fin (b+1) → ℕ}
    (hr : Resolves A g k l) (hδ : Nine.residual (sheet A g k).det = X^d)
    (hf : Ideal.span (maximal l)=Ideal.span {(X:PS)^d}) :
    Ideal.span (minors l)=Ideal.span {(X:PS)^d} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨B,hB,rfl⟩
    exact Ideal.mem_span_singleton.mpr (order_integral l hf B hB)
  apply Ideal.span_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst f
  exact Ideal.subset_span ⟨sheet A g k,sheet_relation l hr,hδ.symm⟩

end ReciprocalSums.DescentCohomology.Artin
end

/-!
# The moving-prime limit at one and the same ultrafilter

No new choice of subsequence is permitted for any entry, any coefficient,
the determinant, or any additional relation already proved on these matrices.
The result applies to any chosen ultrafilter, including one specified in
advance by another part of the construction.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.DescentCohomology.Nine PowerSeries Filter Matrix IsLocalRing ReciprocalSums.TameSymbols
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) Sheet

theorem hold {ι : Type} (V : Ultrafilter ι) {α : Type} [Finite α] (f : ι → α) :
    ∃ x, ∀ᶠ i in V, f i=x :=
  (Ultrafilter.eventually_exists_iff (P:=fun x i => f i=x)).mp
    (Eventually.of_forall fun i => ⟨f i,rfl⟩)

theorem compact {ι : Type} (V : Ultrafilter ι) {d : ℕ} (A : ι → Mat d) :
    ∃ L : Mat d, Tendsto A V (𝓝 L) := by
  let : CompactSpace (Mat d) := inferInstanceAs
    (CompactSpace (Fin d → Fin d → (Unit →₀ ℕ) → (Unit →₀ ℕ) → ℤ_[2]))
  exact ⟨(V.map A).lim,(V.map A).le_nhds_lim⟩

variable {d : ℕ} {ι : Type} {V : Ultrafilter ι} {A : ι → Mat d} {L : Mat d}

/-- Agreement of all entries at the same three-variable Artin precision. -/
def Fold (a b n : ℕ) (A B : Mat d) : Prop :=
  ∀ i j k l, k ≤ b → l ≤ n →
    PadicInt.toZModPow a (coeff l (coeff k (A i j))) =
      PadicInt.toZModPow a (coeff l (coeff k (B i j)))

theorem freeze (h : Tendsto A V (𝓝 L)) (a b n : ℕ) :
    ∀ᶠ i in V, Fold a b n (A i) L := by
  have hp : ∀ᶠ i in V, ∀ j k : Fin d, ∀ u : Fin (b+1), ∀ v : Fin (n+1),
      PadicInt.toZModPow a (coeff v.val (coeff u.val (A i j k))) =
        PadicInt.toZModPow a (coeff v.val (coeff u.val (L j k))) := by
    refine eventually_all.mpr (fun j => eventually_all.mpr (fun k =>
      eventually_all.mpr (fun u => eventually_all.mpr (fun v => ?_))))
    have h₀ : Continuous (fun B : Mat d => coeff v.val (coeff u.val (B j k))) :=
      (continuous_coeff _ _).comp ((continuous_coeff _ _).comp
        (continuous_id.matrix_elem j k))
    have ht := (h₀.tendsto L).comp h
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _
      (by positivity : 0 < ((2:ℕ):ℝ)^(-(a:ℤ))))] with i hi
    have he := hi.le
    rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
      RingHom.mem_ker,map_sub,sub_eq_zero] at he
    exact he
  filter_upwards [hp] with i hi
  exact fun j k u v hu hv => hi j k ⟨u,by omega⟩ ⟨v,by omega⟩

theorem edge (h : Tendsto A V (𝓝 L))
    (he : ∀ᶠ i in V, Nine.residual (A i).det = (X : PS)^d) :
    Tendsto (fun i => (A i).det) V (𝓝 L.det) ∧ Nine.residual L.det=X^d ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 := by
  have hd : Tendsto (fun i => (A i).det) V (𝓝 L.det) :=
    (continuous_id.matrix_det.tendsto L).comp h
  have hm : Nine.residual L.det = (X : PS)^d := by
    apply PowerSeries.ext
    intro k
    have ht := ((continuous_coeff ℤ_[2] k).comp
      (continuous_constantCoeff (PowerSeries ℤ_[2]))).tendsto L.det |>.comp hd
    obtain ⟨i,hi,hi'⟩ := (he.and (ht.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)))).exists
    have hδ := hi'
    rw [dist_eq_norm,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
      ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero] at hδ
    rw [←hi,Nine.residual,RingHom.comp_apply,RingHom.comp_apply,coeff_map,coeff_map]
    exact hδ.symm
  refine ⟨hd,hm,?_⟩
  have h₁ : coeff d (Nine.residual L.det) ≠ 0 := by
    rw [hm,coeff_X_pow_self];exact one_ne_zero
  rw [Nine.residual,RingHom.comp_apply,coeff_map,ne_eq,
    ←RingHom.mem_ker,PadicInt.ker_toZMod] at h₁
  intro h₀
  have hh := congrArg (coeff d) h₀
  rw [coeff_map,map_zero,residue_eq_zero_iff] at hh
  exact h₁ hh

theorem realize (V : Ultrafilter ι) {M : ℕ}
    (P : ∀ d : ℕ, ι → Mat d → Prop)
    (h : ∀ᶠ i in V, ∃ d ≤ M, ∃ B : Mat d, P d i B ∧ Nine.residual B.det=X^d) :
    ∃ d ≤ M, ∃ (A : ι → Mat d) (L : Mat d),
      (∀ᶠ i in V, P d i (A i)) ∧ Tendsto A V (𝓝 L) ∧
      (∀ a b n, ∀ᶠ i in V, Fold a b n (A i) L) ∧
      Tendsto (fun i => (A i).det) V (𝓝 L.det) ∧ Nine.residual L.det=X^d ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 := by
  have hp : ∀ᶠ i in V, ∃ d ∈ Set.Iic M,
      ∃ B : Mat d, P d i B ∧ Nine.residual B.det=X^d := h
  obtain ⟨d,hd,hm⟩ := (Ultrafilter.eventually_exists_mem_iff
    (Set.finite_Iic M)).mp hp
  let A (i : ι) : Mat d :=
    if h : ∃ B : Mat d, P d i B ∧ Nine.residual B.det=X^d then h.choose else 0
  have ha : ∀ᶠ i in V, P d i (A i) ∧ Nine.residual (A i).det=X^d := by
    filter_upwards [hm] with i hi
    simpa only [A,dite_eq_left hi] using hi.choose_spec
  obtain ⟨L,hL⟩ := compact V A
  exact ⟨d,hd,A,L,ha.mono fun _ h => h.1,hL,freeze hL,edge hL (ha.mono fun _ h => h.2)⟩

end ReciprocalSums.DescentCohomology.Limit
end

/-!
All allowable matrices can be evolved on the very same ultrafilter.
The family R at a finite place must be kept fixed when changing the
row selection. The lower bound is closed by testing each coefficient of
the determinant modulo two, not by continuity of its order.
-/
noncomputable section
namespace ReciprocalSums.DescentCohomology.Limit
open ReciprocalSums.DescentCohomology.Nine PowerSeries Filter Matrix IsLocalRing ReciprocalSums.TameSymbols
open PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology Classical Topology

variable {d : ℕ} {ι : Type} {V : Ultrafilter ι} {A : ι → Mat d} {L : Mat d}

def limits (V : Ultrafilter ι) (R : ι → Set (Mat d)) : Set PS :=
  { y | ∃ (B : ι → Mat d) (W : Mat d), (∀ᶠ i in V, B i ∈ R i) ∧
      Tendsto B V (𝓝 W) ∧ y=Nine.residual W.det }

def Valid (R : Set (Mat d)) (B : Mat d) : Prop :=
  B ∈ R ∧ ∀ W ∈ R, X^d ∣ Nine.residual W.det

theorem limits_lower (h : Tendsto A V (𝓝 L))
    (he : ∀ᶠ i in V, X^d ∣ Nine.residual (A i).det) :
    X^d ∣ Nine.residual L.det := by
  have hd : Tendsto (fun i => (A i).det) V (𝓝 L.det) :=
    (continuous_id.matrix_det.tendsto L).comp h
  refine X_pow_dvd_iff.mpr fun k hk => ?_
  have ht := ((continuous_coeff ℤ_[2] k).comp
    (continuous_constantCoeff (PowerSeries ℤ_[2]))).tendsto L.det |>.comp hd
  obtain ⟨i,hi,hi'⟩ := (he.and (ht.eventually
    (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1)))).exists
  have hδ := hi'
  rw [dist_eq_norm,←PadicInt.mem_nonunits,←IsLocalRing.mem_maximalIdeal,
    ←PadicInt.ker_toZMod,RingHom.mem_ker,map_sub,sub_eq_zero] at hδ
  refine Eq.trans ?_ (X_pow_dvd_iff.mp hi k hk)
  rw [Nine.residual,RingHom.comp_apply,RingHom.comp_apply,coeff_map,coeff_map]
  exact hδ.symm

theorem limit_span (R : ι → Set (Mat d)) (h : Tendsto A V (𝓝 L))
    (he : Nine.residual L.det=X^d) (ha : ∀ᶠ i in V, Valid (R i) (A i)) :
    Ideal.span (limits V R)=Ideal.span {(X:PS)^d} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨B,W,hB,hW,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    exact limits_lower hW ((ha.and hB).mono fun i hi => hi.1.2 _ hi.2)
  apply Ideal.span_le.mpr
  intro f hf
  rw [Set.mem_singleton_iff] at hf
  subst f
  exact Ideal.subset_span ⟨A,L,ha.mono fun _ h => h.1,h,he.symm⟩

theorem realize_all (V : Ultrafilter ι) {M : ℕ}
    (P : ∀ d : ℕ, ι → Mat d → Set (Mat d) → Prop)
    (h : ∀ᶠ i in V, ∃ d ≤ M, ∃ (B : Mat d) (R : Set (Mat d)),
      P d i B R ∧ Valid R B ∧ Nine.residual B.det=X^d) :
    ∃ d ≤ M, ∃ (A : ι → Mat d) (L : Mat d) (R : ι → Set (Mat d)),
      (∀ᶠ i in V, P d i (A i) (R i)) ∧ Tendsto A V (𝓝 L) ∧
      (∀ a b n, ∀ᶠ i in V, Fold a b n (A i) L) ∧
      Tendsto (fun i => (A i).det) V (𝓝 L.det) ∧ Nine.residual L.det=X^d ∧
      PowerSeries.map (residue ℤ_[2]) (constantCoeff L.det)≠0 ∧
      Ideal.span (limits V R)=Ideal.span {(X:PS)^d} := by
  let Q := fun d i B => ∃ R, P d i B R ∧ Valid R B
  have h₀ : ∀ᶠ i in V, ∃ d ≤ M, ∃ B : Mat d, Q d i B ∧ Nine.residual B.det=X^d := by
    filter_upwards [h] with i hi
    obtain ⟨d,hd,B,R,hP,hV,hδ⟩ := hi
    exact ⟨d,hd,B,⟨R,hP,hV⟩,hδ⟩
  obtain ⟨d,hd,A,L,hA,hL,hf,ht,hδ,hn⟩ := realize V Q h₀
  let R (i : ι) : Set (Mat d) := if h : Q d i (A i) then h.choose else ∅
  have hr : ∀ᶠ i in V, P d i (A i) (R i) ∧ Valid (R i) (A i) := by
    filter_upwards [hA] with i hi
    simpa only [R,dite_eq_left hi] using hi.choose_spec
  exact ⟨d,hd,A,L,R,hr.mono fun _ h => h.1,hL,hf,ht,hδ,hn,
    limit_span R hL hδ (hr.mono fun _ h => h.2)⟩

end ReciprocalSums.DescentCohomology.Limit
end
