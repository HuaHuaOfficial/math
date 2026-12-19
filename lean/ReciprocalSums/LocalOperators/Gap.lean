import ReciprocalSums.LocalOperators.Loss
import ReciprocalSums.DescentCohomology.CTStage

/-! Transfer to actual strict cochains.
A loss o(a²) precludes bounded-height extra pure-T relations. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Scarcity
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Artin
open scoped Classical
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n e t:ℕ} {J:Type} [Fintype J]

abbrev Line := PowerSeries ℤ_[2]
def put : Line→+*Sheet := PowerSeries.map C
def tip : Sheet→+*Line := PowerSeries.map constantCoeff

theorem tip_put (w:Line) : tip (put w)=w:=by
  ext i
  rw [tip,put,coeff_map,coeff_map,constantCoeff_C]

theorem paired_put (l:Dual.Char (Cell m D s v I F a b n))
    (x:Cell m D s v I F a b n) (w:Line) :
    paired l x (put w) =
      ∑i∈Finset.range (b+1),(PadicInt.toZModPow a (coeff i w)).val • l ((T^i) x) := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (put w)))))=_
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _))]
  · rw [put,coeff_map,coeff_zero_eq_constantCoeff,constantCoeff_C,pow_zero,
      digitAct_val,map_nsmul]
    rfl
  intro j _ hj
  rw [put,coeff_map,coeff_C,ite_eq_right hj,map_zero,map_zero]

theorem small_digit (he:e≤a) (x:ℤ_[2]) (hx:PadicInt.toZModPow e x≠0) :
    ¬2^e ∣ (PadicInt.toZModPow a x).val:=by
  intro h
  apply hx
  rw [←PadicInt.cast_toZModPow e a he x,ZMod.cast_eq_val]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem pure_price (l:J→Dual.Char (Cell m D s v I F a b n))
    (hf:Function.Injective (probes T l (b+1)))
    (y:J→Line) (hy:IntegralRow l (put ∘ y))
    (he:e≤a) {j:J} (hj:PadicInt.toZModPow e (coeff t (y j))≠0) :
    Nat.card (Cell m D s v I F a b n) * (2^(a-e))^((b+1)/(t+1)) ≤
      (2^a)^(Fintype.card J*(b+1)) := by
  apply price T l killed t_zero hf (fun i u=>(PadicInt.toZModPow a (coeff u (y i))).val)
    _ (small_digit he _ hj) (Nat.div_mul_le_self _ _)
  intro x
  simpa only [Function.comp_apply,paired_put] using hy x

theorem area (he:2*e<a) (ht:t≤a) : a*a/(4*(t+1)) < (a-e)*((a+1)/(t+1)) := by
  have hd:0<t+1:=Nat.succ_pos _
  let k:=(a+1)/(t+1)
  have hk:1≤k:=(Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul];omega)
  have hs:=Nat.mod_add_div (a+1) (t+1)
  change (a+1)%(t+1)+(t+1)*k=a+1 at hs
  have hm:=Nat.mod_lt (a+1) hd
  have hK:t+1≤(t+1)*k:=by simpa using Nat.mul_le_mul_left (t+1) hk
  have h1:a<2*(t+1)*k:=by rw [mul_assoc];omega
  have h2:a<2*(a-e):=by omega
  apply (Nat.div_lt_iff_lt_mul (by positivity:0<4*(t+1))).mpr
  calc
    a*a < 2*(a-e) * (2*(t+1)*k) := Nat.mul_lt_mul_of_lt_of_lt h2 h1
    _ = _ := by dsimp [k];ring

/-- Logarithmic loss allowance at a single precision. No lower bound is assumed implicitly. -/
def Credit (M:Type) (a d c:ℕ) : Prop :=
  (2^a)^(d*(a+1)) ≤ Nat.card M * 2^(a*a/c)

theorem pure_vanish (l:J→Dual.Char (Cell m D s v I F a a n))
    (hf:Function.Injective (probes T l (a+1)))
    (y:J→Line) (hy:IntegralRow l (put ∘ y))
    (he:2*e<a) (ht:t≤a)
    (hc:Credit (Cell m D s v I F a a n) a (Fintype.card J) (4*(t+1))) (j:J) :
    PadicInt.toZModPow e (coeff t (y j))=0 := by
  by_contra h
  have hp:=pure_price l hf y hy (by omega:e≤a) h
  have h0:0<Nat.card (Cell m D s v I F a a n):=by
    by_contra h0
    unfold Credit at hc
    rw [Nat.eq_zero_of_not_pos h0,zero_mul] at hc
    exact (by positivity:(0:ℕ)<(2^a)^(Fintype.card J*(a+1))).not_ge hc
  rw [←pow_mul] at hp
  exact (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) (area he ht)) h0).not_ge (hp.trans hc)

end ReciprocalSums.DescentCohomology.Scarcity
end

/-! All genuine integral rows form a submodule. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Artin
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual
open scoped Classical
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n:ℕ} {J:Type} [Fintype J]
local notation "P" => Cell m D s v I F a b n

theorem digit_product (x:P) (z r:ℤ_[2]) :
    digitAct x (z*r)=(PadicInt.toZModPow a z).val • digitAct x r := by
  let : Module (ZMod (2^a)) P:=AddCommGroup.zmodModule killed
  change PadicInt.toZModPow a (z*r) • x =
    (PadicInt.toZModPow a z).val • (PadicInt.toZModPow a r • x)
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^a)),ZMod.natCast_zmod_val,map_mul,mul_smul]

theorem paired_scaled (l:Dual.Char P) (x:P) (z:ℤ_[2]) (w:Sheet) :
    paired l x (C (C z)*w)=(PadicInt.toZModPow a z).val • paired l x w := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C (C z)*w)))))=
      (PadicInt.toZModPow a z).val • (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i w))))
  simp only [coeff_C_mul,digit_product,map_nsmul,Finset.smul_sum]

theorem paired_null (l:Dual.Char P) (w:Sheet) : paired l (0:P) w=0 := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) (0:P))) (coeff j (coeff i w))))=0
  simp [digitAct_val]

theorem slide_commute (x:P) (i:ℕ) : (T^i) (U x)=U ((T^i) x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,commute]

theorem paired_slide (l:Dual.Char P) (x:P) (w:Sheet) :
    paired l x (C X*w)=paired l (U x) w := by
  change (∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
    l (digitAct ((U^j) ((T^i) x)) (coeff j (coeff i (C X*w)))))=
      ∑ i∈Finset.range (b+1), ∑ j∈Finset.range (n+1),
        l (digitAct ((U^j) ((T^i) (U x))) (coeff j (coeff i w)))
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Finset.sum_range_succ',Finset.sum_range_succ (n:=n),slide_commute]
  have hu:(U^n) (U ((T^i) x))=0:=by
    rw [←mul_apply_eq_comp,←pow_succ,u_zero];rfl
  simp only [coeff_C_mul,coeff_zero_X_mul,coeff_succ_X_mul,map_zero,hu,
    digitAct_val,smul_zero,add_zero,pow_succ,mul_apply_eq_comp]

theorem paired_high (l:Dual.Char P) (x:P) (w:Sheet) :
    paired l x ((C X)^(n+1)*w)=0 := by
  have h (d:ℕ) (y:P) : paired l y ((C X)^d*w)=paired l ((U^d) y) w:=by
    induction d generalizing y with
    | zero => rw [pow_zero,one_mul,pow_zero];rfl
    | succ d ih => rw [pow_succ',mul_assoc,paired_slide,ih,pow_succ,mul_apply_eq_comp]
  rw [h,u_zero]
  exact paired_null l w

variable {l:J→Dual.Char (Cell m D s v I F a b n)} {w:J→Sheet}

theorem IntegralRow.scalar (hw:IntegralRow l w) (d:Sheet) :
    IntegralRow l (fun j=>d*w j):=by
  have low (k:ℕ) (x:P) (hk:(U^k) x=0) (r:PowerSeries ℤ_[2]) :
      ∑j,paired (l j) x (C r*w j)=0:=by
    induction k generalizing x r with
    | zero =>
      have hx:x=0:=by simpa using hk
      simp only [hx,paired_null,Finset.sum_const_zero]
    | succ k ih =>
      have hi:(U^k) (U x)=0:=by rw [←mul_apply_eq_comp,←pow_succ]; exact hk
      rw [eq_X_mul_shift_add_const r]
      simp only [map_add,map_mul,add_mul,mul_assoc,paired_slide,paired_scaled,
        Finset.sum_add_distrib,←Finset.smul_sum]
      rw [ih (U x) hi,hw,smul_zero,add_zero]
  have high (k:ℕ) (x:P) (hk:(T^k) x=0) (r:Sheet) :
      ∑j,paired (l j) x (r*w j)=0:=by
    induction k generalizing x r with
    | zero =>
      have hx:x=0:=by simpa using hk
      simp only [hx,paired_null,Finset.sum_const_zero]
    | succ k ih =>
      have hi:(T^k) (T x)=0:=by rw [←mul_apply_eq_comp,←pow_succ]; exact hk
      rw [eq_X_mul_shift_add_const r]
      simp only [add_mul,mul_assoc,map_add,paired_step,Finset.sum_add_distrib]
      rw [ih (T x) hi,low (n+1) x (by rw [u_zero];rfl),add_zero]
  exact fun x=>high (b+1) x (by rw [t_zero];rfl) d

theorem IntegralRow.combine (A:Matrix J J Sheet) (ha:∀j,IntegralRow l (A j))
    (c:J→Sheet) : IntegralRow l (c ᵥ* A) := by
  intro x
  simp only [vecMul,dotProduct,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _=>(ha j).scalar (c j) x

theorem IntegralRow.decompose (hw:IntegralRow l w)
    {r q h:J→Sheet} (hq:IntegralRow l q)
    (he:∀j,w j=q j+r j+(C X)^(n+1)*h j) : IntegralRow l r:=by
  intro x
  have hg:=hw x
  simp only [he,map_add,paired_high,add_zero,Finset.sum_add_distrib,hq x,zero_add] at hg
  exact hg

end ReciprocalSums.DescentCohomology.Artin
end

/-! Horner division on unrestricted genuine relation matrices.
The quotient is integral. The remainder lies in the T-axis ring and the
discarded part vanishes past the measured U-precision. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Scarcity
open ReciprocalSums.Selmer (Γ)
open ReciprocalSums.ResidualRepresentations ReciprocalSums.TameSymbols PowerSeries Matrix
open ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Artin
open scoped Classical
variable {K:Type} [Field K] {m D:K} {s v:Γ K→ℕ} {I:Set (Γ K)} {F:K→+*ℚ_[2]}
  {a b n e t:ℕ} {J:Type} [Fintype J] [DecidableEq J]

def drop (w:Sheet) : Sheet:=PowerSeries.mk fun i=>PowerSeries.mk fun j=>coeff (j+1) (coeff i w)

theorem split_U (w:Sheet) : w=C X*drop w+put (tip w):=by
  apply PowerSeries.ext
  intro i
  rw [map_add,coeff_C_mul,drop,coeff_mk,put,tip,coeff_map,coeff_map]
  exact eq_X_mul_shift_add_const _

abbrev Grid (J:Type) := Matrix J J Sheet
abbrev Axis (J:Type) := Matrix J J Line

def Pencil (A:Axis J) : Grid J:=(C X : Sheet) • 1 - put.mapMatrix A

theorem sheet_pencil (A:Matrix J J (ZMod 2)) (g k:J→J × Fin (b+1)→ℕ) :
    ∃A':Axis J,sheet A g k=Pencil A' := by
  refine ⟨Matrix.of (fun i j=>((A i j).val:Line)+
    (2 * (∑ p:Fin (b+1),(g i (j,p):Line)*X^p.val)+
      X * ∑ p:Fin (b+1),(k i (j,p):Line)*X^p.val)),?_⟩
  apply Matrix.ext
  intro i j
  simp only [sheet,Pencil,rowSeries,Matrix.sub_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,Matrix.of_apply,put,map_add,map_natCast,map_ofNat,map_mul,map_sum,
    PowerSeries.map_X,map_pow]

theorem eliminate (A:Axis J) (R:Axis J) :
    put.mapMatrix R * Pencil A + put.mapMatrix (R*A)=(C X:Sheet) • put.mapMatrix R := by
  rw [Pencil,mul_sub,mul_smul_comm,mul_one,map_mul,sub_add_cancel]

theorem compress (A:Axis J) (N:ℕ) (W:Grid J) :
    ∃(Q:Grid J)(R:Axis J)(H:Grid J), W=Q*Pencil A + put.mapMatrix R + (C X:Sheet)^N • H:=by
  induction N generalizing W with
  | zero => exact ⟨0,0,W,by simp⟩
  | succ n ih =>
    have hw:W=(C X:Sheet) • W.map drop+put.mapMatrix (tip.mapMatrix W):=by
      apply Matrix.ext
      intro i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.map_apply,
        RingHom.mapMatrix_apply]
      exact split_U _
    obtain ⟨Q,R,H,hq⟩:=ih (W.map drop)
    refine ⟨(C X:Sheet) • Q + put.mapMatrix R,R*A+tip.mapMatrix W,H,?_⟩
    calc
      W = (C X:Sheet) • (Q*Pencil A + put.mapMatrix R + (C X:Sheet)^n • H)
        + put.mapMatrix (tip.mapMatrix W) := by conv_lhs => rw [hw,hq]
      _ = _ := by
        rw [smul_add,smul_add,smul_smul,←pow_succ',map_add,add_mul,
          smul_mul_assoc,←eliminate A R]
        abel

theorem charged (A:Matrix J J (ZMod 2)) (g k:J→J × Fin (b+1)→ℕ)
    (l:J→Dual.Char (Cell m D s v I F a b n))
    (hr:Resolves A g k l) (W:Grid J) (hw:∀i,IntegralRow l (W i)):
    ∃(Q:Grid J)(R:Axis J)(H:Grid J), W=Q*sheet A g k+put.mapMatrix R+(C X:Sheet)^(n+1) • H ∧
      ∀i,IntegralRow l (put ∘ R i):=by
  obtain ⟨A',ha⟩:=sheet_pencil A g k
  obtain ⟨Q,R,H,h⟩:=compress A' (n+1) W
  rw [←ha] at h
  refine ⟨Q,R,H,h,fun i=>?_⟩
  have hQ:=IntegralRow.combine (sheet A g k) (sheet_relation l hr) (Q i)
  apply (hw i).decompose (h:=H i) hQ
  intro j
  rw [h]
  rfl

/-- A finite-level comparison preserving every usable coefficient of the
original integral strict relation matrix before reducing to any field. -/
theorem local_comparison (A:Matrix J J (ZMod 2)) (g k:J→J × Fin (a+1)→ℕ)
    (l:J→Dual.Char (Cell m D s v I F a a n)) (hr:Resolves A g k l)
    (W:Grid J) (hw:∀i,IntegralRow l (W i)) :
    ∃Q:Grid J,∀(i j:J)(t u e:ℕ), 2*e<a → t≤a → u≤n →
      Credit (Cell m D s v I F a a n) a (Fintype.card J) (4*(t+1)) →
      PadicInt.toZModPow e (coeff u (coeff t (W i j))) =
        PadicInt.toZModPow e (coeff u (coeff t ((Q*sheet A g k) i j))) := by
  obtain ⟨Q,R,H,h,hR⟩:=charged A g k l hr W hw
  refine ⟨Q,?_⟩
  intro i j t u e he ht hu hc
  have hc₀:=pure_vanish l hr.1 (R i) (hR i) he ht hc j
  have hx:coeff u (coeff t (((C X:Sheet)^(n+1) • H) i j))=0:=by
    rw [Matrix.smul_apply,smul_eq_mul,←map_pow,coeff_C_mul]
    exact X_pow_dvd_iff.mp (dvd_mul_right _ _) u (by omega)
  have hy:PadicInt.toZModPow e (coeff u (coeff t (put.mapMatrix R i j)))=0:=by
    change PadicInt.toZModPow e (coeff u (coeff t (put (R i j))))=0
    rw [put,coeff_map,coeff_C]
    split
    · exact hc₀
    exact map_zero _
  rw [h,Matrix.add_apply,Matrix.add_apply]
  simp only [map_add,hx,map_zero,hy,add_zero]

end ReciprocalSums.DescentCohomology.Scarcity
end

/-! No extra integral limiting row unless a fixed fraction
of the two-dimensional strict volume is lost. This is a disjunction,
not an assertion that the independent arithmetic lower bound holds. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Scarcity
open ReciprocalSums.DescentCohomology.Artin ReciprocalSums.DescentCohomology.Wires ReciprocalSums.DescentCohomology.Relative ReciprocalSums.DescentCohomology.Geometry
open ReciprocalSums.DescentCohomology.Nine ReciprocalSums.DescentCohomology.Dual ReciprocalSums.DescentCohomology.Limit
open PowerSeries Matrix ReciprocalSums.TameSymbols ReciprocalSums.ResidualRepresentations ReciprocalSums.Selmer ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.Primary ReciprocalSums.OnePlace ReciprocalSums.TateModule
open ReciprocalSums.EllipticCurves Filter NumberField Ideal IsLocalRing
open ReciprocalSums.EllipticCurves.Center (cutField cutGroup CompanionData)
open ReciprocalSums.QuadraticOrders ReciprocalSums.DescentCohomology.Stage
open PowerSeries.WithPiTopology
open scoped Classical Topology PowerSeries.WithPiTopology

variable {d:ℕ} {B W:Mat d}

theorem finite_gap (hn:¬∃Q:Mat d,W=Q*B) :
    ∃n:ℕ,∀Q:Mat d,¬Fold n n n W (Q*B) := by
  by_contra! h
  choose q hq using h
  let V:=Ultrafilter.of (atTop:Filter ℕ)
  have hV:(V:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  obtain ⟨Q,hQ⟩:=Limit.compact V q
  have hQB:Tendsto (fun i=>q i * B) V (𝓝 (Q*B)):=hQ.mul tendsto_const_nhds
  apply hn
  refine ⟨Q,?_⟩
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro t
  apply PowerSeries.ext
  intro u
  apply PadicInt.ext_of_toZModPow.mp
  intro e
  obtain ⟨k,hf,hk⟩:=((freeze hQB e t u).and
    ((eventually_ge_atTop (e+t+u)).filter_mono hV)).exists
  have hi:=hq k i j t u (by omega) (by omega)
  apply Eq.trans _ (hf i j t u le_rfl le_rfl)
  rw [←PadicInt.cast_toZModPow e k (by omega),
    ←PadicInt.cast_toZModPow e k (by omega) (coeff u (coeff t ((q k*B) i j))),hi]

theorem lower_credit {M:Type} {a c c':ℕ} (hc:Credit M a d c) (hp:0<c') (hl:c'≤c) :
    Credit M a d c' := by
  apply hc.trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left hl hp)

variable {K:IntermediateField ℚ AA} {m:ℚ} {S:Finset ℕ}
  {ρ:Γ K→*K.fixingSubgroup}
  {θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic}
  {r:ℕ} {F:K→+*ℚ_[2]}

abbrev Size (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic)
    (r:ℕ) (ψ:K.fixingSubgroup→*Digit (height r)) (F:K→+*ℚ_[2]) : ℕ :=
  let a:=cutSize r
  Nat.card (Leaf (m:K) (-1) (qθ ρ θ r) (ψ.comp ρ) (outside ρ r S) F a a (16*a))

def Large (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (r d c:ℕ) (B:Mat d) (R:Set (Mat d)) : Prop :=
  ∃ψ:K.fixingSubgroup→*Digit (height r), AtMatrix K m r S ρ θ ψ F d B R ∧
    (2^cutSize r)^(d*(cutSize r+1)) ≤ Size m S ρ θ r ψ F * 2^(cutSize r*cutSize r/c)

theorem from_stage {R:Set (Mat d)} {n:ℕ}
    (h:Large m S ρ θ F r d (4*(n+1)) B R)
    (ha:2*n<cutSize r) (hw:W∈R) : ∃Q:Mat d,Fold n n n W (Q*B):=by
  obtain ⟨ψ,hstage,hc⟩:=h
  obtain ⟨_,_,e,l,g,k,_,hr,hB,_,_,hR,_⟩:=hstage
  rw [hR] at hw
  rw [hB]
  obtain ⟨Q,hq⟩:=local_comparison _ _ _ l hr W hw
  refine ⟨Q,?_⟩
  intro i j t u ht hu
  apply hq i j t u n ha (by omega) (by omega)
  rw [Fintype.card_fin]
  apply lower_credit (c:=4*(n+1)) _ (by omega) (by omega)
  exact hc

variable {ι:Type} {V:Ultrafilter ι} {p:ι→ℕ}
    {B₀ W₀:ι→Mat d} {R:ι→Set (Mat d)}

theorem divide_or_loss (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hB:Tendsto B₀ V (𝓝 B)) (hW:Tendsto W₀ V (𝓝 W)) (h:∀ᶠ i in V,W₀ i∈R i) :
    (∃Q:Mat d,W=Q*B) ∨
    ∃c:ℕ,0<c ∧ ∀ᶠ i in V,∀ψ:K.fixingSubgroup→*Digit (height (p i)),
      AtMatrix K m (p i) S ρ θ ψ F d (B₀ i) (R i) →
        Size m S ρ θ (p i) ψ F * 2^(cutSize (p i)*cutSize (p i)/c) <
          (2^cutSize (p i))^(d*(cutSize (p i)+1)) := by
  by_cases hh:∃Q:Mat d,W=Q*B
  · exact .inl hh
  obtain ⟨n,hn⟩:=finite_gap hh
  have chooseQ (i:ι) : ∃Q:Mat d,Large m S ρ θ F (p i) d (4*(n+1)) (B₀ i) (R i) →
      2*n<cutSize (p i) → W₀ i∈R i → Fold n n n (W₀ i) (Q*B₀ i) := by
    by_cases he:∃Q:Mat d,Fold n n n (W₀ i) (Q*B₀ i)
    · exact ⟨he.choose,fun _ _ _=>he.choose_spec⟩
    exact ⟨0,fun hl ha hw=>False.elim (he (from_stage hl ha hw))⟩
  choose q hq using chooseQ
  obtain ⟨Q,hQ⟩:=Limit.compact V q
  refine Or.inr ⟨4*(n+1),by omega,?_⟩
  filter_upwards [h,hp.eventually (eventually_gt_atTop (2*n)),
    freeze hW n n n,freeze (hQ.mul hB) n n n] with i hi ha hw hb
  intro ψ hψ
  by_contra! hc
  have hr:=hq i ⟨ψ,hψ,hc⟩ ha hi
  apply hn Q
  intro j k u v hu hv
  exact ((hw j k u v hu hv).symm.trans (hr j k u v hu hv)).trans (hb j k u v hu hv)

def FullMinors (V:Ultrafilter ι) (R:ι→Set (Mat d)) : Set Sheet :=
  {y | ∃(Z:ι→Mat d) (L:Mat d), (∀ᶠ i in V,Z i ∈ R i) ∧ Tendsto Z V (𝓝 L) ∧ y=L.det}

theorem fitting_or_loss (m:ℚ) (S:Finset ℕ) (ρ:Γ K→*K.fixingSubgroup)
    (θ:K.fixingSubgroup→*ReciprocalSums.OnePlace.Dyadic) (F:K→+*ℚ_[2])
    (hp:Tendsto (fun i=>cutSize (p i)) V atTop)
    (hB:Tendsto B₀ V (𝓝 B)) (hr:∀ᶠ i in V,B₀ i∈R i) :
    Ideal.span (FullMinors V R)=Ideal.span {B.det} ∨
    ∃c:ℕ,0<c ∧ ∀ᶠ i in V,∀ψ:K.fixingSubgroup→*Digit (height (p i)),
      AtMatrix K m (p i) S ρ θ ψ F d (B₀ i) (R i) →
        Size m S ρ θ (p i) ψ F * 2^(cutSize (p i)*cutSize (p i)/c) <
          (2^cutSize (p i))^(d*(cutSize (p i)+1)) := by
  apply or_iff_not_imp_right.mpr
  intro hn
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro y ⟨Z,L,hZ,hL,rfl⟩
    obtain ⟨Q,hQ⟩:=(divide_or_loss m S ρ θ F hp hB hL hZ).resolve_right hn
    rw [hQ,Matrix.det_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
  apply Ideal.span_mono
  exact Set.singleton_subset_iff.mpr ⟨B₀,B,hr,hB,rfl⟩

end ReciprocalSums.DescentCohomology.Scarcity
end
