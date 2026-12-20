import ReciprocalSums.CMForms.CMFirm
import ReciprocalSums.CMForms.CMFixedLevel
import ReciprocalSums.Diophantine.Periods
import ReciprocalSums.Diophantine.OldProjection

/-! Geometric nonzero transfer test at the chosen fixed
height, for all later enlargements and arbitrary division points. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
open AxisPair Tate Velu ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {r n N q k:ℕ} {F:Form r N}
  {o:Oriented A F} {π:A→+*ZMod N} {H J:AddSubgroup A}
  {ιc:AA→+*ℂ} {M:Model} {m:ℚ} {L D:PeriodPair} {T S:Tables ιc N}
  {c:ℂ} {χ:Quad ℚ}

open ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.TateModule Filter
open _root_.ReciprocalSums.EllipticCurves.Derivative.Distribution
open ReciprocalSums.EllipticCurves.Horizontal
variable {τ:Γ ℚ} {U:Axes (Geom m)} {d:ℤ}
  {ψ:cutGroup χ→*ReciprocalSums.OnePlace.Dyadic}
  [IsDedekindDomain A] {e:A→+*ℤ_[2]} {P:Reps A N q}
  {I J₁ J₂:Type} {K:ℕ} {ε:ℚ}
attribute [local instance] Row.comm Row.finite


namespace Row

variable (x : Row U τ ψ o e π P ιc M d k n)

theorem fixed (g:cutGroup χ) (hg:g∈x.Δ.π.ker) :
    move m g x.body=x.body := by
  rw [x.kernel] at hg
  rw [body,map_zsmul]
  exact congrArg (fun v:Geom m=>d • v) (move_value M m (hg x.j))

theorem antipode (hp:Function.Surjective ψ) (hk:k≤n) :
    ¬IsOfFinAddOrder (twinPoint x.Δ x.w x.body x.s) := by
  obtain ⟨g,hg⟩ := hp (Multiplicative.ofAdd (2^(n-k)))
  have ht : (ψ g).toAdd=2^(n-k) := by rw [hg];rfl
  have hh : ¬IsOfFinAddOrder
      (chunk x.Δ x.w x.body x.s-move m g (chunk x.Δ x.w x.body x.s)) :=
    x.witness.2.1 g ht
  rw [drift x.fixed,x.eval,ht,←pow_add,Nat.add_sub_of_le hk,
    map_pow,map_ofNat,add_comm (2^n)] at hh
  exact hh

abbrev Crop (a:I→ℕ) (v:I→J₁→Derivative.Place χ) :=
  Packet U a (fun _=>x.Δ) v (fun i=>x.face (v i))

variable {a:I→ℕ} {v:I→J₁→Derivative.Place χ}

theorem empty_descent (pack:x.Crop a v) (i:I) :
    Descent x.body (pack.Q ∅ i) (a i) x.Δ.π.ker (pack.C ∅ i) := by
  have h := pack.descent ∅ i
  simpa only [derived,indices,Finset.toList_empty,List.map_nil,Derivative.product,x.face_empty] using h

def Unshaken (b:ℕ) (pack:x.Crop a v) : Prop :=
  ∀ i:I,b≤a i → ∀Z:Geom m,(2^b:ℕ) • Z=0 →
  ∃g:x.Δ.π.ker,(2^(a i-b)*4:ℕ) • twinPart x.Δ x.w (pack.C ∅ i) x.s g.val≠
    move m g.val Z-Z

theorem foundation (s:Sample K ε m) (hp:Function.Surjective ψ) (hk:k≤n) :
    ∃b:ℕ,∀{I J:Type} {a:I→ℕ} {v:I→J→Derivative.Place χ}
      (pack:x.Crop a v), x.Unshaken b pack := by
  obtain ⟨b,hb⟩ := stone s.gates.1.ne' s.gates.2.1.ne x.fixed
    (x.antipode hp hk) (show 0<(4:ℕ) by decide)
  refine ⟨b,?_⟩
  intro I J a v pack i hi
  exact hb _ hi _ _ (x.empty_descent pack i)

theorem furnished [NeZero N] (s:Sample K ε m) (hr:RealBase m U χ τ)
    (hp:Function.Surjective ψ) (hk:k≤n) (hpr:0<r) (hχ:Cuts (-(r:ℚ)) χ) :
    ∃b:ℕ,∀{I:Type} (a:I→ℕ), (∀i,2≤a i) →
      ∃v:I→ℕ→Derivative.Place χ, (∀i,StrictMono (fun t=>(v i t).q)) ∧
        Tilled (fun _=>x) a v ∧ Nonempty (x.Crop a v) ∧
        ∀pack:x.Crop a v, x.Unshaken b pack := by
  obtain ⟨b,hb⟩ := x.foundation s hp hk
  refine ⟨b,?_⟩
  intro I a ha
  obtain ⟨v,hv,ht,hc⟩ := tilled_exists (fun _=>x) s hr hpr hχ ha
  exact ⟨v,hv,ht,hc,hb⟩

end Row
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! Integrality of the signed coefficient selector. A fibre weight is
a character *after* specializing X, even if the conductor is fixed
while only the Kummer precision tends to infinity. -/
noncomputable section
set_option autoImplicit false
namespace ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
open ReciprocalSums.EllipticCurves.Horizontal Polynomial
open scoped Classical
variable {n : ℕ}

abbrev RingAt (n:ℕ) := RootRing ℤ_[2] n
abbrev coord (n:ℕ) := character ℤ_[2] n
abbrev IndexAt (n:ℕ) := ZMod (2^(n+1))

def select (n:ℕ) : RingAt n →ₗ[ℤ_[2]] ℤ_[2] :=
  (Polynomial.leval (-1)).comp (AdjoinRoot.modByMonicHom (shift_monic ℤ_[2] n))

theorem select_early {j:ℕ} (hj:j<2^n) :
    select n (coord n ^ j) = if j=0 then 1 else 0 := by
  let f : Polynomial ℤ_[2] := (1+X)^j
  have he : coord n ^ j = AdjoinRoot.mk (shift ℤ_[2] n) f := by
    rw [show f=(1+X)^j from rfl,map_pow,map_add,map_one,AdjoinRoot.mk_X]
    rfl
  have hd : f.degree < (shift ℤ_[2] n).degree := by
    have hu : f.Monic := (show (1+X:Polynomial ℤ_[2]).Monic by
      simpa [add_comm] using monic_X_add_C (1:ℤ_[2])).pow _
    rw [degree_eq_natDegree hu.ne_zero,degree_eq_natDegree (shift_monic ℤ_[2] n).ne_zero,
      shift_degree,show f.natDegree=j by rw [show f=(1+X)^j from rfl,
        natDegree_pow,add_comm (1:Polynomial ℤ_[2])];simp]
    exact_mod_cast hj
  rw [he,select,LinearMap.comp_apply,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff (shift_monic ℤ_[2] n)).mpr hd]
  change eval (-1) f=_
  by_cases h:j=0
  · simp [h,f]
  · simp [f,h,zero_pow h]

theorem select_any {j:ℕ} (hj:j<2^(n+1)) :
    select n (coord n ^ j) =
      (if j=0 then 1 else 0) - (if j=2^n then 1 else 0) := by
  rcases lt_or_ge j (2^n) with h|h
  · rw [select_early h,ite_eq_right h.ne,sub_zero]
  · have hn : 0<2^n := by positivity
    rw [pow_succ] at hj
    have he : coord n ^ j= -(coord n ^ (j-2^n)) := by
      calc
        _ = coord n ^ (2^n+(j-2^n)) := by rw [Nat.add_sub_of_le h]
        _ = _ := by rw [pow_add,show coord n ^ (2^n) = -1 from half_period ℤ_[2] n,
          neg_one_mul]
    rw [he,map_neg,select_early (show j-2^n<2^n by omega),ite_eq_right (show j≠0 by omega),
      zero_sub]
    by_cases hh:j=2^n
    · simp [hh]
    · simp [hh,show j-2^n≠0 by omega]

theorem full (n:ℕ) : coord n ^ (2^(n+1))=1 := by
  rw [pow_succ,pow_mul,show coord n ^ (2^n) = -1 from half_period ℤ_[2] n]
  norm_num

def readAt (s:IndexAt n) : RingAt n →ₗ[ℤ_[2]] ℤ_[2] :=
  (select n).comp (LinearMap.mul ℤ_[2] (RingAt n) (coord n ^ (-s).val))

theorem read_power (s t:IndexAt n) :
    readAt s (coord n ^ t.val) =
      (if t=s then 1 else 0) - (if t=s+2^n then 1 else 0) := by
  have ha : coord n ^ (t-s).val=coord n ^ (-s).val*coord n ^ t.val := by
    rw [sub_eq_add_neg,add_comm t]
    exact map_mul (cyclic (full n)) (Multiplicative.ofAdd (-s)) (Multiplicative.ofAdd t)
  have hz : (t-s).val=0 ↔ t=s := by rw [ZMod.val_eq_zero,sub_eq_zero]
  have hp : (t-s).val=2^n ↔ t=s+2^n := by
    have hv : (2^n:IndexAt n).val=2^n := by
      rw [←show (↑(2^n:ℕ):IndexAt n)=2^n by simp,ZMod.val_natCast,Nat.mod_eq_of_lt]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    rw [←hv,(ZMod.val_injective _).eq_iff,sub_eq_iff_eq_add,add_comm _ s]
  change select n (coord n ^ (-s).val*coord n ^ t.val)=_
  rw [←ha,select_any (t-s).val_lt]
  simp only [hz,hp]

theorem read_weight (s t:IndexAt n) (b:ℤ_[2]) :
    readAt s (coord n ^ t.val * AdjoinRoot.of (shift ℤ_[2] n) b)=
      (if t=s then b else 0) - (if t=s+2^n then b else 0) := by
  rw [mul_comm,←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,map_smul,read_power]
  split_ifs <;> simp

end ReciprocalSums.EllipticCurves.Derivative.Distribution.Fixed
end
