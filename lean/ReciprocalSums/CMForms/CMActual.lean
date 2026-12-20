import ReciprocalSums.CMForms.CMAbelian
import ReciprocalSums.CMForms.CMTowerProof
import ReciprocalSums.KummerTheory.Descent

/-! The actual maximal-abelian constraint at the pair
of j-coordinates used by the landing map.  This is the true closed
commutator group, not a permutation group on a label set.
No reciprocity or existence of a non-torsion modular image is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] {p N n q k:ℕ} [Fact p.Prime] {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ} {ιc:AA→+*ℂ} {m:ℚ}

theorem expand_principal (h:Principal o L) (hk:0<k) (hH:∀x:A,(k:A)*x∈H) :
    ∃ P:PeriodPair, Between L P k ∧
      cusp P.lattice.toAddSubgroup=cusp (H.map o.i.toAddMonoidHom) := by
  have hc : (k:ℂ)≠0 := Nat.cast_ne_zero.mpr hk.ne'
  obtain ⟨M,hM⟩ := Lambda.period o (T:=H) (n:=(k:ℤ)) (by exact_mod_cast hk)
    (by simpa only [Int.cast_natCast,mul_one] using hH 1)
    (by simpa only [Int.cast_natCast] using hH o.root)
  let P := pull M (k:ℂ) hc
  have hP : ∀z:ℂ, (k:ℂ)*z∈M.lattice ↔ z∈P.lattice := pull_iff M hc
  have hs : scale (k:ℂ) P.lattice.toAddSubgroup=H.map o.i.toAddMonoidHom := by
    apply AddSubgroup.ext
    intro z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact (hM _).mp ((hP _).mpr hw)
    intro hz
    exact ⟨z/k,(hP _).mp (by rw [mul_div_cancel₀ _ hc];exact (hM _).mpr hz),
      mul_div_cancel₀ _ hc⟩
  refine ⟨P,⟨?_,?_⟩,by rw [←hs,cusp_scale _ hc]⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := (h _).mp hz
    apply (hP _).mp
    apply (hM _).mpr
    refine ⟨_,hH x,?_⟩
    change o.i ((k:A)*x)=(k:ℂ)*o.i x
    rw [map_mul,map_natCast]
  · intro z hz
    rw [nsmul_eq_mul]
    obtain ⟨y,_,hy⟩ := (hM _).mp ((hP _).mpr hz)
    exact (h _).mpr ⟨y,hy⟩

theorem subgroup_j (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k) (hH:∀x:A,(k:A)*x∈H)
    (w:cutGroup χ) (hw:w∈(commutator (cutGroup χ)).topologicalClosure) :
    w.val (Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹) := by
  obtain ⟨P,b₀,hP⟩ := expand_principal h hk hH
  obtain ⟨R⟩ := motion h B hp hχ 1
  obtain ⟨T⟩ := R.factor hk
  obtain ⟨Q,r⟩ := T.passage b₀
  obtain ⟨x,hx,_⟩ := r.common
  have he := killed_by_derived χ x (commute_at h B hp hχ hk b₀ hx) w hw
  rw [←hP,←hx,←map_inv₀,Function.leftInverse_invFun ιc.injective (x⁻¹),map_inv₀,he]

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]
    [Fintype (ClassGroup A)]

theorem principal_frame (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (ιc:AA→+*ℂ) :
    ∃ L:PeriodPair,∃a b:ℂ, Principal o L ∧ Nonempty (ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) := by
  let I : (Ideal A)⁰ := 1
  obtain ⟨a,b,_,_,mark,alg⟩ := Lambda.turn (o:=o) (S:=S) ho I
  refine ⟨Lambda.lat o I,a,b,?_,ReciprocalSums.ComplexMultiplication.Analytic.realize ιc mark alg⟩
  intro z
  rw [Lambda.lat_iff o I]
  constructor
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,by change x∈(1:Ideal A);simp,rfl⟩

variable [NeZero N]

theorem derived_both (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (D:Fibre e o n)
    (R:Reps A N q) (j:Disk A n)
    (w:cutGroup χ) (hw:w∈(commutator (cutGroup χ)).topologicalClosure) :
    w.val.toRingHom ∘ liftJ ιc (D.genuine π R j)=liftJ ιc (D.genuine π R j) := by
  obtain ⟨L,a,b,h,⟨B⟩⟩ := principal_frame o S ho ιc
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  let I := R.rep j.1
  let H := D.orbit I.val j.2
  let d := N*2^(n+2)
  let k := d*Ideal.absNorm I.val
  have hk : 0<k := Nat.mul_pos (Nat.mul_pos (NeZero.pos N) (by positivity))
    (Ideal.absNorm_pos_of_nonZeroDivisors I)
  have hs (x:A) (hx:x∈I.val) : (d:A)*x∈level π H := by
    unfold d
    rw [Nat.cast_mul,mul_assoc]
    constructor
    · rw [←nsmul_eq_mul]
      exact H.nsmul_mem (D.conductor_mem hx j.2) _
    change π ((N:A)*((↑(2^(n+2):ℕ):A)*x))=0
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  have ha (x:A) : (k:A)*x∈level π H := by
    unfold k
    rw [Nat.cast_mul,mul_assoc]
    exact hs _ (I.val.mul_mem_right x (Ideal.absNorm_mem I.val))
  have hb (x:A) : (k:A)*x∈H := (ha x).1
  funext i
  fin_cases i
  · exact subgroup_j h B hp hχ hk hb w hw
  exact subgroup_j h B hp hχ hk ha w hw

theorem in_abelian (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (D:Fibre e o n)
    (R:Reps A N q) (M:Model) (m:ℚ) (j:Disk A n) :
    AbelianAt χ (read ιc M m (D.genuine π R j)) := by
  intro w hw
  exact fixed_value M m (derived_both o S ho hχ ιc D R j w hw)

theorem in_abelian_changed (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (D:Fibre e o (n+1))
    (R:Reps A N q) (M:Model) (m:ℚ)
    (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)) (b:ℕ→ℤ) (s:List ℕ) (j:Disk A (n+1)) :
    AbelianAt χ (Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) s j) := by
  intro w hw
  exact fixed_operation (read ιc M m ∘ D.genuine π R)
    (fun d => in_abelian o S ho hχ ιc D R M m d w hw) τ b s j

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end
