import ReciprocalSums.Descent.SplitPrimes.Pack
import ReciprocalSums.Descent.Hecke
import ReciprocalSums.TraceDivisibility.Geom

/-! Conductor one, not the first dyadic layer. The CM table giving
the Hilbert trace uses complete ideals and their *same* oriented level
subideals. We prove rationality without assuming the orbit is full. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
open Tate Velu Return Return.Landing ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative ReciprocalSums.EllipticCurves.Good WeierstrassCurve
open scoped Classical nonZeroDivisors
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] {p N n q k:ℕ} {f:Form p N}
   {o:Oriented A f} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J:Ideal A} {L:PeriodPair} {a b:ℂ} {ιc:AA→+*ℂ} {m:ℚ} {c:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

theorem shift_ideal [Fact p.Prime] (T:R.Factor k) (r:R.PlaceAt J)
    (hc:o.i c=r.scale*T.c) (gen:Generator J k c) (hi:(k:A)∈I) :
    ∃x:AA, ιc x=(cusp (I.toAddSubgroup.map o.i.toAddMonoidHom))⁻¹ ∧
      ιc (g x)=(cusp ((J*I).toAddSubgroup.map o.i.toAddMonoidHom))⁻¹ := by
  refine transport_ideal T r hc (H:=I.toAddSubgroup) (V:=(J*I).toAddSubgroup)
    (fun x=>I.mul_mem_right x hi) ?_
  intro z
  refine ⟨gen.product z,?_⟩
  rintro ⟨u,hu,y,hy,rfl⟩
  apply (J*I).add_mem (Ideal.mul_mem_mul gen.mem hu)
  rw [mul_comm (k:A)]
  exact Ideal.mul_mem_mul hy hi

theorem up_cusp [Fact p.Prime] (T:R.Factor k) (r:R.PlaceAt J)
    (hc:o.i c=r.scale*T.c) (gen:Generator J k c) (hi:(k:A)∈I) :
    g (Function.invFun ιc ((cusp (I.toAddSubgroup.map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp ((J*I).toAddSubgroup.map o.i.toAddMonoidHom))⁻¹) := by
  obtain ⟨x,hx,he⟩ := shift_ideal T r hc gen hi
  rw [←hx,←he,Function.leftInverse_invFun ιc.injective x,
    Function.leftInverse_invFun ιc.injective (g x)]

variable [IsDedekindDomain A] [Fintype (ClassGroup A)] [NeZero N] [CharZero A]
    [Fact p.Prime] [Ring.HasFiniteQuotients A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A]

theorem algebraic (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ)
    {H:AddSubgroup A} (hk:0<k) (hH:∀x:A,(k:A)*x∈H) :
    AlgebraicAt ιc (point π o H) := by
  obtain ⟨L,a,b,h,⟨B⟩⟩ := principal_frame o S ho ιc
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  have hh (G:AddSubgroup A) (u:ℕ) (hu:0<u) (hg:∀x:A,(u:A)*x∈G) :
      ιc (Function.invFun ιc ((cusp (G.map o.i.toAddMonoidHom))⁻¹)) =
        (cusp (G.map o.i.toAddMonoidHom))⁻¹ := by
    obtain ⟨P,b₀,hP⟩ := expand_principal h hu hg
    obtain ⟨R⟩ := motion h B hp hχ 1
    obtain ⟨T⟩ := R.factor hu
    obtain ⟨Q,r⟩ := T.passage b₀
    obtain ⟨x,hx,_⟩ := r.common
    rw [←hP,←hx,←map_inv₀,Function.leftInverse_invFun ιc.injective (x⁻¹)]
  have hL (x:A) : (↑(k*N):A)*x∈level π H := by
    rw [Nat.cast_mul,mul_assoc]
    exact ⟨hH _,by simp⟩
  funext i
  fin_cases i
  · exact hh H k hk hH
  exact hh _ _ (Nat.mul_pos hk (NeZero.pos N)) hL

theorem orbit (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Reps A N q) (g:cutGroup χ) :
    ∃j:ClassGroup A,∀i:ClassGroup A,
      g.val.toRingHom ∘ liftJ ιc (CM.base π o P i) = liftJ ιc (CM.base π o P (j*i)) := by
  obtain ⟨L,a,b,h,⟨B⟩⟩ := principal_frame o S ho ιc
  have hp : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨R⟩ := motion h B hp hχ g
  obtain ⟨j,⟨r⟩⟩ := R.normalize_at P
  obtain ⟨k,hk,_,hi⟩ := same_modulus π P 0
  obtain ⟨T⟩ := R.factor hk
  obtain ⟨c,hc,gen⟩ := r.generator T
  refine ⟨j,fun i=>?_⟩
  have h₂ := up_cusp T r hc gen (hi i).2
  have h₁ := up_cusp T r hc gen (hi i).1
  have hc' := (P.hN j).mul_left (P.hN i)
  have eq : point π o ((P.rep j).val*(P.rep i).val).toAddSubgroup =
      CM.base π o P (j*i) := by
    refine point_eq π o (I:=P.rep j*P.rep i) hc' (P.hN _) ?_
    rw [map_mul,P.at_class,P.at_class,P.at_class]
  rw [←eq,CM.base,point,point,level_ideal π (P.hN _),level_ideal π hc']
  rw [←mul_assoc] at h₂
  funext s
  fin_cases s
  · exact h₁
  exact h₂

theorem fixed (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Reps A N q) (M:Model) (m:ℚ) :
    oldTrace π o P (read ιc M m) ∈ overQuadratic m χ := by
  intro g hg
  obtain ⟨j,hj⟩ := orbit o S ho hχ ιc P ⟨g,hg⟩
  change actHom m g (∑i,read ιc M m (CM.base π o P i)) = ∑i,read ιc M m (CM.base π o P i)
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun i _=>move_value M m (hj i))).trans
    (Equiv.sum_comp (Equiv.mulLeft j) (fun i=>read ιc M m (CM.base π o P i)))

theorem rational {K:ℕ} {ε:ℚ} (s:Sample K ε m) (hc:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (ιc:AA→+*ℂ) (P:Reps A N q) (M:Model) :
    ∃Q:Points m, ReciprocalSums.Selmer.base m Q=oldTrace π o P (read ιc M m) :=
  (ReciprocalSums.TraceDivisibility.geometric_equality s hc hχ _).mp (fixed o S ho hχ ιc P M m)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
