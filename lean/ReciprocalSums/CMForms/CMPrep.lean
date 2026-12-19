import ReciprocalSums.CMForms.CMConvey

/-! A whole ladder of CM lattices transforms with
one lift of the ideal generator. The modulus includes the norm
as a factor, not a unit modulo the auxiliary conductor. -/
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

open ReciprocalSums.ComplexMultiplication.Analytic.Transfer AxisPair.Ray
variable {I:Ideal A} {d y:A} {a t l:ℕ}

def Contains (H:AddSubgroup A) (a:ℕ) : Prop := ∀x:A,(a:A)*x∈H

theorem Contains.more (h:Contains H a) (hd:a∣k) : Contains H k := by
  obtain ⟨j,rfl⟩ := hd
  intro x
  rw [Nat.cast_mul,mul_assoc]
  exact h _

theorem Contains.level (h:Contains H a) (π:A→+*ZMod N) :
    Contains (level π H) (N*a) := by
  intro x
  refine ⟨h.more (dvd_mul_left a N) x,?_⟩
  change π ((↑(N*a:ℕ):A)*x)=0
  rw [map_mul,Nat.cast_mul,map_mul,map_natCast,ZMod.natCast_self,zero_mul,zero_mul]

theorem Contains.ladder (h:Contains H a) (y:A) (t:ℕ) :
    Contains (Detour.ladder H y t) (t*a) := by
  intro x
  rw [Nat.cast_mul,mul_assoc]
  exact Detour.ladder.contains y t (h x)

theorem regular_unit (hd:Generator I k d) (hI:Clean I N) (π:A→+*ZMod N)
    (hn:N∣k) : IsUnit (π d) := by
  obtain ⟨x,hx,he⟩ := hI.residue π
  obtain ⟨s,t,_,h⟩ := hd.full x hx
  rw [h,map_add,map_mul,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hn,
    zero_mul,add_zero] at he
  exact isUnit_of_mul_isUnit_left (show IsUnit (π d*π s) by rw [he];exact isUnit_one)

theorem ladder_advance (h:Contains H a) (hd:Generator I k d)
    (ht:t*a∣k) (y:A) :
    advance d I k (ladder H y t)=ladder (advance d I k H) (d*y) t := by
  obtain ⟨s,hs⟩ := ht
  have hmul (z:A) : (k:A)*z=(t:A)*((a:A)*s*z) := by rw [hs];push_cast;ring
  ext z
  constructor
  · intro hz
    obtain ⟨_,⟨i,x,hx,rfl⟩,u,hu,rfl⟩ := (Ray.step _ _ _ _ z).mp hz
    have ht' : (a:A)*s*u∈advance d I k H := by
      obtain ⟨b,c',hc',he⟩ := hd.full u hu
      refine (Ray.step _ _ _ _ _).mpr
        ⟨_,h ((s:A)*b),_,I.mul_mem_left ((a:A)*s) hc',?_⟩
      rw [he]
      ring
    refine ⟨i,d*x+(a:A)*s*u,(advance d I k H).add_mem (advance_mul I k d x hx) ht',?_⟩
    rw [hmul u]
    ring
  rintro ⟨i,u,hu,rfl⟩
  obtain ⟨x,hx,v,hv,rfl⟩ := (Ray.step _ _ _ _ u).mp hu
  exact (Ray.step _ _ _ _ _).mpr ⟨(i:A)*y+(t:A)*x,⟨i,x,hx,rfl⟩,_,I.mul_mem_left (t:A) hv,by ring⟩

theorem Primitive.advance [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
    (hy:Primitive H y t) (o:Oriented A F) (hi:I≠0) (h:Contains H a)
    (hd:Generator I (k*Ideal.absNorm I) d) (ht:t*a∣k) :
    Primitive (Ray.advance d I (k*Ideal.absNorm I) H) (d*y) t := by
  refine ⟨advance_mul I _ _ y hy.1,?_⟩
  intro q hq hqt z hz he
  obtain ⟨x,hx,u,_,rfl⟩ := (Ray.step _ _ _ _ _).mp hz
  obtain ⟨b,hb⟩ := cancel_generator o hi rfl hd (x:=y-(q:A)*x)
    (y:=(q:A)*u) (by linear_combination he)
  obtain ⟨s,hs⟩ := dvd_trans (mul_dvd_mul hqt (dvd_refl a)) ht
  rw [hs,Nat.cast_mul,Nat.cast_mul] at hb
  apply hy.2 q hq hqt _ (H.add_mem hx (h ((s:A)*b)))
  linear_combination hb

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! All divisor levels under one actual Galois element
have the same transformed primitive axis and the same transformed
ideal.  No Artin surjectivity assertion is involved. -/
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

open ReciprocalSums.ComplexMultiplication.Analytic.Transfer AxisPair.Ray ReciprocalSums.EllipticCurves.Good
variable [Fact r.Prime] {I V:Ideal A} {u:U n} {y d:A} {t a:ℕ} {g:GI}
  {s:Principal o L} {b b':ℂ} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L b b'}
  {R:Motion s B (ιc.comp g.toRingHom)}

theorem move_reading (T:R.Factor k) (r':R.PlaceAt I)
    (hc:o.i d=r'.scale*T.c) (hH:Contains H k) (h:Moves k d I H J) :
    g (Function.invFun ιc ((cusp (H.map o.i.toAddMonoidHom))⁻¹))=
      Function.invFun ιc ((cusp (J.map o.i.toAddMonoidHom))⁻¹) := by
  obtain ⟨x,hx,he⟩ := transport_ideal T r' hc hH h
  change ιc (g x)=_ at he
  rw [←hx,←he,Function.leftInverse_invFun ιc.injective x,
    Function.leftInverse_invFun ιc.injective (g x)]

theorem carry_both (T:R.Factor k) (r':R.PlaceAt I)
    (hc:o.i d=r'.scale*T.c) (hH:Contains H a) (hNk:N*a∣k) (hu:IsUnit (π d)) :
    g.toRingHom ∘ liftJ ιc (point π o H) =
      liftJ ιc (point π o (advance d I k H)) := by
  have h₀ := move_reading T r' hc (hH.more (dvd_trans (dvd_mul_left a N) hNk))
    (Ray.step H I d k)
  have h₁ := move_reading T r' hc ((hH.level π).more hNk)
    (advance_level I (dvd_trans (dvd_mul_right N a) hNk) hu)
  funext i
  fin_cases i
  · exact h₀
  exact h₁

variable [NeZero N] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]

def Tracks (ιc:AA→+*ℂ) (o:Oriented A F) (π:A→+*ZMod N) (g:GI)
    (H J:AddSubgroup A) (y w:A) (t:ℕ) : Prop :=
  ∀j:ℕ,j∣t → g.toRingHom ∘ liftJ ιc (point π o (ladder H y j)) =
      liftJ ιc (point π o (ladder J w j))

theorem sweep (δ:DyadicAt r π) (ho:r%8=7) (hχ:Cuts (-(r:ℚ)) χ)
    (hd:2∣N) (D:Fibre δ.e o n) (P:Reps A N q)
    (i:ClassGroup A) (u:U n) (ιc:AA→+*ℂ) (ht:0<t)
    (hy:Primitive (D.orbit (P.rep i).val u) y t)
    (g:cutGroup χ) :
    ∃ j:ClassGroup A,∃w:U n,∃y':A,
      Primitive (D.orbit ((P.rep j).val*(P.rep i).val) w) y' t ∧
      Tracks ιc o π g.val (D.orbit (P.rep i).val u)
        (D.orbit ((P.rep j).val*(P.rep i).val) w) y y' t := by
  obtain ⟨L,b,b',h,⟨B⟩⟩ := principal_frame o δ ho ιc
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  obtain ⟨R⟩ := motion h B hr hχ g
  obtain ⟨j,⟨r'⟩⟩ := R.normalize_at P
  let I := P.rep i
  let J := P.rep j
  let H := D.orbit I.val u
  let a := 2^(n+2)*Ideal.absNorm I.val
  let d := N*(t*a)
  let k := d*Ideal.absNorm J.val
  have hH : Contains H a := by
    intro x
    rw [show a=2^(n+2)*Ideal.absNorm I.val from rfl,Nat.cast_mul,mul_assoc]
    exact D.conductor_mem (I.val.mul_mem_right x (Ideal.absNorm_mem I.val)) u
  have hk : 0<k := Nat.mul_pos (Nat.mul_pos (NeZero.pos N) (Nat.mul_pos ht
    (Nat.mul_pos (by positivity) (Ideal.absNorm_pos_of_nonZeroDivisors I))))
    (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hn : N*(t*a)∣k := dvd_mul_right _ _
  have ha : t*a∣k := dvd_trans (dvd_mul_left _ _) hn
  have ht' : a∣k := dvd_trans (dvd_mul_left _ _) ha
  have h₂ : 2^(n+2)∣k := dvd_trans (dvd_mul_right _ _) ht'
  obtain ⟨T⟩ := R.factor hk
  obtain ⟨c,hc,hg⟩ := r'.generator T
  obtain ⟨w,hl,hw⟩ := hg.axes D ((P.hN j).smaller hd) h₂
  have hm : (k:A)∈I.val := by
    obtain ⟨l,he⟩ := dvd_trans (dvd_mul_left (Ideal.absNorm I.val) (2^(n+2))) ht'
    rw [he,Nat.cast_mul]
    exact I.val.mul_mem_right (l:A) (Ideal.absNorm_mem I.val)
  have hu := regular_unit hg (P.hN j) π (dvd_trans (dvd_mul_right _ _) hn)
  have he : advance c J.val k H=D.orbit (J.val*I.val) (w*u) := by
    ext x
    exact (Ray.step H J.val c k x).trans (hg.orbit D h₂ hl hw hm u x).symm
  refine ⟨j,w*u,c*y,?_,?_⟩
  · rw [←he]
    exact hy.advance o (nonZeroDivisors.ne_zero J.property) hH
      (k:=d) hg (dvd_mul_left _ _)
  intro s hs
  have hs' := mul_dvd_mul hs (dvd_refl a)
  have h₀ := carry_both T r' hc (hH.ladder y s)
    (dvd_trans (mul_dvd_mul (dvd_refl N) hs') hn) hu
  rw [ladder_advance hH hg (dvd_trans hs' ha),he] at h₀
  exact h₀

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end

/-! One finite exclusion for the actual source disk AND
all products of its representatives.  Fix the old level before
choosing the auxiliary primes; no uniformity in the level is used. -/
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

open ReciprocalSums.EllipticCurves.Good Filter
open _root_.ReciprocalSums.EllipticCurves.CM.RealSlope

variable {K:Type} [Field K] {ρ:ZI→+*K} {B t:ℕ}

theorem Grid.stability (h:Grid o H c L) (hu:Contains H t) (ht:¬q∣t) :
    ReciprocalSums.ComplexMultiplication.Norm.Stable q F.w L := by
  refine ⟨t,ht,?_⟩
  intro z hz
  obtain ⟨x,_,he⟩ := (h z).mp hz
  apply (h _).mpr
  refine ⟨_,hu (o.root*x),?_⟩
  rw [map_mul,map_natCast,map_mul,o.at_root,←he]
  ring

def Well (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (n q:ℕ) (ρ:ZI→+*K) (H:AddSubgroup A) : Prop :=
  Complete π H ∧ ∃(T:Tables ιc N) (c:ℂ),
    Native o π T c H ∧ Depth o n T.src ∧ Original q ρ F.w T

def Initial (o:Oriented A F) (π:A→+*ZMod N) (ιc:AA→+*ℂ)
    (n B:ℕ) (H:AddSubgroup A) : Prop :=
  ∀q:ℕ, [Fact q.Prime] → B<q → ¬q∣N →
    ∀(K:Type) [Field K] [CharP K q] (ρ:ZI→+*K),Well o π ιc n q ρ H

theorem Native.ready (h:Native o π T c H)
    (hh:Complete π H) (hd:Depth o n T.src) :
    ∀ᶠ B:ℕ in atTop, Initial o π ιc n B H := by
  obtain ⟨t,ht,hu⟩ := h.index
  obtain ⟨b,_,hal⟩ := initial_uniform {T.top.μ,T.bot.μ}
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop b] with B htB hbB
  intro q hq hB hn K _ _ ρ
  have h₀ : ¬q∣t := Nat.not_dvd_of_pos_of_lt ht (htB.trans_lt hB)
  have h₁ : ¬q∣(N*t) := fun he=>(hq.out.dvd_mul.mp he).elim hn h₀
  have hr := hal q (hbB.trans_lt hB) K ρ
  exact ⟨hh,T,c,h,hd,hr _ (by simp) T.top.nz T.top.no,
    hr _ (by simp) T.bot.nz T.bot.no,h.top.stability hu h₀,
    h.bot.stability (Contains.level hu π) h₁⟩

variable [NeZero N]
variable [Fact r.Prime] [IsDedekindDomain A] [CharZero A]
  [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]
  [Ring.HasFiniteQuotients A]

theorem seed_ideal (o:Oriented A F) (δ:DyadicAt r π)
    (ho:r%8=7) (hd:2∣N) (hf:Fans π) (ιc:AA→+*ℂ)
    (D:Fibre δ.e o (n+1)) (I:(Ideal A)⁰) (hi:Clean I.val N) (u:U (n+1)) :
    Complete π (D.orbit I.val u) ∧
    ∃T:Tables ιc N,Native o π T 1 (D.orbit I.val u) ∧ Depth o (n+1) T.src := by
  let H := D.orbit I.val u
  obtain ⟨y,v,hf'⟩ := fits D (J:=I) ho hd hi hf u
  refine ⟨⟨y,hf'.H.first,hf'.unit⟩,?_⟩
  obtain ⟨⟨L,hL,gL⟩,⟨P,hP,gP⟩,_⟩ :=
    Lambda.pair I δ ho (NeZero.pos N) hd D hi u
  have hn : (N:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let Q := pull L (N:ℂ) hn
  have hQ : Grid o (level π H) N Q := by
    intro z
    unfold Q
    rw [←pull_iff,hL]
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
  have hP' : Grid o H 1 P := by
    intro z
    rw [one_mul,hP]
    constructor
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
    · rintro ⟨x,hx,hx'⟩
      exact ⟨x,hx,hx'.symm⟩
  obtain ⟨C⟩ := dual_cover hP' hQ hf'.H hf'.L hf'.pos
  obtain ⟨X⟩ := ReciprocalSums.ComplexMultiplication.Analytic.realize ιc (WP.standard P) (gP (WP.standard P))
  obtain ⟨Y⟩ := ReciprocalSums.ComplexMultiplication.Analytic.realize ιc (WP.standard Q)
    (scaled_good gL hn (WP.standard Q))
  let T:Tables ιc N := ⟨P,Q,X,Y,C⟩
  have h : Native o π T 1 H := by
    refine ⟨one_ne_zero,hP',?_,2^(n+1+2)*Ideal.absNorm I.val,?_,?_⟩
    · rw [mul_one];exact hQ
    · exact Nat.mul_pos (by positivity) (Ideal.absNorm_pos_of_nonZeroDivisors I)
    intro x
    rw [Nat.cast_mul,mul_assoc]
    exact D.conductor_mem (I.val.mul_mem_right x (Ideal.absNorm_mem I.val)) u
  exact ⟨T,h,h.depth (Nat.le_of_dvd (NeZero.pos N) hd) D (hi.smaller hd) rfl⟩

theorem ready_family (o:Oriented A F) (δ:DyadicAt r π)
    (ho:r%8=7) (hd:2∣N) (hf:Fans π) (ιc:AA→+*ℂ)
    (D:Fibre δ.e o (n+1)) (R:Reps A N q) :
    ∀ᶠ B:ℕ in atTop, ∀i:ClassGroup A, ∀u:U (n+1),
      Initial o π ιc (n+1) B (D.orbit (R.rep i).val u) ∧
      ∀j:ClassGroup A,Initial o π ιc (n+1) B
        (D.orbit ((R.rep j).val*(R.rep i).val) u) := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro u
  obtain ⟨hc,T,hT,ht⟩ := seed_ideal o δ ho hd hf ιc D (R.rep i) (R.hN i) u
  refine (hT.ready hc ht).and ?_
  rw [Filter.eventually_all]
  intro j
  have hj : Clean ((R.rep j)*(R.rep i)).val N := (R.hN j).mul_left (R.hN i)
  obtain ⟨hc',S,hS,hs⟩ := seed_ideal o δ ho hd hf ιc D _ hj u
  exact hS.ready hc' hs

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Return.Landing.Detour
end
