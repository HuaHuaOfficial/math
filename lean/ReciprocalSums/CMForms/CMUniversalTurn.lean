import ReciprocalSums.CMForms.CMVerticalTurn
import ReciprocalSums.CMForms.CMArithmetic

/-! A *single element* of the actual quadratic cut group
acts as prescribed at r and fixes all lattices of index prime to r.
We take a cluster point; no limiting map of label sets is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {r n q:ℕ} {U V:AddSubgroup A} {x y:A} {P₀:Split A r}
    {t₀ d₀:(ZMod r)ˣ} {D:Fibre e o n} {l:Tate.U n}

open Filter
open scoped Topology
variable [Fact r.Prime]

def cofinal (r n:ℕ) : ℕ :=
  ∏ i∈(Finset.range (n+1)).filter (fun i=>¬r∣i),i

theorem cofinal_ok (n:ℕ) : ¬r∣cofinal r n := by
  rw [←ZMod.natCast_eq_zero_iff,cofinal,Nat.cast_prod]
  apply Finset.prod_ne_zero_iff.mpr
  exact fun i hi=>mt (ZMod.natCast_eq_zero_iff i r).mp (Finset.mem_filter.mp hi).2

omit [Fact r.Prime] in
theorem cofinal_at (n:ℕ) (hk:k≤n) (hr:¬r∣k) : k∣cofinal r n :=
  Finset.dvd_prod_of_mem (fun i:ℕ=>i)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr⟩)

omit [Fact r.Prime] in
theorem follow {w:cutGroup χ} {u:ℕ→cutGroup χ}
    (hc:MapClusterPt w atTop u) (z:AA) (n:ℕ) :
    ∃ i:ℕ,n≤ i ∧ (u i).val z=w.val z := by
  let V:=MulAction.stabilizer (Γ ℚ) z
  have hV : IsOpen (V:Set (Γ ℚ)):=stabilizer_isOpen_of_isIntegral (K:=ℚ) z
  have hf:Tendsto (fun t:cutGroup χ => (w⁻¹*t).val) (𝓝 w) (𝓝 (1:Γ ℚ)):=by
    simpa only [inv_mul_cancel,Subgroup.coe_one] using
      (show Continuous (fun t:cutGroup χ => (w⁻¹*t).val) by fun_prop).tendsto w
  have h' : ∃ᶠ i:ℕ in atTop,(w⁻¹*u i).val∈V:=
    hc.frequently (p:=fun t=> (w⁻¹*t).val∈V) (hf.eventually (hV.mem_nhds V.one_mem))
  obtain ⟨i,hi,hn⟩:=(h'.and_eventually (eventually_ge_atTop n)).exists
  change w.val.symm ((u i).val z)=z at hi
  exact ⟨i,hn,by simpa only [AlgEquiv.apply_symm_apply] using congrArg w.val hi⟩

variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A]
    [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem turn_limit (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Split A r) (y:(ZMod r)ˣ) :
    ∃g:cutGroup χ,∀ k:ℕ,0<k→¬r∣k→Turn ιc o P k g y := by
  let : CompactSpace (cutGroup χ) := isCompact_iff_compactSpace.mp
    ((cutGroup χ).isClosed_of_isOpen (cut_open χ)).isCompact
  have hk (i:ℕ) : 0<cofinal r i :=
    Nat.pos_of_ne_zero (fun h=>cofinal_ok (r:=r) i (h.symm ▸ dvd_zero r))
  choose u hu using fun i=>turn_j o S ho hχ ιc P (hk i) (cofinal_ok i) y
  obtain ⟨w,_,hw⟩:=isCompact_univ.exists_mapClusterPt (f:=atTop) (u:=u)
    (by simp)
  refine ⟨w,?_⟩
  intro k _ hr H hf
  have hm (i:ℕ) (hi:k≤ i) (x:A) : (cofinal r i:A)*x∈H := by
    obtain ⟨t,ht⟩:=cofinal_at i hi hr
    rw [ht,Nat.cast_mul,mul_assoc];exact hf _
  constructor
  · obtain ⟨i,hi,he⟩:=follow hw (coordJ ιc o H) k
    exact he.symm.trans (hu i H (hm i hi)).1
  intro t
  obtain ⟨i,hi,he⟩:=follow hw (coordJ ιc o (Hilbert.slice P H (some t))) k
  exact he.symm.trans ((hu i H (hm i hi)).2 t)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! The chosen turn fixes the actual infinite old
dyadic character, without assuming that the CM labels are separable
on a particular disk. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
open Return Return.Landing Tate ReciprocalSums.ComplexMultiplication.Analytic ReciprocalSums.ComplexMultiplication.Analytic.Transfer
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {p N k t:ℕ} {f:Form p N}
   {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
   {I J P:Ideal A} {H:AddSubgroup A} {L:PeriodPair} {a b:ℂ}
   {ιc:AA→+*ℂ} {m:ℚ} {c d u v:A}
   {h:Principal o L} {B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b}
   {g:GI} {R:Motion h B (ιc.comp g.toRingHom)}

open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
variable {r n q:ℕ} {U V:AddSubgroup A} {x y:A} {P₀:Split A r}
    {t₀ d₀:(ZMod r)ˣ} {D:Fibre e o n} {l:Tate.U n}

variable [NeZero N] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fact r.Prime]

theorem turn_kernel (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ) (P:Split A r) (Z:Reps A N q)
    (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    {a:ClassGroup A→ℤ_[2]}
    (ha:Labels (e:=e) (o:=o) Z a) (ψ:cutGroup χ→*Multiplicative ℤ_[2]) (d:ℕ)
    (law:∀g,Ray.Law ιc o e π Z a g (2^d*(ψ g).toAdd))
    (hr:2<r) (y:(ZMod r)ˣ) :
    ∃g:cutGroup χ,ψ g=1 ∧ ∀k:ℕ,0<k→¬r∣k→Turn ιc o P k g y := by
  obtain ⟨g,hg⟩:=turn_limit o S ho hχ ιc P y
  refine ⟨g,?_,hg⟩
  have he:(2:ℤ_[2])^d*(ψ g).toAdd=2^d*(ψ 1).toAdd:=by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨D⟩:=fibre_exists o e hd n
    apply (law g).identify (law 1) S ho hd hu ha D (1,1)
    let I := Z.rep 1
    have hI : ClassGroup.mk0 I=1 := Z.at_class 1
    obtain ⟨x,hx⟩ := (Submodule.isPrincipal_iff _).mp ((ClassGroup.mk0_eq_one_iff I.property).mp hI)
    change I.val=Ideal.span {x} at hx
    have hx' : x≠0 := by
      intro he
      apply nonZeroDivisors.ne_zero I.property
      exact hx.trans (Ideal.span_singleton_eq_bot.mpr he)
    let M := D.orbit I.val 1
    let V := M.comap (AddMonoidHom.mulLeft x)
    have hV : scale x V=scale 1 M := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨x*w,hw,one_mul _⟩
      rintro ⟨w,hw,hz⟩
      change 1*w=z at hz
      rw [one_mul] at hz
      have hi : w∈I.val := ((D.mem_left _ _).mp hw).1
      rw [hx] at hi
      obtain ⟨t,ht⟩:=Ideal.mem_span_singleton.mp hi
      exact ⟨t,show x*t∈M from ht ▸ hw,ht.symm.trans hz⟩
    have he : coordJ ιc o V=coordJ ιc o M := congrArg (Function.invFun ιc)
      (invJ_eq o hx' one_ne_zero hV)
    have hn : ¬r∣2^(n+2) := fun h => Nat.not_dvd_of_pos_of_lt (by decide) hr
      ((Fact.out:r.Prime).dvd_of_dvd_pow h)
    change g.val (coordJ ιc o M)=coordJ ιc o M
    rw [←he]
    apply (hg _ (by positivity) hn V ?_).1
    intro z
    change x*((↑(2^(n+2):ℕ):A)*z)∈D.orbit I.val 1
    rw [mul_left_comm]
    exact D.conductor_mem (show x*z∈I.val by
      rw [hx];exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) 1
  rw [map_one] at he
  exact Multiplicative.toAdd.injective (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) he)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
