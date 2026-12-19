import ReciprocalSums.CMForms.CMShiftPair
import ReciprocalSums.CMForms.CMClasswise
import Mathlib.NumberTheory.Padics.ProperSpace
import ReciprocalSums.Descent.Norms.Orbit

/-! Every primitive sum follows the same arithmetic shift, without
asserting that the label action is free.
The scalar acts on the first factor only. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Derivative Filter
open scoped Classical Topology TensorProduct
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

namespace Ray
variable {m:ℚ} {χ:Quad ℚ} {n:ℕ} {F:Type*} [Field F] {J:Type} [Fintype J]
    {i:J→ZMod (2^n)} {X:J→Geom m} {s t:ZMod (2^n)}
    {g h:cutGroup χ} {θ:AddChar (ZMod (2^n)) F}

def Shift (i:J→ZMod (2^n)) (X:J→Geom m) (g:cutGroup χ) (s:ZMod (2^n)) : Prop :=
  ∃ τ:Equiv.Perm J,∀d:J,i (τ d)=i d+s ∧ move m g (X d)=X (τ d)

def sum (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (X:J→Geom m) :
    F ⊗[ℤ] Geom m := ∑ d, θ (i d) ⊗ₜ[ℤ] X d

def onTensor (F:Type*) [Field F] (m:ℚ) (g:cutGroup χ) :
    F ⊗[ℤ] Geom m →ₗ[ℤ] F ⊗[ℤ] Geom m :=
  TensorProduct.map (LinearMap.id : F→ₗ[ℤ]F) (move m g).toIntLinearMap

omit [Fintype J] in
theorem Shift.compose (hg:Shift i X g s) (hh:Shift i X h t) : Shift i X (g*h) (s+t) := by
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  refine ⟨v.trans u,?_⟩
  intro d
  change i (u (v d))=_ ∧ move m (g*h) (X d)=X (u (v d))
  rw [(hu _).1,(hv _).1,move_mul,(hv _).2,(hu _).2]
  exact ⟨by abel,rfl⟩

theorem Shift.eigen (hg:Shift i X g s) (θ:AddChar (ZMod (2^n)) F) :
    onTensor F m g (sum θ i X)=θ (-s) • sum θ i X := by
  obtain ⟨u,hu⟩ := hg
  unfold sum
  rw [map_sum,←Equiv.sum_comp u (fun d => θ (i d) ⊗ₜ[ℤ] X d),Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change θ (i d) ⊗ₜ[ℤ] (move m g (X d))=θ (-s) • θ (i (u d)) ⊗ₜ[ℤ] X (u d)
  rw [(hu d).1,(hu d).2,TensorProduct.smul_tmul',smul_eq_mul,←AddChar.map_add_eq_mul]
  rw [show -s+(i d+s)=i d by abel]

end Ray
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! A single genuine continuous shift on every level.
No nonvanishing input, class field surjectivity or modularity. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative Filter
open scoped Classical Topology
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

namespace Ray
variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N q:ℕ} {f:Form p N} {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N}
   {P:Reps A N q} {χ:Quad ℚ} {g t:cutGroup χ} {ιc:AA→+*ℂ}
   {a:ClassGroup A→ℤ_[2]} {b c:ℤ_[2]}

def Law (ιc:AA→+*ℂ) (o:Oriented A f) (e:A→+*ℤ_[2]) (π:A→+*ZMod N)
    (P:Reps A N q) (a:ClassGroup A→ℤ_[2]) (g:cutGroup χ) (b:ℤ_[2]) : Prop :=
  ∀ n:ℕ,∀ D:Fibre e o n,∃ τ:Equiv.Perm (Disk A n),∀d,
    coord a (τ d)=coord a d+red n b ∧
    g.val.toRingHom ∘ liftJ ιc (D.genuine π P d)=liftJ ιc (D.genuine π P (τ d))

theorem Law.comp (hg:Law ιc o e π P a g b) (ht:Law ιc o e π P a t c) :
    Law ιc o e π P a (g*t) (b+c) := by
  intro n D
  obtain ⟨u,hu⟩ := hg n D
  obtain ⟨v,hv⟩ := ht n D
  refine ⟨v.trans u,?_⟩
  intro d
  constructor
  · change coord a (u (v d))=_
    rw [(hu _).1,(hv _).1,map_add]
    abel
  · change g.val.toRingHom ∘ (t.val.toRingHom ∘ liftJ ιc (D.genuine π P d)) =
      liftJ ιc (D.genuine π P (u (v d)))
    rw [(hv d).2,(hu (v d)).2]

theorem red_dist (n:ℕ) (x y:ℤ_[2]) :
    red n x=red n y ↔ dist x y ≤ ((2:ℕ):ℝ)^(-(n:ℤ)) := by
  simp only [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,
    ←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,sub_eq_zero,red]

variable [NeZero N] [CharZero A] [Fact p.Prime] [Ring.HasFiniteQuotients A]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A] [Fintype (ClassGroup A)]

theorem exists_law (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ)
    (P:Reps A N q) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hodd:Odd (Fintype.card (ClassGroup A)))
    (ha:Labels (e:=e) (o:=o) P a) (g:cutGroup χ) :
    ∃ b:ℤ_[2],Law ιc o e π P a g b := by
  choose j r hr using fun n => move_all o S ho hχ ιc n P hd hu hodd ha g
  obtain ⟨s,φ,hφ,hs⟩ := CompactSpace.tendsto_subseq r
  refine ⟨s,?_⟩
  intro n D
  have hh : ∀ᶠ k in atTop,red n (r (φ k))=red n s := by
    filter_upwards [(Metric.tendsto_nhds.mp hs) (((2:ℕ):ℝ)^(-(n:ℤ))) (by positivity)]
      with k hk
    exact (red_dist n _ _).mpr hk.le
  obtain ⟨k,hk,he⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).and hh).exists
  obtain ⟨τ,hτ⟩ := hr (φ k) n hk D
  exact ⟨τ,fun d => ⟨by rw [←he];exact (hτ d).2.1,(hτ d).2.2.1⟩⟩

theorem Law.identify (hg:Law ιc o e π P a g b) (ht:Law ιc o e π P a t c)
    (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (ha:Labels (e:=e) (o:=o) P a) {n:ℕ} (D:Fibre e o n) (d:Disk A n)
    (he:g.val (liftJ ιc (D.genuine π P d) 0)=t.val (liftJ ιc (D.genuine π P d) 0)) :
    red n b=red n c := by
  obtain ⟨u,hu'⟩ := hg n D
  obtain ⟨v,hv'⟩ := ht n D
  have h := Distinguish.label S ho hd hu ιc D P ha (u d) (v d)
    (by rw [←(hu' d).2,←(hv' d).2];exact he)
  rw [(hu' _).1,(hv' _).1] at h
  exact add_left_cancel h

theorem Law.unique (hg:Law ιc o e π P a g b) (ht:Law ιc o e π P a g c)
    (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (ha:Labels (e:=e) (o:=o) P a) : b=c := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨D⟩ := fibre_exists o e hd n
  exact hg.identify ht S ho hd hu ha D (1,1) rfl

theorem continuous_law (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7)
    (hχ:Cuts (-(p:ℚ)) χ) (ιc:AA→+*ℂ)
    (P:Reps A N q) (hd:2∣N) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hodd:Odd (Fintype.card (ClassGroup A)))
    (ha:Labels (e:=e) (o:=o) P a) :
    ∃ b:cutGroup χ→ℤ_[2],Continuous b ∧ (∀g t,b (g*t)=b g+b t) ∧
      ∀g,Law ιc o e π P a g (b g) := by
  choose r hr using exists_law o S ho hχ ιc P hd hu hodd ha
  refine ⟨r,?_,fun g t => (hr (g*t)).unique ((hr g).comp (hr t)) S ho hd hu ha,hr⟩
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  obtain ⟨D⟩ := fibre_exists o e hd n
  let d : Disk A n := (1,1)
  let x := liftJ ιc (D.genuine π P d) 0
  let U := MulAction.stabilizer (Γ ℚ) x
  have hU : IsOpen (U:Set (Γ ℚ)) := stabilizer_isOpen_of_isIntegral (K:=ℚ) x
  have hf:Tendsto (fun t:cutGroup χ => (g⁻¹*t).val) (𝓝 g) (𝓝 (1:Γ ℚ)) := by
    simpa only [inv_mul_cancel,Subgroup.coe_one] using
      (show Continuous (fun t:cutGroup χ => (g⁻¹*t).val) by fun_prop).tendsto g
  filter_upwards [hf.eventually (hU.mem_nhds U.one_mem)] with t ht
  apply lt_of_le_of_lt _ hn
  apply (red_dist n _ _).mp
  apply (hr t).identify (hr g) S ho hd hu ha D d
  change g.val.symm (t.val x)=x at ht
  exact g.val.symm_apply_eq.mp ht

end Ray
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair
end

/-! Combine, without altering the auxiliary data, the primitive detector
and the true field action.  The output here is an eigenvector over the
quadratic field's absolute group, not a rational point over ℚ. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open NumberField QSeries.Quay
open scoped Classical Topology TensorProduct
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic

variable {A:Type} [CommRing A] [IsDedekindDomain A]
   {p N q:ℕ} {f:Form p N} {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N}
   {P:Reps A N q} {χ:Quad ℚ} {g:cutGroup χ} {ιc:AA→+*ℂ}
   {a:ClassGroup A→ℤ_[2]} {b:ℤ_[2]} {m:ℚ} {M:Model}

theorem Law.shift (h:Law ιc o e π P a g b) (M:Model) (m:ℚ)
    {n:ℕ} (D:Fibre e o n) :
    Shift (coord (n:=n) a) (read ιc M m ∘ D.genuine π P) g (red n b) := by
  obtain ⟨τ,hτ⟩ := h n D
  exact ⟨τ,fun d => ⟨(hτ d).1,move_value M m (hτ d).2⟩⟩

variable {W:Type} [Field W] [NumberField W] [Fact p.Prime] [Fact q.Prime]

def Detected (m:ℚ) (M:Model) (X:WithEis W p N q) (ιc:AA→+*ℂ)
    (a:ClassGroup (𝓞 W)→ℤ_[2]) (r:cutGroup χ→ℤ_[2]) : Prop :=
  ∃ k₀:ℕ, ∀ n:ℕ, k₀≤n → ∃ D:Fibre X.S.e X.o (n+2),
    let Y := read ιc M m ∘ D.genuine X.πN X.R
    (∀v,AbelianAt χ (Y v)) ∧
    ∀(F:Type)[Field F][CharZero F](θ:AddChar (ZMod (2^(n+2))) F),
      θ.IsPrimitive →
      let v := sum θ (coord a) Y
      v≠0 ∧ ∀g:cutGroup χ,onTensor F m g v=θ (-(red (n+2) (r g))) • v

theorem detected [Algebra.IsQuadraticExtension ℤ (𝓞 W)] [NeZero N]
    (X:WithEis W p N q) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hu:∀x:𝓞 W,IsUnit x→x=1 ∨ x= -1) (h:Survives m M X) (ιc:AA→+*ℂ) :
    ∃ a:ClassGroup (𝓞 W)→ℤ_[2], Labels (e:=X.S.e) (o:=X.o) X.R a ∧
    ∃ r:cutGroup χ→ℤ_[2],Continuous r ∧ (∀g t,r (g*t)=r g+r t) ∧
      (∀g,Law ιc X.o X.S.e X.πN X.R a g (r g)) ∧ Detected m M X ιc a r := by
  obtain ⟨a,ha,k,hk⟩ := h
  obtain ⟨r,hr,hadd,hl⟩ := continuous_law X.o X.S ho hχ ιc X.R X.even hu X.odd ha
  refine ⟨a,ha,r,hr,hadd,hl,k,?_⟩
  intro n hn
  obtain ⟨D,hD⟩ := hk n hn
  exact ⟨D,in_abelian X.o X.S ho hχ ιc D X.R M m,fun F _ _ θ hθ =>
    ⟨hD ιc F θ hθ,fun g => ((hl g).shift M m D).eigen θ⟩⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
end
