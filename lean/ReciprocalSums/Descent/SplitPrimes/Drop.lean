import ReciprocalSums.Descent.SplitPrimes.Read
import ReciprocalSums.Frobenius.InertiaPrime

/-! Delete the two horizontal branches in the actual CM trace.
The shifts need not be distinguished, need not act freely and need not
be coprime to 2. The formula precedes any passage to completed rings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Velu UpperHalfPlane Return Return.Landing QSeries QSeries.Wheel
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors TensorProduct

variable {m:ℚ} {n:ℕ} {F:Type} [Field F] {J:Type} [Fintype J]

def weight (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) :
    (J→Geom m) →+ F ⊗[ℤ] Geom m where
  toFun X := sum θ i X
  map_zero' := by simp [sum]
  map_add' := by intro x y; simp only [sum,Pi.add_apply,TensorProduct.tmul_add,Finset.sum_add_distrib]

def dropBoth (k:ℤ) (σ τ:Equiv.Perm J) (Y:J→Geom m) : J→Geom m :=
  k • Y - Y ∘ σ - Y ∘ τ

def factor (k:ℤ) (u:F) : F := (k:F)-u-u⁻¹

theorem sum_at (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (Y:J→Geom m)
    (σ:Equiv.Perm J) {t:ZMod (2^n)} (ht:∀d,i (σ d)=i d+t) :
    weight θ i (Y ∘ σ)=θ (-t) • sum θ i Y := by
  change (∑d,θ (i d) ⊗ₜ[ℤ] Y (σ d))=θ (-t) • ∑d,θ (i d) ⊗ₜ[ℤ] Y d
  rw [←Equiv.sum_comp σ (fun d => θ (i d) ⊗ₜ[ℤ] Y d),Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ht d,TensorProduct.smul_tmul',smul_eq_mul,←AddChar.map_add_eq_mul]
  rw [show -t+(i d+t)=i d by abel]

theorem drop_pair (θ:AddChar (ZMod (2^n)) F) (i:J→ZMod (2^n)) (Y:J→Geom m)
    (k:ℤ) (σ τ:Equiv.Perm J) {t s:ZMod (2^n)}
    (ht:∀d,i (σ d)=i d+t) (hr:∀d,i (τ d)=i d+ -t) (he:t=s ∨ t= -s) :
    sum θ i (dropBoth k σ τ Y)=factor k (θ s) • sum θ i Y := by
  change weight θ i (dropBoth k σ τ Y)=_
  rw [dropBoth,map_sub,map_sub,map_zsmul,sum_at θ i Y σ ht,sum_at θ i Y τ hr,neg_neg,
    factor,sub_smul,sub_smul,Int.cast_smul_eq_zsmul]
  change k • sum θ i Y - θ (-t) • sum θ i Y - θ t • sum θ i Y =
    k • sum θ i Y - θ s • sum θ i Y - (θ s)⁻¹ • sum θ i Y
  rcases he with h|h
  · rw [h,AddChar.map_neg_eq_inv];abel
  · rw [h,neg_neg,AddChar.map_neg_eq_inv]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q r:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {M:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {χ:Quad ℚ} {a:ClassGroup A→ℤ_[2]}

open NumberField in
theorem split_at (o:Oriented A f) (hχ:Cuts (-(p:ℚ)) χ) [Fact r.Prime]
    (g:cutGroup χ) (hg:AbsoluteFrob r g.val) (h₂:2<r) (hr:p<r) :
    Nonempty (Split A r) := by
  obtain ⟨x,_,hx,hfix⟩ := hχ
  rw [map_neg,map_natCast] at hx
  have hi : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (show 0<2 by decide)
    rw [hx]
    exact (isIntegral_natCast (R:=ℤ) p).neg
  let u:ZI := ⟨x,hi⟩
  have hu : u^2=-(p:ZI) := by
    apply RingOfIntegers.ext
    change (algebraMap ZI AA) (u^2)=(algebraMap ZI AA) (-(p:ZI))
    rw [map_pow,map_neg,map_natCast]
    exact hx
  have hv : g.val • u=u := by
    apply RingOfIntegers.ext
    change g.val x=x
    rw [hfix,show χ g.val=1 from g.property,sign_one,one_mul]
  obtain ⟨k,hk,hkp,ρ,hρ⟩ := hg.field
  apply split_aux o h₂.ne' hr.ne'
  exact fixed_square ρ hρ hv (by rw [map_neg,map_natCast,←map_pow,hu,map_neg,map_natCast])

structure Siblings (D:Fibre S.e o n) (R:Reps A N q) (a:ClassGroup A→ℤ_[2])
    [Fact r.Prime] (P:Split A r) (B:ℤ_[2]) where
  t : ℤ_[2]
  plus : Equiv.Perm (Disk A n)
  minus : Equiv.Perm (Disk A n)
  left : D.Translates π R (RingHom.ker P.l) t plus
  right : D.Translates π R (RingHom.ker P.r) (-t) minus
  fwd : ∀d,coord a (plus d)=coord a d+red n t
  bwd : ∀d,coord a (minus d)=coord a d+ -red n t
  pin : red n t=red n B ∨ red n t= -red n B

/-- The maximum excluded prime is chosen before r, either ordering of
the split kernels, the Frobenius lift, and every coefficient ring. -/
theorem rows (D:Fibre S.e o (n+1)) (R:Reps A N q)
    (ho:p%8=7) (hd:2∣N) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hodd:Odd (Fintype.card (ClassGroup A))) (ιc:AA→+*ℂ)
    (ha:Labels (e:=S.e) (o:=o) R a) :
    ∃ C:ℕ, ∃ G:∀ d:Disk A (n+1), OldBasis D R d,
      ∀ r:ℕ, ∀ [Fact r.Prime], C<r → ∀ (g:cutGroup χ) (B:ℤ_[2]) (P:Split A r),
      AbsoluteFrob r g.val → Law ιc o S.e π R a g B →
      2<r ∧ r.Coprime N ∧ (∀d, P.l (G d).w≠0 ∧ P.r (G d).w≠0) ∧
        Nonempty (Siblings D R a P B) := by
  obtain ⟨B₀,G,hG⟩ := simultaneous_axes D R ho hd hfans
  obtain ⟨B₁,h₁⟩ := horizontal_phase (χ:=χ) S ho hd hu ιc D R ha
  obtain ⟨ρ,hρ⟩ := Tate.place S o
  refine ⟨B₀+B₁+N+2,G,?_⟩
  intro r hr hC g B P hg hl
  have h₂ : 2<r := by omega
  have hc : r.Coprime N := hr.out.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (by omega))
  have hidx := hG r (by omega)
  refine ⟨h₂,hc,fun d=>⟨hidx d P.l,hidx d P.r⟩,?_⟩
  obtain ⟨t,ht,ht',_⟩ := Parameter.pair P S.e o S.faithful hu hodd h₂.ne'
  obtain ⟨σ,hσ,_⟩ := D.permute π R (J:=Split.ideal P.l) hu hd hodd
    (clean_odd (hr.out.odd_of_ne_two h₂.ne') P.l) ht
  obtain ⟨τ,hτ,_⟩ := D.permute π R (J:=Split.ideal P.r) hu hd hodd
    (clean_odd (hr.out.odd_of_ne_two h₂.ne') P.r) ht'
  have hh := Tate.translated D π R ha hd hu hσ
  refine ⟨⟨t,σ,τ,hσ,hτ,hh,?_,?_⟩⟩
  · intro d
    rw [Tate.translated D π R ha hd hu hτ d,map_neg]
  · let d:Disk A (n+1) := (1,1)
    obtain ⟨hok,hz,hw⟩ := (G d).two_shapes hd ho hc (hidx d P.l) hσ hρ
    have h := h₁ r (by omega) g B hg hl (σ d) d _ hok hz hw
    rw [hh d,show coord a d-(coord a d+red (n+1) t)= -red (n+1) t by abel] at h
    rcases h with h|h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl (neg_inj.mp h)

theorem positive_rows (D:Fibre S.e o n) (R:Reps A N q)
    (hn:0<n) (ho:p%8=7) (hd:2∣N) (hfans:Fans π) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hodd:Odd (Fintype.card (ClassGroup A))) (ιc:AA→+*ℂ)
    (ha:Labels (e:=S.e) (o:=o) R a) :
    ∃ C:ℕ, ∃ G:∀ d:Disk A n, OldBasis D R d,
      ∀ r:ℕ, ∀ [Fact r.Prime], C<r → ∀ (g:cutGroup χ) (B:ℤ_[2]) (P:Split A r),
      AbsoluteFrob r g.val → Law ιc o S.e π R a g B →
      2<r ∧ r.Coprime N ∧ (∀d, P.l (G d).w≠0 ∧ P.r (G d).w≠0) ∧
        Nonempty (Siblings D R a P B) := by
  cases n with
  | zero => exact False.elim (by omega)
  | succ t => exact rows D R ho hd hfans hu hodd ιc ha

variable [Fact r.Prime] {P:Split A r} {B:ℤ_[2]} {D:Fibre S.e o n} {R:Reps A N q}

namespace Siblings
variable (H:Siblings D R a P B)

def trace (Y:Disk A n→Geom m) : Disk A n→Geom m :=
  dropBoth (pointTrace m r) H.plus H.minus Y

theorem geometric {hN:1<N} (hm:m≠0) (hl:m≠1) (ho:p%8=7) (hd:2∣N)
    (hp:Param M m hN b V c) (hs:Safe D N M) (ιc:AA→+*ℂ) (hb:Allow N b)
    (hc:r.Coprime N) (h₂:2<r) (d:Disk A n) (G:OldBasis D R d)
    (hL:P.l G.w≠0) (hR:P.r G.w≠0) :
    let Y := read ιc M m ∘ D.genuine π R
    (G.live P).card=r-1 ∧
      plain ιc m (H.trace Y d) = ∑i ∈ G.live P, V (c*eichler m N b (newZ r G.z i)) :=
  ⟨G.count_live P hL hR h₂,G.vertical_trace hm hl ho hd hp hs ιc hb P hc h₂ hL hR H.left H.right⟩

theorem euler (Y:Disk A n→Geom m) (θ:AddChar (ZMod (2^n)) F) :
    sum θ (coord a) (H.trace Y) =
      factor (pointTrace m r) (θ (red n B)) • sum θ (coord a) Y :=
  drop_pair θ _ Y _ H.plus H.minus H.fwd H.bwd H.pin

theorem both (Y:Disk A n→Geom m) (θ:AddChar (ZMod (2^n)) F) :
    let e:=factor (pointTrace m r) (θ (red n B))
    sum θ (coord a) (H.trace Y)=e • sum θ (coord a) Y ∧
    sum θ⁻¹ (coord a) (H.trace Y)=e • sum θ⁻¹ (coord a) Y := by
  refine ⟨H.euler Y θ,?_⟩
  have hf : factor (pointTrace m r) (θ⁻¹ (red n B))=
      factor (pointTrace m r) (θ (red n B)) := by
    rw [AddChar.inv_apply']
    unfold factor
    rw [inv_inv,sub_right_comm]
  rw [H.euler,hf]
end Siblings

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
