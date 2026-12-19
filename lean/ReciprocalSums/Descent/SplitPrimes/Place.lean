import ReciprocalSums.Descent.SplitPrimes.Polynomial
import ReciprocalSums.CMForms.CMArithmetic
import ReciprocalSums.Frobenius.InertiaCast

/-! Geometric Frobenius comparison via the actual reciprocal-j
coordinate. At each fixed dyadic height the bad set is finite and is
chosen before the auxiliary split prime or the Frobenius lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Kronecker
open Wheel UpperHalfPlane Good ReciprocalSums.Frobenius
open _root_.ReciprocalSums.EllipticCurves.CM
open scoped Classical
variable {k : Type} [Field k] {ρ:ZI →+* k} {r:ℕ} [Fact r.Prime] [CharP k r]

theorem specialize (ιc:AA→+*ℂ) {z:ℍ} (hz:ok r z)
    {x y:AA} (hx:ιc x=chartFn z) (hy:ιc y=chartFn (tile r none z))
    {u v:k} (hu:Sp ρ x u) (hv:Sp ρ y v) : v=u^r ∨ u=v^r := by
  let x' : store ρ := ⟨x,mem_store.mpr ⟨u,hu⟩⟩
  let y' : store ρ := ⟨y,mem_store.mpr ⟨v,hv⟩⟩
  have hx' : Good.drop ρ x'=u := (Good.spec ρ x').unique hu
  have hy' : Good.drop ρ y'=v := (Good.spec ρ y').unique hv
  apply kronecker (ZMod.castHom (dvd_refl r) k) z hz
  intro c h
  let D : store ρ := ∑ j, ∑ i,(c j i:store ρ)*(x'^i.val*y'^j.val)
  have hd : D=0 := by
    apply Subtype.ext
    apply ιc.injective
    change ιc ((store ρ).subtype D)=ιc ((store ρ).subtype 0)
    simpa only [D,map_sum,map_mul,map_intCast,map_pow,map_zero,
      show (store ρ).subtype x'=x from rfl,
      show (store ρ).subtype y'=y from rfl,hx,hy] using h
  have ht := congrArg (Good.drop ρ) hd
  simpa only [D,map_sum,map_mul,map_intCast,map_pow,map_zero,hx',hy'] using ht

theorem fixed_table {I:Type} [Fintype I] (x:I→AA) (ιc:AA→+*ℂ) :
    ∃ B : ℕ, ∀ (r:ℕ) [Fact r.Prime], B<r → ∀ g:GI, AbsoluteFrob r g →
    (∀ i, ∃ j, g (x i)=x j) →
    ∀ i j:I, ∀ z:ℍ, ok r z → ιc (x i)=chartFn z →
      ιc (x j)=chartFn (tile r none z) → g (x i)=x j ∨ g (x j)=x i := by
  let S := Finset.univ.image x ∪
    (Finset.univ : Finset (I×I)).image (fun ij => x ij.1 - x ij.2)
  obtain ⟨B,hB⟩ := finite_units S
  refine ⟨B,?_⟩
  intro p hpr hp g hg hclosed v w z hz hv hw
  obtain ⟨K,hk,hkp,φ,hφ⟩ := hg.field
  have hf (i:I) : ∃ u, Sp φ (x i) u := by
    by_cases h:x i=0
    · exact ⟨0,h.symm ▸ Sp.zero φ⟩
    obtain ⟨u,-,hu⟩ := hB p hp K φ (x i)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) h
    exact ⟨u,hu⟩
  choose y hy using hf
  have sep (i j:I) {u:K} (h:Sp φ (x i) u) (h':Sp φ (x j) u) : x i=x j := by
    by_contra hne
    have H := hB p hp K φ (x i - x j)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩))
      (sub_ne_zero.mpr hne)
    exact H.equiv (spSub h h') (sub_self u)
  have lift (i j:I) (e:y j=y i^p) : g (x i)=x j := by
    obtain ⟨t,ht⟩ := hclosed i
    have h : Sp φ (g (x i)) (y i^p) := (hy i).transfer (frobenius K p) hφ
    rw [ht,←e] at h
    exact ht.trans (sep t j h (hy j))
  exact (specialize ιc hz hv hw (hy v) (hy w)).imp (lift v w) (lift w v)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Kronecker

namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
open Tate Return Return.Landing ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative
open UpperHalfPlane QSeries QSeries.Wheel
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N n q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {e:A→+*ℤ_[2]} {π:A→+*ZMod N} {χ:Quad ℚ}
    {a:ClassGroup A→ℤ_[2]}

def jInv (ιc:AA→+*ℂ) (π:A→+*ZMod N) (D:Fibre e o n) (P:Reps A N q) (v:Disk A n) :=
  (liftJ ιc (D.genuine π P v) 0)⁻¹

theorem jInv_shape (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (ιc:AA→+*ℂ) (D:Fibre e o n) (P:Reps A N q) (v:Disk A n) {z:ℍ}
    (hz:Shape o (D.orbit (P.rep v.1).val v.2) z) :
    ιc (jInv ιc π D P v)=chartFn z := by
  rw [jInv,map_inv₀,Distinguish.coordinate S ho hd,hz.j]
  unfold chartFn Landing.jj
  rw [inv_div]

/-- One horizontal quotient in the genuine table already pins down the
unordered pair of character shifts. No distinctness of the two images
is required; the common sign ambiguity is forced by Kronecker itself. -/
theorem horizontal_phase (S:DyadicAt p π) (ho:p%8=7) (hd:2∣N)
    (hu:∀x:A,IsUnit x→x=1 ∨ x= -1) (ιc:AA→+*ℂ) (D:Fibre e o n) (P:Reps A N q)
    (ha:Labels (e:=e) (o:=o) P a) :
    ∃ B:ℕ, ∀ r:ℕ, ∀ [Fact r.Prime], B<r → ∀ (g:cutGroup χ) (b:ℤ_[2]),
      AbsoluteFrob r g.val → Law ιc o e π P a g b →
      ∀ (v w:Disk A n) (z:ℍ), ok r z →
      Shape o (D.orbit (P.rep v.1).val v.2) z →
      Shape o (D.orbit (P.rep w.1).val w.2) (tile r none z) →
      coord a w - coord a v = red n b ∨ coord a w - coord a v = -red n b := by
  let x := jInv ιc π D P
  obtain ⟨B,hB⟩ := Sheet.Kronecker.fixed_table x ιc
  refine ⟨B,?_⟩
  intro r hpr hr g b hg hl v w z hz hv hw
  obtain ⟨τ,hτ⟩ := hl n D
  have ht (i:Disk A n) : g.val (x i)=x (τ i) := by
    have he := congrFun (hτ i).2 0
    change g.val (liftJ ιc (D.genuine π P i) 0)=_ at he
    unfold x jInv
    rw [map_inv₀,he]
  have pin (i j:Disk A n) (h:g.val (x i)=x j) :
      coord a j = coord a i + red n b := by
    rw [ht] at h
    exact (Distinguish.label S ho hd hu ιc D P ha j (τ i) (inv_inj.mp h.symm)).trans (hτ i).1
  rcases hB r hr g.val hg (fun i=>⟨τ i,ht i⟩) v w z hz
    (jInv_shape S ho hd ιc D P v hv) (jInv_shape S ho hd ιc D P w hw) with h|h
  · left; rw [pin v w h]; abel
  · right; rw [pin w v h]; abel

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Ray
