import DotsCMRamPair
import DotsCMRamified
import DotsCMDivisors
import ReceiverSplitPlace

/-! RR37a. The two *actual* split kernels among the r+1 Hecke branches
on the dyadic disk. The old disk and level stay unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu Return Return.Landing UpperHalfPlane QSeries QSeries.Wheel
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors
variable {A:Type} [CommRing A] {N p r n q:ℕ} {f:Form p N} {o:Oriented A f}
    {e:A→+*ℤ_[2]} {π:A→+*ZMod N}
    {I:Ideal A} {u:U n} {D:Fibre e o n} {y w:A} {z:ℍ}

theorem Shape.rescale_orbit {H K:AddSubgroup A} (h:Shape o H z)
    (he:point π o H=point π o K) : Shape o K z := by
  obtain ⟨c,hc,-,h'⟩ := Quotient.exact he
  change scale c (H.map o.i.toAddMonoidHom)=K.map o.i.toAddMonoidHom at h'
  obtain ⟨t,ht,hh⟩ := h
  refine ⟨c*t,mul_ne_zero hc ht,?_⟩
  rw [←h']
  intro x
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,j,rfl⟩ := (hh _).mp ha
    exact ⟨i,j,(mul_assoc c t _).symm⟩
  rintro ⟨i,j,rfl⟩
  exact ⟨_,(hh _).mpr ⟨i,j,rfl⟩,(mul_assoc c t _).symm⟩

variable [Fact r.Prime]

def branchIndex (φ:A→+*ZMod r) (y w:A) : Fin r :=
  let j := -(φ y)/(φ w)
  ⟨j.val,j.val_lt⟩

theorem branch_eq (φ:A→+*ZMod r) (hw:φ w≠0) :
    φ (y+(↑(branchIndex φ y w).val:A)*w)=0 := by
  simp only [branchIndex,map_add,map_mul,map_natCast,ZMod.natCast_zmod_val,
    div_mul_cancel₀ _ hw,add_neg_cancel]

theorem Runs.axis (h:Runs (D.orbit I u) y w) (φ:A→+*ZMod r) (hw:φ w≠0) :
    Runs (D.orbit (RingHom.ker φ*I) u) (y+(↑(branchIndex φ y w).val:A)*w) ((r:A)*w) := by
  have hc : IsCoprime I (RingHom.ker φ) := by
    let a := (↑((φ w)⁻¹).val:A)*w
    have ha : a∈I := I.mul_mem_left _ ((D.mem_left _ _).mp h.second).1
    have hb : φ a=1 := by
      rw [show a=((↑((φ w)⁻¹).val:A)*w) from rfl,map_mul,map_natCast,
        ZMod.natCast_zmod_val,inv_mul_cancel₀ hw]
    exact Ideal.isCoprime_iff_exists.mpr ⟨a,ha,1-a,by simp [hb],by abel⟩
  have hk:level φ (D.orbit I u) = D.orbit (RingHom.ker φ*I) u := by
    rw [mul_comm (RingHom.ker φ),Ideal.mul_eq_inf_of_isCoprime hc]
    exact D.toSplit.same_line φ _
  rw [←hk]
  have hs := h.swap.shear ((branchIndex φ y w).val:ℤ)
  rw [Int.cast_natCast] at hs
  exact (hs.at_level (isUnit_iff_ne_zero.mpr hw) (branch_eq φ hw)).swap

theorem Runs.two_axes (h:Runs (D.orbit I u) y w) (P:Split A r)
    (hl:P.l w≠0) (hr:P.r w≠0) (ho:2<r) :
    branchIndex P.l y w ≠ branchIndex P.r y w := by
  intro he
  have left := h.axis P.l hl
  have right := h.axis P.r hr
  rw [he] at left
  obtain ⟨x,hx,hx'⟩ := P.onto 0 1
  have hh : x*w∈RingHom.ker P.l*I :=
    Ideal.mul_mem_mul (RingHom.mem_ker.mpr hx) ((D.mem_left _ _).mp h.second).1
  have hmem := D.conductor_mem hh u
  obtain ⟨j,k,hjk⟩ := (left _).mp hmem
  have hnew := (right _).mpr ⟨j,k,hjk⟩
  have hz : P.r (↑(2^(n+2):ℕ)*(x*w))=0 :=
    (RingHom.mem_ker.mp ((Ideal.mul_le_left) ((D.mem_left _ _).mp hnew).1))
  have h2:(2:ZMod r)≠0 := by
    have hh : ¬r∣2 := Nat.not_dvd_of_pos_of_lt (by decide) ho
    exact_mod_cast (mt (CharP.cast_eq_zero_iff (ZMod r) r 2).mp hh)
  rw [map_mul,map_mul,map_natCast,Nat.cast_pow,Nat.cast_ofNat,hx',one_mul] at hz
  exact mul_ne_zero (pow_ne_zero _ h2) hr hz

theorem Runs.marked_axes (hN:1<N) (hi:Clean I N) (hy:IsUnit (π y)) (hw:π w=0)
    (h:Runs (D.orbit I u) y w) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ)) :
    Shape o (D.orbit I u) z ∧ dualJ (D.marked π I u)=bothJ hN z := by
  have hs := h.at_level hy hw
  have hk:level π (D.orbit I u) = D.orbit (I*RingHom.ker π) u := by
    rw [hi.ker_inf];exact D.toSplit.same_line π _
  rw [hk] at hs
  exact twins hN h hs hw' hz

theorem Runs.at_child (hN:1<N) (hi:Clean I N) (hy:IsUnit (π y)) (hw:π w=0)
    (h:Runs (D.orbit I u) y w) (hw':o.i w≠0) (hz:o.i y=o.i w*(z:ℂ))
    (φ:A→+*ZMod r) (hf:φ w≠0) (hr:r.Coprime N) :
    let z' := newZ r z (some (branchIndex φ y w))
    Shape o (D.orbit (RingHom.ker φ*I) u) z' ∧
      dualJ (D.marked π (RingHom.ker φ*I) u)=bothJ hN z' := by
  let i := branchIndex φ y w
  have h₁ : IsUnit (π (y+(i.val:A)*w)) := by rw [map_add,map_mul,hw,mul_zero,add_zero];exact hy
  have h₂ : π ((r:A)*w)=0 := by rw [map_mul,hw,mul_zero]
  have hc : (r:ℂ)≠0 := Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  have hn : o.i ((r:A)*w)≠0 := by rw [map_mul,map_natCast];exact mul_ne_zero hc hw'
  apply Runs.marked_axes hN ((prime_clean φ hr).mul_left hi) h₁ h₂ (h.axis φ hf) hn
  change o.i (y+(i.val:A)*w)=o.i ((r:A)*w)*(((z:ℂ)+(i.val:ℂ))/r)
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast,hz]
  field_simp

theorem Runs.far_parent (h:Runs (D.orbit I u) y w) (hw:o.i w≠0)
    (hz:o.i y=o.i w*(z:ℂ)) (i:Fin r) :
    Shape o (D.orbit I u) (tile r none (newZ r z (some i))) := by
  have hs := (h.swap.shear (i.val:ℤ)).swap
  rw [Int.cast_natCast] at hs
  apply hs.shape hw
  rw [south,map_add,map_mul,map_natCast,hz]
  change _=o.i w*((r:ℂ)*(((z:ℂ)+(i.val:ℂ))/r))
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero)]
  ring

variable [IsDedekindDomain A] [Ring.HasFiniteQuotients A] [Fintype (ClassGroup A)]

omit [Fintype (ClassGroup A)] in
/-- The excluded primes depend only on the one old basis, not on a
choice of the left/right prime or of a Frobenius. -/
theorem large_axis (hw:w≠0) :
    ∃ B:ℕ, ∀ s:ℕ, ∀ [Fact s.Prime], B<s → ∀ φ:A→+*ZMod s, φ w≠0 := by
  let J : (Ideal A)⁰ := ⟨Ideal.span {w},mem_nonZeroDivisors_of_ne_zero
    (by
      intro hz
      have hh : w∈Ideal.span ({w}:Set A) := Ideal.subset_span (Set.mem_singleton w)
      rw [hz] at hh
      exact hw hh)⟩
  have hpos := Ideal.absNorm_pos_of_nonZeroDivisors J
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp (show
    (Ideal.absNorm J.val:A)∈Ideal.span {w} from Ideal.absNorm_mem J.val)
  refine ⟨Ideal.absNorm J.val,?_⟩
  intro s hs h φ h0
  have he := congrArg φ hu
  rw [map_natCast,map_mul,h0,zero_mul] at he
  exact h.not_ge (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff _ s _).mp he))

variable [NeZero N] {R:Reps A N q} {i:Disk A n}

omit [Ring.HasFiniteQuotients A] [NeZero N] in
theorem point_child {D:Fibre e o n} {φ:A→+*ZMod r} {c:ℤ_[2]}
    {σ:Equiv.Perm (Disk A n)} (hσ:D.Translates π R (RingHom.ker φ) c σ)
    (hd:2∣N) (hc:r.Coprime N) (v:Disk A n) :
    D.genuine π R (σ v) = D.marked π ((RingHom.ker φ)*(R.rep v.1).val) v.2 := by
  rw [(hσ v).1,D.transform_eq π (R.hN _) ((prime_clean φ hc).smaller hd)]

theorem child_shape {D:Fibre e o n} {φ:A→+*ZMod r} {c:ℤ_[2]}
    {σ:Equiv.Perm (Disk A n)} (hσ:D.Translates π R (RingHom.ker φ) c σ)
    (hd:2∣N) (hc:r.Coprime N) (v:Disk A n)
    (hz:Shape o (D.orbit (RingHom.ker φ*(R.rep v.1).val) v.2) z) :
    Shape o (D.orbit (R.rep (σ v).1).val (σ v).2) z := by
  apply Shape.rescale_orbit (π:=π) hz
  rw [←D.clean_eq π ((prime_clean φ hc).mul_left (R.hN _))]
  exact (point_child hσ hd hc v).symm

#print axioms Runs.axis
#print axioms Runs.two_axes
#print axioms Runs.at_child
#print axioms Runs.far_parent
#print axioms large_axis
#print axioms child_shape
end DotsCurve.Center.Receiver.CM.AxisPair
