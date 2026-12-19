import ReciprocalSums.CMForms.CMOneAction
import ReciprocalSums.Descent.SplitPrimes.Axes
import ReciprocalSums.LocalFields.OneFrob
import ReciprocalSums.Frobenius.InertiaFlip

/-! A fixed test level t divisible by k avoids the elliptic
zero j=0, simultaneously for every ideal coprime to t. The certificate
uses the multiplier lattice and does not require a classification of
singular moduli. -/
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


def lane (k:ℕ) (P:Ideal A) := reduce P ⊤ (std k A)

theorem lane_mem (x:A) : x∈lane k P ↔ x∈std k A ∧ x∈P := by
  unfold lane reduce
  rw [Ideal.mul_top]
  rfl

theorem lane_one (k:ℕ) (A:Type) [CommRing A] : lane k (1:Ideal A)=std k A := by
  ext x
  rw [lane_mem]
  exact and_iff_left (by simp)

theorem lane_full (k:ℕ) (P:Ideal A) : Full k P (lane k P) := by
  refine ⟨fun x hx=>(lane_mem x).mp hx |>.2,fun x hx=>?_⟩
  exact (lane_mem _).mpr ⟨ray_tail Submodule.mem_top,P.mul_mem_left _ hx⟩

theorem stable_lane (k:ℕ) (P:Ideal A) (t:A) (x:A) (hx:x∈lane k P) :
    ((k:A)*t)*x∈lane k P := by
  apply (lane_mem _).mpr
  refine ⟨?_,P.mul_mem_left _ ((lane_mem x).mp hx).2⟩
  rw [mul_assoc]
  exact ray_tail Submodule.mem_top

theorem inherit_stable [IsDomain A] {M:AddSubgroup A} {a:A}
    (hs:∀x∈H,a*x∈H) (hv:v≠0) (he:scale u H=scale v M) :
    ∀y∈M,a*y∈M := by
  intro y hy
  have h₀:v*y∈scale u H:=by rw [he];exact ⟨y,hy,rfl⟩
  obtain ⟨x,hx,hxy⟩:=h₀
  change u*x=v*y at hxy
  have h₁:u*(a*x)∈scale v M:=by rw [←he];exact ⟨_,hs x hx,rfl⟩
  obtain ⟨z,hz,he'⟩:=h₁
  change v*z=u*(a*x) at he'
  have hz' : z=a*y := by
    apply mul_left_cancel₀ hv
    linear_combination he'+a*hxy
  exact hz' ▸ hz

theorem cannot_double [Fact p.Prime] (o:Oriented A f) (hk:0<k) :
    (k:A)*o.root ∉ std (2*k) A := by
  rintro ⟨m,z,-,hz⟩
  obtain ⟨a,b,rfl⟩:=o.coords z
  have h:=congrArg o.i hz
  simp only [map_mul,map_natCast,o.at_root,map_add,map_intCast,map_ofNat,
    Nat.cast_mul,Nat.cast_ofNat,one_mul] at h
  have e : f.lat 1 (0,k)=f.lat 1 (m+2*(k:ℤ)*a,2*(k:ℤ)*b) := by
    rw [f.lat_apply,f.lat_apply]
    push_cast
    linear_combination h
  have e':(k:ℤ)=2*(k:ℤ)*b:=congrArg Prod.snd (f.lat_injective (by decide) e)
  have q : (1:ℤ)=2*b:= by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne' : (k:ℤ)≠0)
    linear_combination e'
  omega

def Ordinary (o:Oriented A f) (k:ℕ) : Prop :=
  ∀ P:Ideal A,P≠0 → ∀ z:A,1+(k:A)*z∈P → invJ o (lane k P)≠0

variable [Fact p.Prime] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]

theorem available (o:Oriented A f) (hk:0<k) :
    ∃ t:ℕ, 0<t ∧ k∣t ∧ Ordinary o t := by
  by_cases h:Ordinary o k
  · exact ⟨k,hk,dvd_refl _,h⟩
  unfold Ordinary at h
  push Not at h
  obtain ⟨P,hp,_,_,he⟩:=h
  have ht:0<2*k:=by omega
  refine ⟨2*k,ht,dvd_mul_left _ _,?_⟩
  intro Q hq z hz h'
  obtain ⟨u,v,_,hv,e⟩:=invJ_scale o
    (Nat.mul_pos hk (norm_pos hp)) (Nat.mul_pos ht (norm_pos hq))
    (full_wide (Ideal.absNorm_mem P) (lane_full k P))
    (full_wide (Ideal.absNorm_mem Q) (lane_full (2*k) Q)) (he.trans h'.symm)
  have hz' : 1+((2*k:ℕ):A)*z∈lane (2*k) Q := by
    refine (lane_mem _).mpr ⟨?_,hz⟩
    exact (std (2*k) A).add_mem (ray_base _ _ _) (ray_tail Submodule.mem_top)
  have hmul:=inherit_stable (stable_lane k P o.root) hv e _ hz'
  have hc:=((lane_mem _).mp hmul).1
  have hh : ((2*k:ℕ):A)*((k:A)*o.root*z)∈std (2*k) A := ray_tail Submodule.mem_top
  apply cannot_double o hk
  convert (std (2*k) A).sub_mem hc hh using 1
  ring

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! At either split prime the standard order and its
prime sublattice are the exact z ↦ r z pair, for one z. -/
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

open UpperHalfPlane QSeries QSeries.Wheel
variable {r:ℕ} [Fact r.Prime]

theorem standard_runs (o:Oriented A f) (k:ℕ) :
    Runs (std k A) 1 ((k:A)*o.root) := by
  apply Runs.mk (ray_base _ _ _) (ray_tail Submodule.mem_top)
  rintro _ ⟨m,y,-,rfl⟩
  obtain ⟨a,b,rfl⟩:=o.coords y
  refine ⟨m+(k:ℤ)*a,b,?_⟩
  push_cast
  ring

theorem chart_pair [Fact p.Prime] (o:Oriented A f)
    (hk:0<k) (φ:A→+*ZMod r) :
    ∃ z:ℍ, Shape o (lane k (RingHom.ker φ)) z ∧ Shape o (std k A) (tile r none z) := by
  let a:=(branchIndex φ ((k:A)*o.root) 1).val
  let y:=(k:A)*o.root+(a:A)*1
  have hs : Runs (std k A) 1 y := by
    have he:=(standard_runs o k).shear (a:ℤ)
    rw [Int.cast_natCast] at he
    exact he
  have he : φ y=0 := branch_eq φ (by simp)
  have ht:=hs.at_level (π:=φ) (by simp) he
  have hj : lane k (RingHom.ker φ)=level φ (std k A) := by
    ext x
    rw [lane_mem]
    rfl
  have ht' : Runs (lane k (RingHom.ker φ)) y (r:A) := by
    rw [hj]
    rw [mul_one] at ht
    exact ht.swap
  have hr : (r:ℂ)≠0:=Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero
  have hy : 0<(o.i y).im := by
    unfold y
    rw [map_add,map_mul,map_natCast,o.at_root,map_mul,map_natCast,map_one,mul_one]
    simpa using mul_pos (show (0:ℝ)<k from by exact_mod_cast hk) f.w_im
  let z:ℍ:=⟨o.i y/(r:ℂ), by
    rw [div_eq_mul_inv,←Complex.ofReal_natCast,←Complex.ofReal_inv]
    simpa using mul_pos hy (inv_pos.mpr (show (0:ℝ)<r from by exact_mod_cast (Fact.out:r.Prime).pos))⟩
  have hz:(r:ℂ)*(z:ℂ)=o.i y:=mul_div_cancel₀ _ hr
  exact ⟨z,ht'.shape (by rw [map_natCast];exact hr) (by rw [map_natCast,hz]),
    hs.swap.shape (by simp) (by rw [map_one,one_mul,south,hz])⟩

theorem clean_chart [Fact p.Prime] [CharZero A] (o:Oriented A f)
    (hk:0<k) (ha:Ordinary o k) (φ:A→+*ZMod r) (hn:¬r∣k) :
    ∃ z:ℍ, ok r z ∧ Shape o (lane k (RingHom.ker φ)) z ∧
      Shape o (std k A) (tile r none z) := by
  obtain ⟨z,hz,hw⟩:=chart_pair o hk φ
  have hc:(k:ZMod r)≠0:=mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  have hd : 1+(k:A)*(-((↑((k:ZMod r)⁻¹).val:A)))∈RingHom.ker φ := by
    rw [RingHom.mem_ker,map_add,map_mul,map_one,map_natCast,map_neg,map_natCast,
      ZMod.natCast_zmod_val,mul_neg,mul_inv_cancel₀ hc,add_neg_cancel]
  have hP : RingHom.ker φ≠0 := by
    intro he
    have h : (r:A)∈RingHom.ker φ := by simp
    rw [he] at h
    exact Nat.cast_ne_zero.mpr (Fact.out:r.Prime).ne_zero (show (r:A)=0 from h)
  have h₀:=ha _ hP _ hd
  have h₁:=ha 1 one_ne_zero 0 (by simp)
  rw [lane_one] at h₁
  unfold invJ at h₀ h₁
  rw [hz.j] at h₀
  rw [hw.j] at h₁
  refine ⟨z,⟨fun e=>h₀ ?_,fun e=>h₁ ?_⟩,hz,hw⟩ <;> simp [Landing.jj,e]

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! A prime with an order map to its own prime field has
an absolute Frobenius in the actual quadratic cut. -/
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

open NumberField
variable {r:ℕ} [Fact r.Prime]

theorem split_lift (o:Oriented A f) (hχ:Cuts (-(p:ℚ)) χ)
    (φ:A→+*ZMod r) (h₂:2<r) (hp:0<p) (hr:p<r) :
    ∃ g:cutGroup χ, AbsoluteFrob r g.val := by
  obtain ⟨Q,hQ,hc⟩:=prime_above (Fact.out:r.Prime)
  obtain ⟨σ,hσ⟩:=abs_frob_at (p:=r) Q
  have hσ':AbsoluteFrob r σ:=⟨Q,hQ,hc,hσ⟩
  obtain ⟨x,hx',hx,hfix⟩:=hχ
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
  have hs : IsSquare (-(p:ZMod r)) := by
    refine ⟨φ (2*o.root+f.b),?_⟩
    rw [←map_mul,←sq,o.discr,map_neg,map_natCast]
  obtain ⟨F,hF,hFr,ρ,hρ⟩:=hσ'.field
  have hv : σ • u=u := by
    apply (ReciprocalSums.OnePlace.residue_square ρ hρ
      (Nat.not_dvd_of_pos_of_lt (by decide) h₂) _
      (t:=-(p:ZMod r)) _ _).mpr hs
    · rw [hu,smul_neg,i_nat]
    · rw [map_neg,map_natCast,←map_pow,hu,map_neg,map_natCast]
    · exact neg_ne_zero.mpr (mt (ZMod.natCast_eq_zero_iff _ _).mp
        (Nat.not_dvd_of_pos_of_lt hp hr))
  have h₀:σ x=x := congrArg (fun t:ZI=>(t:AA)) hv
  have he:χ σ=1:=sign_inj (Ω ℚ) (mul_right_cancel₀ hx'
    ((hfix σ).symm.trans (h₀.trans (by rw [sign_one,one_mul]))))
  exact ⟨⟨σ,he⟩,hσ'⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end

/-! Large split primes act on the entire fixed-level table
through one automorphism per prime ideal. We do not prescribe whether
that automorphism is a chosen Frobenius or its inverse. -/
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

open UpperHalfPlane QSeries QSeries.Wheel

variable [Fact p.Prime] [CharZero A] [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

theorem test_read (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k) (hi:I≠0) (hf:Full k I H)
    {z:ℍ} (hz:Shape o H z) : ιc ((coordJ ιc o H)⁻¹)=chartFn z := by
  rw [map_inv₀,real_j h B hp hχ hk hi hf,invJ,hz.j]
  unfold chartFn Landing.jj
  rw [inv_div]

theorem test_hits (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b)
    (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k) (hP:P≠0)
    {z:A} (hd:1+(k:A)*z∈P) (w:cutGroup χ)
    (e:w.val ((coordJ ιc o (lane k P))⁻¹)=(coordJ ιc o (std k A))⁻¹ ∨
       w.val ((coordJ ιc o (std k A))⁻¹)=(coordJ ιc o (lane k P))⁻¹) :
    Hits ιc o k w P ∨ Hits ιc o k w⁻¹ P := by
  have hh (g:cutGroup χ) (hg:g.val (coordJ ιc o (std k A))=coordJ ιc o (lane k P)) :
      Hits ιc o k g P := by
    apply observed h B hp hχ g hk hP hd rfl
    rw [hg]
    exact real_j h B hp hχ hk hP (lane_full _ _)
  simp only [map_inv₀,inv_inj] at e
  rcases e with he|he
  · right
    apply hh
    rw [←he]
    exact w.val.symm_apply_apply _
  · exact Or.inl (hh w he)

theorem all_split [Fintype (ClassGroup A)] (h:Principal o L)
    (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p) (hχ:Cuts (-(p:ℚ)) χ)
    (hk:0<k) :
    ∃ D:ℕ, 2≤D ∧ k≤D ∧ p≤D ∧ ∀ r:ℕ, ∀ [Fact r.Prime], D<r →
      ∀φ:A→+*ZMod r, ∃ w:cutGroup χ, AbsoluteFrob r w.val ∧
      (Hits ιc o k w (RingHom.ker φ) ∨ Hits ιc o k w⁻¹ (RingHom.ker φ)) := by
  obtain ⟨t,ht,hkt,ha⟩:=available o hk
  let X:=pool ιc o t
  let := (pool_finite ιc o ht).fintype
  obtain ⟨D,hD⟩:=Sheet.Kronecker.fixed_table (fun x:X=>x.val) ιc
  refine ⟨D+t+p+2,by omega,by have := Nat.le_of_dvd ht hkt;omega,by omega,?_⟩
  intro r hr hh φ
  have hn:¬r∣t:=Nat.not_dvd_of_pos_of_lt ht (by omega)
  obtain ⟨w,hw⟩:=split_lift o hχ φ (by omega) (Fact.out:p.Prime).pos (by omega)
  obtain ⟨z,hz,h₁,h₂⟩:=clean_chart o ht ha φ hn
  have hP : RingHom.ker φ≠0 := by
    intro he
    have hj : (r:A)∈RingHom.ker φ := by simp
    rw [he] at hj
    exact Nat.cast_ne_zero.mpr hr.out.ne_zero (show (r:A)=0 from hj)
  have hc:(t:ZMod r)≠0:=mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  have hd : 1+(t:A)*(-((↑((t:ZMod r)⁻¹).val:A)))∈RingHom.ker φ := by
    rw [RingHom.mem_ker,map_add,map_mul,map_one,map_natCast,map_neg,map_natCast,
      ZMod.natCast_zmod_val,mul_neg,mul_inv_cancel₀ hc,add_neg_cancel]
  let i:X:=⟨(coordJ ιc o (lane t (RingHom.ker φ)))⁻¹,_,hP,_,lane_full _ _,rfl⟩
  let j:X:=⟨(coordJ ιc o (std t A))⁻¹,⊤,top_ne_bot,_,std_full _ _,rfl⟩
  have ht₁:=test_read h B hp hχ ht hP (lane_full _ _) h₁
  have ht₂:=test_read h B hp hχ ht top_ne_bot (std_full _ _) h₂
  have hv:=hD r (by omega) w.val hw (fun x=>
    ⟨⟨_,pool_stable h B hp hχ w ht x.property⟩,rfl⟩) i j z hz ht₁ ht₂
  exact ⟨w,hw,(test_hits h B hp hχ ht hP hd w hv).imp
    (fun e=>hits_lower e hkt) (fun e=>hits_lower e hkt)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
