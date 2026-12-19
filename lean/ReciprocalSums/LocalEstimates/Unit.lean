import ReciprocalSums.LocalEstimates.CRT
import ReciprocalSums.CMForms.CMUnwind

/-! A single action on the product modulus, restricted twice before
taking either homothety.  No interchange of two separately chosen lifts. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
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


variable {w:cutGroup χ}

theorem Full.raise (h:Full k I H) (hd:k∣t) : Full t I H := by
  obtain ⟨l,rfl⟩:=hd
  refine ⟨h.1,?_⟩
  intro x hx
  rw [Nat.cast_mul,mul_assoc]
  exact h.2 _ (I.mul_mem_left _ hx)

theorem Hits.fix_one (h:Hits ιc o k w 1) (hi:I≠0) (hf:Full k I H) :
    w.val (coordJ ιc o H)=coordJ ιc o H := by
  have he:reduce 1 I H=H:=by
    unfold reduce
    rw [one_mul,inf_eq_left.mpr hf.1]
  exact (h I hi H hf).trans (congrArg (coordJ ιc o) he)

variable [Fact p.Prime] [CharZero A] [IsDedekindDomain A] [Ring.HasFiniteQuotients A]

omit [Fact p.Prime] [CharZero A] [Ring.HasFiniteQuotients A] in
theorem Hits.std_j (h:Hits ιc o k w 1) :
    w.val (coordJ ιc o (std k A))=coordJ ιc o (std k A) :=
  h.fix_one (show (⊤:Ideal A)≠0 from by rw [←Ideal.one_eq_top];exact one_ne_zero) (std_full k A)

theorem ray_action (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (w:cutGroup χ) (hk:0<k) :
    ∃(J:Ideal A) (c:A),J≠0 ∧ Generator J k c ∧
      ∀t:ℕ,t∣k → ιc (w.val (coordJ ιc o (std t A)))=invJ o (ray t J c) := by
  obtain ⟨R⟩:=motion h B hp hχ w
  obtain ⟨r⟩:=R.itself
  obtain ⟨T⟩:=R.factor (Nat.mul_pos hk (show 0<1 by decide))
  obtain ⟨c,hc,gen⟩:=r.generator T
  refine ⟨_,c,R.integral_ne,restrict_generator gen,?_⟩
  intro t hd
  have hm:=(moved T r hc gen (Submodule.mem_top : (↑(1:ℕ):A)∈(⊤:Ideal A))
    ((std_full t A).raise hd)).2
  rw [ray_image (restrict_generator gen) hd] at hm
  exact hm

theorem ray_scalar (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k)
    (hJ:J≠0) (hc:c∈J) (hmove:ιc (w.val (coordJ ιc o (std k A)))=invJ o (ray k J c))
    (hfix:w.val (coordJ ιc o (std k A))=coordJ ιc o (std k A)) :
    ∃u v:A,u≠0 ∧ v≠0 ∧ scale u (ray k J c)=scale v (std k A) := by
  rw [hfix,real_j h B hp hχ hk (show (⊤:Ideal A)≠0 from by rw [←Ideal.one_eq_top];exact one_ne_zero) (std_full k A)] at hmove
  refine invJ_scale o (Nat.mul_pos hk (norm_pos hJ)) hk
    (full_wide (Ideal.absNorm_mem J) (ray_full hc)) ?_ hmove.symm
  exact fun x=>(std_full k A).2 x Submodule.mem_top

theorem all_from_j (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (hk:0<k)
    (hj:ιc (w.val (coordJ ιc o (std k A)))=invJ o (std k A)) :
    Hits ιc o k w 1 := by
  have he:reduce 1 ⊤ (std k A)=std k A:=by
    unfold reduce
    rw [one_mul,inf_eq_left.mpr (std_full k A).1]
  exact observed h B hp hχ w hk one_ne_zero (d:=1) (z:=0)
    (show (1:A)∈(1:Ideal A) from by rw [Ideal.one_eq_top];exact Submodule.mem_top) (by ring) (by rw [he];exact hj)

theorem joint_fix (h:Principal o L) (B:ReciprocalSums.ComplexMultiplication.Analytic.Frame ιc L a b) (hp:Odd p)
    (hχ:Cuts (-(p:ℚ)) χ) (hu:∀x:A,IsUnit x→x=1 ∨ x= -1)
    (hk:0<k) (ht:0<t) (hco:k.Coprime t)
    (h₁:w.val (coordJ ιc o (std k A))=coordJ ιc o (std k A))
    (h₂:w.val (coordJ ιc o (std t A))=coordJ ιc o (std t A)) :
    Hits ιc o (k*t) w 1 := by
  obtain ⟨J,c,hJ,hc,hi⟩:=ray_action h B hp hχ w (Nat.mul_pos hk ht)
  obtain ⟨u,v,hu',hv,eq⟩:=ray_scalar h B hp hχ hk hJ hc.mem (hi k (dvd_mul_right ..)) h₁
  obtain ⟨a,b,ha,_,eq'⟩:=ray_scalar h B hp hχ ht hJ hc.mem (hi t (dvd_mul_left ..)) h₂
  have hc':Generator J (t*k) c:=by rwa [Nat.mul_comm t k]
  apply all_from_j h B hp hχ (Nat.mul_pos hk ht)
  exact (hi _ (dvd_refl _)).trans (invJ_eq o (mul_ne_zero ha hu') (mul_ne_zero ha hv)
    (scales_synchronized hu (restrict_generator hc) (restrict_generator hc') hu' hv ha eq eq' hco))

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.PrincipalTest
end
