import DotsCMValues
import DotsModelCuspClean

/-! CP339. All tame shifts and the actual dyadic half-turn are controlled
by one period law. The old subgroup is Gamma0(N); after all deletions it
suffices to use Gamma0(N^2). The proof includes even non-squarefree N. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open UpperHalfPlane Matrix Filter Return.Landing QSeries
open scoped MatrixGroups Classical
variable {N r : ℕ} {γ : SL(2,ℤ)}

private theorem frac (γ : SL(2,ℤ)) (z : ℍ) :
    ((γ•z:ℍ):ℂ)=((γ 0 0:ℂ)*z+(γ 0 1:ℂ))/((γ 1 0:ℂ)*z+(γ 1 1:ℂ)) := by
  rw [coe_specialLinearGroup_apply γ z]
  simp

private theorem det_one (γ : SL(2,ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0=1 := by
  have h := γ.property
  rwa [Matrix.det_fin_two] at h

private def unimod (a b c d : ℤ) (h : a*d-b*c=1) : SL(2,ℤ) :=
  ⟨!![a,b;c,d],by rw [Matrix.det_fin_two];exact h⟩

private theorem parity {a b d t : ℤ} (h : a*d-b*(4*t)=1) : ∃ k:ℤ, d-a=2*k := by
  have hi : ((a*d-b*(4*t):ℤ):ZMod 2)=1 := by rw [h,Int.cast_one]
  push_cast at hi
  rw [show (4:ZMod 2)=0 by decide,zero_mul,mul_zero,sub_zero] at hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (d-a) 2).mp
  rw [Int.cast_sub]
  exact (by decide : ∀ x y : ZMod 2, x*y=1 → y-x=0) _ _ hi

theorem half_lift (h2 : 2∣N) (hg : ((N^2:ℕ):ℤ)∣γ 1 0) :
    ∃ θ : SL(2,ℤ), ((N^2:ℕ):ℤ)∣θ 1 0 ∧ ∀z:ℍ, θ•halfTurn z = halfTurn (γ•z) := by
  have h4 : (4:ℤ)∣γ 1 0 := by
    apply dvd_trans _ hg
    have he : 2^2∣N^2 := pow_dvd_pow_of_dvd h2 _
    exact_mod_cast he
  obtain ⟨t,ht⟩ := h4
  have h := det_one γ
  rw [ht] at h
  obtain ⟨k,hk⟩ := parity h
  let a := γ 0 0
  let b := γ 0 1
  let d := γ 1 1
  change d-a=2*k at hk
  have hd : (a+2*t)*(d-2*t)-(b+k-t)*(4*t)=1 := by
    change a*d-b*(4*t)=1 at h
    linear_combination h + 2*t*hk
  refine ⟨unimod _ _ _ _ hd,show ((N^2:ℕ):ℤ) ∣ 4*t by rwa [←ht],fun z => ?_⟩
  have hne : ((4*t:ℤ):ℂ)*z+(d:ℂ)≠0 := by
    intro hs
    apply (γ•z:ℍ).ne_zero
    rw [frac,ht]
    exact div_eq_zero_iff.mpr (Or.inr hs)
  have hk' : (d:ℂ)-a=2*k := by exact_mod_cast hk
  apply UpperHalfPlane.ext
  change _= ((γ•z:ℍ):ℂ)+1/2
  rw [frac,frac,ht]
  change (((a+2*t:ℤ):ℂ)*((z:ℂ)+1/2)+((b+k-t:ℤ):ℂ))/
      (((4*t:ℤ):ℂ)*((z:ℂ)+1/2)+((d-2*t:ℤ):ℂ))=
    ((a:ℂ)*z+b)/(((4*t:ℤ):ℂ)*z+d)+1/2
  push_cast at hne ⊢
  rw [show (4:ℂ)*t*((z:ℂ)+1/2)+(d-2*(t:ℂ))=4*t*z+d by ring]
  rw [div_eq_iff hne,add_mul _ (1/2:ℂ),div_mul_cancel₀ _ hne]
  linear_combination -(1/2)*hk'

theorem multiple_lift (hr : Odd r) (hd : r∣N) (hg : ((N^2:ℕ):ℤ)∣γ 1 0) :
    ∃ θ : SL(2,ℤ), (N:ℤ)∣θ 1 0 ∧ ∀z:ℍ, θ•multiple z r hr = multiple (γ•z) r hr := by
  have hdiv : (r:ℤ)*N∣γ 1 0 := by
    apply dvd_trans _ hg
    have he : r*N∣N^2 := by rw [pow_two];exact mul_dvd_mul hd (dvd_refl _)
    exact_mod_cast he
  obtain ⟨t,ht⟩ := hdiv
  rw [mul_assoc] at ht
  have h := det_one γ
  rw [ht] at h
  have h₀ : γ 0 0 * γ 1 1 - ((r:ℤ)*γ 0 1) * (N*t)=1 := by
    linear_combination h
  refine ⟨unimod _ _ _ _ h₀,dvd_mul_right (N:ℤ) t,fun z => ?_⟩
  apply UpperHalfPlane.ext
  change _=(r:ℂ)*((γ•z:ℍ):ℂ)
  rw [frac,frac,ht]
  change ((γ 0 0:ℂ)*((r:ℂ)*z)+(((r:ℤ)*γ 0 1:ℤ):ℂ))/
      (((N*t:ℤ):ℂ)*((r:ℂ)*z)+(γ 1 1:ℂ))=_
  push_cast
  rw [←mul_div_assoc]
  congr 1 <;> ring

variable {G : Type*} [AddCommGroup G] {Y : ℂ → G} {b : ℕ → ℤ}
    {s : List ℕ} {z : ℍ}

def Level (N : ℕ) (Y : ℂ → G) : Prop :=
  ∀ γ:SL(2,ℤ), (N:ℤ)∣γ 1 0 → ∀z:ℍ, Y (qt ↑(γ•z))=Y (qt z)

omit [AddCommGroup G] in
private theorem pass (hy : Level N Y) (hr : Odd r) (hd : r∣N)
    (hg : ((N^2:ℕ):ℤ)∣γ 1 0) (z : ℍ) :
    Y (qt ↑(γ•z)^r)=Y (qt z^r) := by
  obtain ⟨θ,hθ,h⟩ := multiple_lift hr hd hg
  rw [←qt_multiple _ _ hr,←qt_multiple z _ hr,←h,hy θ hθ]

theorem Level.delete (hy : Level N Y) (h2 : 2∣N) (b : ℕ → ℤ) :
    Level (N^2) (pointChange Y b (tame N).toList) := by
  intro γ hg z
  suffices h : ∀ (rs s : List ℕ), From N (rs++s) → (rs++s).Nodup →
      pointChange Y b rs (qt ↑(γ•z)^s.prod)=pointChange Y b rs (qt z^s.prod) by
    simpa using h (tame N).toList [] (by intro r hr;simpa using hr)
      (by rw [List.append_nil];exact Finset.nodup_toList _)
  intro rs
  induction rs with
  | nil =>
    intro s hs hn
    rw [List.nil_append] at hs hn
    obtain ⟨θ,hθ,h'⟩ := half_lift h2 hg
    have ha := pass hy hs.odd (hs.dvd hn) hθ (halfTurn z)
    rw [h',qt_halfTurn,qt_halfTurn,hs.odd.neg_pow,hs.odd.neg_pow] at ha
    rw [pointChange,pointChange,pass hy hs.odd (hs.dvd hn) hg z,ha]
  | cons r rs ih =>
    intro s hs hn
    rw [List.cons_append] at hs hn
    have he : (rs++r::s).Perm (r::(rs++s)) := List.perm_middle
    have hp : From N (rs++r::s) := fun x hx => hs x (he.mem_iff.mp hx)
    have ha := ih (r::s) hp (he.nodup_iff.mpr hn)
    rw [List.prod_cons,mul_comm r s.prod,pow_mul,pow_mul] at ha
    rw [pointChange,pointChange,ih s hs.tail (List.nodup_cons.mp hn).2,ha]

variable {L : PeriodPair} {m δ : ℚ} {α β : ℂ}
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))

def Modular (N : ℕ) (b : ℕ → ℤ) (δ : ℚ) : Prop :=
  ∀ γ:SL(2,ℤ), (N:ℤ) ∣ γ 1 0 → ∀ z:ℍ,
    arg m N b ((δ:ℂ)/E.r) ↑(γ•z)-arg m N b ((δ:ℂ)/E.r) ↑z ∈ L.lattice

theorem modular_iff : Modular (m:=m) E N b δ ↔
    Level N (fun t => periodMap E he (variableAt E m N b δ t)) := by
  simp only [Modular,←period_kernel E he,map_sub,sub_eq_zero]
  rfl

theorem disk_squared (m : ℚ) (N : ℕ) : eichlerDisk m (N^2) 0=eichlerDisk m N 0 := by
  funext t
  refine tsum_congr (fun n => ?_)
  have ha : a m (N^2) 0 n=a m N 0 n := by
    by_cases hn : n=0
    · simp [hn,a_zero]
    simp only [a,ite_eq_right hn]
    apply Finset.prod_congr rfl
    intro p hp
    have he : p∣N^2 ↔ p∣N :=
      ⟨(Nat.mem_primeFactors.mp hp).1.dvd_of_dvd_pow,fun h => dvd_pow h (by decide)⟩
    simp only [factor,he]
  simp only [coeff,ha]

theorem scaled_identity (N k : ℕ) (δ : ℚ) (z : ℍ) :
    periodMap E he (arg m (N^2) 0 ((((k:ℚ)*effective N δ:ℚ):ℂ)/E.r) z) =
    k • periodMap E he (variableAt E m N 0 (effective N δ) (qt z)) := by
  rw [←map_nsmul]
  congr 1
  simp only [arg,variableAt,eichler,qt,disk_squared,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  ring

include he in
theorem cleared_modular (hN : 1<N) (hd : 2∣N) (hb : Allow N b)
    (hp : Modular (m:=m) E N b δ) (k : ℕ) :
    Modular (m:=m) E (N^2) 0 ((k:ℚ)*effective N δ) := by
  intro γ hg z
  rw [←period_kernel E he,map_sub,sub_eq_zero,scaled_identity,scaled_identity]
  have hx := ((modular_iff E he).mp hp).delete hd b γ hg z
  rw [point_scaled E he δ hb (by omega) hd (qt_small (γ•z:ℍ).im_pos),
    point_scaled E he δ hb (by omega) hd (qt_small z.im_pos)] at hx
  rw [hx]

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.half_lift
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.multiple_lift
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.Level.delete
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.disk_squared
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.cleared_modular
end

/-! CP340. For any fixed positive integer k, every sufficiently high
dyadic CM value of the integral, full, elliptic deletion survives
multiplication by k. The regularity cutoff comes from the fixed level
N² model of the DELETED map multiplied by k, not from an assumption
on the denominator at any CM point. The old period relation remains
an explicit hypothesis; k is fixed before the cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.AxisPair
open Tate Velu UpperHalfPlane Filter Return Return.Landing
open AstraSelmer G5.AstraFrob DotsCurve.Good DotsCurve.TateImage WeierstrassCurve
open scoped Classical nonZeroDivisors MatrixGroups
open _root_.DotsCurve.Center.Receiver.CM.Dyadic
open QSeries

variable {A : Type} [CommRing A] {p N n q : ℕ} {f : Form p N}
    {o : Oriented A f} {e : A →+* ℤ_[2]}
    {π : A →+* ZMod N} {I : Ideal A} {D : Fibre e o n} {u : U n}
    {z : ℍ} {ιc : AA →+* ℂ}
    {m δ : ℚ} {b : ℕ → ℤ} {M : Model} {V : ℂ →+ Points (m:ℂ)} {c : ℂ}
    {L : PeriodPair} {α β : ℂ}

theorem analytic_ne {hN : 1<N} (hm : m≠0) (hl : m≠1) (h : Param M m hN b V c)
    (hs : Landing.chart M N z 2≠0) : V (arg m N b c z)≠0 := by
  rw [chart_val M hN z] at hs
  have hr : (leg (m:ℂ)).Nonsingular (coords M (bothJ hN z)) :=
    smooth_proj (delta_ne (by exact_mod_cast hm) (by exact_mod_cast hl)) (h z).1 ⟨2,hs⟩
  rw [arg,←(h z).2 hr,toPoint,Projective.Point.toAffine_of_Z_ne_zero hr hs]
  exact Affine.Point.some_ne_zero _

theorem fixed_order (o : Oriented A f)
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hN : 1<N) (hd : 2∣N) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) {k : ℕ} (hk : 0<k) :
    ∃ b₀ : ℕ, ∀ {n : ℕ}, b₀≤n → ∀ {e : A →+* ℤ_[2]} {D : Fibre e o n}
      {I : Ideal A} {u : U n} {z : ℍ}, Clean I 2 → Shape o (D.orbit I u) z →
        k • periodMap E he (variableAt E m N 0 (effective N δ) (qt z)) ≠ 0 := by
  have hn : 1<N^2 := one_lt_pow₀ hN (by decide)
  have hb' : Allow (N^2) 0 := by intro r _ _;simp
  have hc : (k:ℚ)*effective N δ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (effective_ne N hδ)
  obtain ⟨W,hW,ht⟩ := param_period E he hn hb' hc (cleared_modular E he hN hd hb hp k)
  obtain ⟨B,hB⟩ := chart_finite W hn (ht.mono fun _ hu => hu.1)
  obtain ⟨b₀,h₀⟩ := avoids o B
  refine ⟨b₀,?_⟩
  intro n hn' e D I u z hi hz
  rw [←scaled_identity E he N k δ z]
  apply analytic_ne hm hl hW
  intro he'
  obtain ⟨γ,hγ⟩ := hB z he'
  exact h₀ hn' hi hz γ hγ

variable [NeZero N] [IsDedekindDomain A] [CharZero A] [Ring.HasFiniteQuotients A]
    [Fintype (ClassGroup A)] [Fact p.Prime]
    [Algebra.IsQuadraticExtension ℤ A] [Module.Finite ℤ A]

theorem all_large (o : Oriented A f) (S : DyadicAt p π)
    (hN : 1<N) (hd : 2∣N) (ho : p%8=7)
    (hfans : Fans π) (hu : ∀x:A, IsUnit x → x=1 ∨ x= -1)
    (E : DotsCM.Analytic.Mark L α β) (he : WP.lam L α β=(m:ℂ))
    (hm : m≠0) (hl : m≠1) (hb : Allow N b)
    (hδ : δ≠0) (hp : Modular (m:=m) E N b δ) :
    ∃ M : Model, Param M m hN b (periodMap E he) ((δ:ℂ)/E.r) ∧
      ∀ k:ℕ, 0<k → ∃ b₀:ℕ, ∀ n:ℕ, b₀≤n →
      ∀ (D:Fibre S.e o (n+1)) {q:ℕ} (R:Reps A N q)
        (τ:ℕ → Disk A (n+1) ≃ Disk A (n+1)), Acts D π R τ →
      ∀ (ιc:AA →+* ℂ) (j:Disk A (n+1)),
      k • Tube.changePoints τ b (read ιc M m ∘ D.genuine π R) (tame N).toList j ≠ 0 := by
  obtain ⟨W,hW,ht⟩ := param_period E he hN hb hδ hp
  obtain ⟨b₁,h₁⟩ := chart_safe o W hN (ht.mono fun _ hi => hi.1)
  refine ⟨W,hW,fun k hk => ?_⟩
  obtain ⟨b₂,h₂⟩ := fixed_order o E he hm hl hN hd hb hδ hp hk
  refine ⟨max b₁ b₂,?_⟩
  intro n hn D q R τ hτ ιc j hk'
  have hs : Safe D N W := fun hi hz => h₁ (by omega) hi hz
  obtain ⟨z,hz,hy⟩ := changed_level hd ho hfans hu hτ E he hm hl hW hb hs ιc j
  apply h₂ (by omega) ((R.hN _).smaller hd) hz
  rw [←hy,←map_nsmul,hk',map_zero]

end DotsCurve.Center.Receiver.CM.AxisPair
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.analytic_ne
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.fixed_order
#print axioms DotsCurve.Center.Receiver.CM.AxisPair.all_large
end