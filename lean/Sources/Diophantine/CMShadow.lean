import DotsCMCuspDiff
import ReceiverCMDeletion

/-! CP325. Finite pieces of one actual Taylor series, not a choice of
truncation. Integrality is simultaneous in the complex and 2-adic embeddings.
No map on the whole of the complex numbers is introduced. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.DyadicJet
open Filter Topology Finset
open scoped Classical

def Link (x : ℂ) (e : ZMod 2) : Prop :=
  ∃ r : ℚ, x = (r:ℂ) ∧ ∃ u : ℤ_[2], (u:ℚ_[2]) = (r:ℚ_[2]) ∧ PadicInt.toZMod u = e

def Whole (x : ℂ) := ∃ e : ZMod 2, Link x e

variable {x y : ℂ} {e d : ZMod 2}

theorem Link.int (n : ℤ) : Link n n :=
  ⟨n, by simp,n,by simp,by simp⟩

theorem Link.zero : Link 0 0 := by simpa using Link.int 0
theorem Link.one : Link 1 1 := by simpa using Link.int 1
theorem Link.two : Link 2 0 := by
  have h : (2:ZMod 2)=0 := by decide
  simpa [h] using Link.int 2

theorem Link.add (hx : Link x e) (hy : Link y d) : Link (x+y) (e+d) := by
  obtain ⟨a,rfl,u,h₁,rfl⟩ := hx;obtain ⟨b,rfl,v,h₂,rfl⟩ := hy
  exact ⟨a+b,by simp,u+v,by simp [h₁,h₂],map_add _ _ _⟩

theorem Link.sub (hx : Link x e) (hy : Link y d) : Link (x-y) (e-d) := by
  obtain ⟨a,rfl,u,h₁,rfl⟩ := hx;obtain ⟨b,rfl,v,h₂,rfl⟩ := hy
  exact ⟨a-b,by simp,u-v,by simp [h₁,h₂],map_sub _ _ _⟩

theorem Link.mul (hx : Link x e) (hy : Link y d) : Link (x*y) (e*d) := by
  obtain ⟨a,rfl,u,h₁,rfl⟩ := hx;obtain ⟨b,rfl,v,h₂,rfl⟩ := hy
  exact ⟨a*b,by simp,u*v,by simp [h₁,h₂],map_mul _ _ _⟩

theorem Link.small {r : ℚ} (hr : ‖(r:ℚ_[2])‖<1) : Link r 0 := by
  let u : ℤ_[2] := ⟨(r:ℚ_[2]),hr.le⟩
  refine ⟨r,rfl,u,rfl,?_⟩
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits]
  exact hr

theorem Link.close (h : Link x e) (n : ℤ) (he : e=(n:ZMod 2)) :
    ∃ r : ℚ, x=(r:ℂ) ∧ ‖(r:ℚ_[2]) - (n:ℚ_[2])‖ < 1 := by
  obtain ⟨r,hx,u,hu,hz⟩ := h
  have hh : PadicInt.toZMod (u - (n:ℤ_[2]))=0 := by
    rw [map_sub,map_intCast,hz,he,sub_self]
  rw [←RingHom.mem_ker,PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,
    PadicInt.mem_nonunits,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_intCast,hu] at hh
  exact ⟨r,hx,hh⟩

theorem Link.whole (hx : Link x e) : Whole x := ⟨e,hx⟩
theorem Whole.mul (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨_,hx⟩ := hx;obtain ⟨_,hy⟩ := hy
  exact (hx.mul hy).whole

theorem Link.mul_any (hx : Link x 0) (hy : Whole y) : Link (x*y) 0 := by
  obtain ⟨_,hy⟩ := hy;simpa only [zero_mul] using hx.mul hy

theorem Whole.sum {s : Finset ℕ} {u : ℕ → ℂ} (h : ∀ i ∈ s, Whole (u i)) :
    Whole (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact Link.zero.whole
  | @insert k s hn ih =>
    rw [sum_insert hn]
    obtain ⟨_,hx⟩ := h k (mem_insert_self _ _)
    obtain ⟨_,hy⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    exact (hx.add hy).whole

theorem Link.cancel {n : ℕ} (ho : Odd n) (h : Link ((n:ℂ)*x) e) : Link x e := by
  obtain ⟨a,ha,u,hu,he⟩ := h
  have hn : n ≠ 0 := fun h => (by have hh:=ho; simp [h] at hh)
  let v : ℤ_[2] := u * ↑(oddUnit n ho)⁻¹
  have hv : v*n=u := by
    unfold v; rw [mul_assoc]
    exact (congrArg (u * ·) (oddUnit n ho).inv_mul).trans (mul_one _)
  refine ⟨a/n,?_,v,?_,?_⟩
  · rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hn),mul_comm]; exact ha
  · rw [Rat.cast_div,Rat.cast_natCast,eq_div_iff (Nat.cast_ne_zero.mpr hn),←hu]
    exact congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) hv
  · have hx := congrArg (PadicInt.toZMod (p:=2)) hv
    rw [map_mul,map_natCast,ZMod.natCast_eq_one_iff_odd.mpr ho,mul_one,he] at hx
    exact hx

def term (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial:ℂ)

variable {f g : ℂ → ℂ} {n : ℕ}

@[simp] theorem term_zero (f : ℂ → ℂ) : term f 0 = f 0 := by simp [term]

theorem term_same (h : f =ᶠ[𝓝 (0:ℂ)] g) (n : ℕ) : term f n = term g n := by
  rw [term,term,h.iteratedDeriv_eq n]

theorem term_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    term (fun t => f t * g t) n = ∑ i ∈ range (n+1), term f i * term g (n-i) := by
  simp only [term,iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by have := mem_range.mp hi;omega)]
  field_simp [Nat.factorial_ne_zero]

theorem term_scale (a : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    term (fun t => a * f t) n=a * term f n := by
  rw [term,term,iteratedDeriv_const_mul_field,mul_div_assoc]

theorem term_add (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    term (fun t => f t + g t) n = term f n + term g n := by
  rw [term,term,term,iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt,add_div]

theorem term_sub (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    term (fun t => f t - g t) n = term f n - term g n := by
  rw [term,term,term,iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt,sub_div]

theorem term_deriv (f : ℂ → ℂ) (n : ℕ) :
    term (deriv f) n = ((n+1:ℕ):ℂ) * term f (n+1) := by
  rw [term,term,←iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul]
  have h : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  field_simp [Nat.factorial_ne_zero]

structure Through (n : ℕ) (f : ℂ → ℂ) : Prop where
  ana : AnalyticAt ℂ f 0
  integral : ∀ i ≤ n, Whole (term f i)

theorem Through.mul (hf : Through n f) (hg : Through n g) :
    Through n (fun t => f t * g t) := by
  refine ⟨hf.ana.mul hg.ana,?_⟩
  intro k hk
  rw [term_mul hf.ana hg.ana]
  exact Whole.sum <| fun i hi => (hf.integral i (by have := mem_range.mp hi;omega)).mul
    (hg.integral (k-i) (by omega))

theorem Through.mul_drop (hf : Through (n+1) f) (hf₀ : f 0=0) (hg : Through n g) :
    Through (n+1) (fun t => f t * g t) := by
  refine ⟨hf.ana.mul hg.ana,?_⟩
  intro k hk
  rw [term_mul hf.ana hg.ana]
  refine Whole.sum fun i hi => ?_
  by_cases hz : i=0
  · rw [hz,term_zero,hf₀,zero_mul];exact Link.zero.whole
  exact (hf.integral i (by have := mem_range.mp hi;omega)).mul
    (hg.integral (k-i) (by omega))

theorem Through.scale (hf : Through n f) (hx : Whole x) : Through n (fun t => x * f t) := by
  refine ⟨analyticAt_const.mul hf.ana,?_⟩
  intro i hi
  rw [term_scale]
  exact hx.mul (hf.integral i hi)

theorem Through.one_sub (hf : Through n f) : Through n (fun t => 1-f t) := by
  refine ⟨analyticAt_const.sub hf.ana,?_⟩
  intro i hi
  rw [term_sub analyticAt_const hf.ana]
  obtain ⟨e,he⟩ := hf.integral i hi
  cases i with
  | zero => rw [term_zero]; exact (Link.one.sub he).whole
  | succ j =>
    have hc : term (fun _ : ℂ => (1:ℂ)) (j+1)=0 := by
      simp [term,iteratedDeriv_const]
    rw [hc]; exact (Link.zero.sub he).whole

theorem Through.extend (hf : Through n f) (he : Whole (term f (n+1))) :
    Through (n+1) f := by
  refine ⟨hf.ana, fun i hi => ?_⟩
  rcases hi.eq_or_lt with h | h
  · rw [h];exact he
  exact hf.integral i (by omega)

variable {m : ℚ} {N : ℕ} {b : ℕ → ℤ}

theorem slope (m : ℚ) (hb : Allow N b) (i : ℕ) :
    Link (term (deriv (eichlerDisk m N b)) i) (a m N b (i+1)) := by
  have h : term (deriv (eichlerDisk m N b)) i=(a m N b (i+1):ℂ) := by
    rw [term_deriv,term,eichler_taylor m hb,coeff]
    have hn : ((i+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [Nat.factorial_ne_zero]
  rw [h]
  exact Link.int _

end DotsCurve.Center.Receiver.CM.QSeries.DyadicJet
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.Link.cancel
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.term_mul
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.Through.mul_drop
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.slope
end

/-! CP326. Simultaneous induction on the true invariant differential
and the reciprocal coordinate on the actual smooth complex branch. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries.DyadicJet
open Filter Topology Finset
open scoped Classical

variable {L : PeriodPair} {α β : ℂ} (D : DotsCM.Analytic.Mark L α β)
    {m δ : ℚ} {N : ℕ}

private theorem stepU {F U H : ℂ → ℂ} {n : ℕ} {e : ZMod 2}
    (hf : Through n F) (hu : Through n U) (hh : Through n H)
    (hm : Link m 1) (hd : Whole δ)
    (hs : deriv U =ᶠ[𝓝 (0:ℂ)] fun t => F t *
      (1+(δ:ℂ)^2*U t^2*((1+(m:ℂ))-2*(m:ℂ)*H t)))
    (he : Link (term F n) e) :
    Link (((n+1:ℕ):ℂ) * term U (n+1)) e := by
  let A := fun t => ((δ:ℂ)*(δ:ℂ))*(F t*(U t*U t))
  have hA : Through n A := (hf.mul (hu.mul hu)).scale (hd.mul hd)
  have h' : deriv U =ᶠ[𝓝 (0:ℂ)] fun t =>
      F t+(1+(m:ℂ))*A t-2*(m:ℂ)*(A t*H t) := by
    filter_upwards [hs] with t ht
    rw [ht];unfold A;ring
  have hp : Link (1+(m:ℂ)) 0 := by
    have h := Link.one.add hm
    rw [show (1:ZMod 2)+1=0 by decide] at h
    exact h
  have hq : Link (2*(m:ℂ)) 0 := by simpa using Link.two.mul hm
  have hy := he.add (hp.mul_any (hA.integral n le_rfl))
  have hz := hq.mul_any ((hA.mul hh).integral n le_rfl)
  have h₁ : AnalyticAt ℂ (fun t => (1+(m:ℂ))*A t) 0 := analyticAt_const.mul hA.ana
  have h₂ : AnalyticAt ℂ (fun t => 2*(m:ℂ)*(A t*H t)) 0 :=
    analyticAt_const.mul (hA.ana.mul hh.ana)
  have h₃ : AnalyticAt ℂ (fun t => F t+(1+(m:ℂ))*A t) 0 := hf.ana.add h₁
  rw [←term_deriv, term_same h' n,term_sub h₃ h₂,term_add hf.ana h₁,
    term_scale (1+(m:ℂ)) A n,term_scale (2*(m:ℂ)) (fun t => A t*H t) n]
  simpa only [add_zero,sub_zero] using hy.sub hz

private theorem stepH {U H : ℂ → ℂ} {n : ℕ}
    (hu : Through (n+1) U) (hu₀ : U 0=0) (hh : Through n H)
    (hm : Link m 1) (hd : Whole δ)
    (hs : H =ᶠ[𝓝 (0:ℂ)] fun t =>
      (δ:ℂ)^2*U t^2*(1-H t)*(1-(m:ℂ)*H t)) : Through (n+1) H := by
  have he : H =ᶠ[𝓝 (0:ℂ)] fun t => ((δ:ℂ)*(δ:ℂ)) *
      ((U t*(1-H t))*(U t*(1-(m:ℂ)*H t))) := by
    filter_upwards [hs] with t ht
    conv => lhs;rw [ht]
    ring
  refine hh.extend ?_
  rw [term_same he (n+1)]
  exact (((hu.mul_drop hu₀ hh.one_sub).mul
    (hu.mul_drop hu₀ (hh.scale hm.whole).one_sub)).scale (hd.mul hd)).integral _ le_rfl

private theorem stages (he : WP.lam L α β=(m:ℂ)) (h2 : 2∣N) (hd : δ≠0)
    (hm : Link m 1) (hδ : Whole δ) (n : ℕ) :
    Through n (reading D m N 0 δ) ∧ Through n (ground D m N 0 δ) ∧
    Link (term (reading D m N 0 δ) n) (a m N 0 n) := by
  let U := reading D m N 0 δ
  let H := ground D m N 0 δ
  have hu : AnalyticAt ℂ U 0 := reading_analytic D m (allow_zero N) hd
  have hh : AnalyticAt ℂ H 0 := ground_analytic D m (allow_zero N) hd
  have hu₀ : U 0=0 := reading_zero D _ _ _ _
  have hh₀ : H 0=0 := ground_zero D _ _ _ _
  induction n with
  | zero =>
    have hu' : Through 0 U := by
      refine ⟨hu,fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi,term_zero,hu₀]
      exact Link.zero.whole
    have hh' : Through 0 H := by
      refine ⟨hh,fun i hi => ?_⟩
      rw [Nat.eq_zero_of_le_zero hi,term_zero,hh₀]
      exact Link.zero.whole
    exact ⟨hu',hh',by rw [term_zero,reading_zero,a_zero,Int.cast_zero];exact Link.zero⟩
  | succ n ih =>
    have hf : Through n (deriv (eichlerDisk m N 0)) :=
      ⟨(disk_analytic m (allow_zero N) (t:=0) (by simp)).deriv,
        fun i _ => (slope m (allow_zero N) i).whole⟩
    have hsys := invariant D he (allow_zero N) hd
    have hj : Link (term U (n+1)) (a m N 0 (n+1)) := by
      rcases Nat.even_or_odd (n+1) with h|h
      · have hv : a m N 0 (n+1)=0 := by
          obtain ⟨j,hj⟩ := even_iff_two_dvd.mp h
          rw [hj,a_bad h2]; simp
        rw [hv,Int.cast_zero,term]
        change Link (iteratedDeriv (n+1) (reading D m N 0 δ) _ / _) _
        rw [even_zero D m h2 hd h,zero_div]
        exact Link.zero
      exact Link.cancel h (stepU hf ih.1 ih.2.1 hm hδ
        (hsys.mono fun _ t => t.2) (slope m (allow_zero N) n))
    have hu' := ih.1.extend hj.whole
    exact ⟨hu',stepH hu' hu₀ ih.2.1 hm hδ (hsys.mono fun _ t => t.1),hj⟩

theorem links (he : WP.lam L α β=(m:ℂ)) (h2 : 2∣N) (hd : δ≠0)
    (hm : ‖1-(m:ℚ_[2])‖<1) (hδ : ‖(δ:ℚ_[2])‖≤1) (n : ℕ) :
    Link (term (reading D m N 0 δ) n) (a m N 0 n) := by
  have ht : Link (1 - (m:ℂ)) 0 := by
    have h : ‖((1-m:ℚ):ℚ_[2])‖<1 := by simpa using hm
    simpa using Link.small h
  have hm' : Link m 1 := by
    simpa only [sub_sub_cancel,sub_zero] using Link.one.sub ht
  let u : ℤ_[2] := ⟨(δ:ℚ_[2]),hδ⟩
  exact (stages D he h2 hd hm' ⟨PadicInt.toZMod u,δ,rfl,u,rfl,rfl⟩ n).2.2

theorem primitive_mod (m : ℚ) (hz : N ≠ 0) (h2 : 2∣N) (n : ℕ) :
    PadicInt.toZMod (PowerSeries.coeff n (primitive m N)) = (a m N 0 n:ZMod 2) := by
  by_cases hk : keep N n
  · have hp := congrArg (PadicInt.toZMod (p:=2)) (primitive_mul m hk)
    rw [map_mul,map_natCast,ZMod.natCast_eq_one_iff_odd.mpr hk.1,mul_one,map_intCast] at hp
    rw [a_keep m 0 hz h2 hk]
    exact hp
  have hfree := mt (free_iff hz h2 (n:=n)).mp hk
  unfold free at hfree
  push Not at hfree
  obtain ⟨p,hp,hpn⟩ := hfree
  obtain ⟨hpr,hpN,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_toList.mp hp)
  let _ : Fact p.Prime := ⟨hpr⟩
  rw [primitive,PowerSeries.coeff_mk,dite_eq_right hk,map_zero]
  obtain ⟨j,rfl⟩ := hpn
  rw [a_bad hpN]
  simp

theorem true_shadow (he : WP.lam L α β=(m:ℂ)) (hz : N≠0) (h2 : 2∣N) (hd : δ≠0)
    (hm : ‖1-(m:ℚ_[2])‖<1) (hδ : ‖(δ:ℚ_[2])‖≤1) :
    ∃ (Q : PowerSeries ℚ) (W : PowerSeries ℤ_[2]),
      (∀ n : ℕ, term (reading D m N 0 δ) n = ((PowerSeries.coeff n Q:ℚ):ℂ) ∧
        ‖((PowerSeries.coeff n Q:ℚ):ℚ_[2]) - (a m N 0 n:ℚ_[2])‖<1) ∧
      PowerSeries.map (algebraMap ℚ ℚ_[2]) Q = PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) W ∧
      PowerSeries.map PadicInt.toZMod W = PowerSeries.map PadicInt.toZMod (primitive m N) := by
  have h := links D he h2 hd hm hδ
  unfold Link at h
  choose r hr hu using h
  choose u hv hmod using hu
  refine ⟨PowerSeries.mk r,PowerSeries.mk u,?_,?_,?_⟩
  · intro n
    rw [PowerSeries.coeff_mk]
    refine ⟨hr n,?_⟩
    obtain ⟨t,ha,hh⟩ := (links D he h2 hd hm hδ n).close (a m N 0 n) rfl
    rw [hr n] at ha
    have hx : r n=t := by exact_mod_cast ha
    rwa [hx]
  · apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_mk,
      PowerSeries.coeff_mk,PadicInt.algebraMap_apply,hv]
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℚ_[2]) (r n)
  · apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_mk,hmod,
      primitive_mod m hz h2]

end DotsCurve.Center.Receiver.CM.QSeries.DyadicJet
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.links
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.primitive_mod
#print axioms DotsCurve.Center.Receiver.CM.QSeries.DyadicJet.true_shadow
end