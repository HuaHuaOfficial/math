import ReciprocalSums.LevelStructures.CrossKHonda
import ReciprocalSums.LevelStructures.CrossKV
import ReciprocalSums.PrincipalSeries.Jet

/-! The actual three-root disk has an integral regular coordinate,
with the same rational differential multiplier at all primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.ComplexFrame
open PowerSeries Filter Topology
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Germ (D D_mul D_sq D_C)
open ReciprocalSums.EllipticCurves.Loom.Jacobi.Lens (Jet taylor taylor_zero embed tail Cone)
open Jacobi (stream leftScale rightScale integral_of_cone)
open scoped Classical

variable {α β δ:ℚ} {N:ℕ} (F:ComplexFrame α β)

lemma actual_derivative (α β:ℚ) (N:ℕ) :
    Jet (deriv (Series.eichlerDisk (E α β) N 0)) (embed ℂ (tail (stream α β N))) :=by
  refine ⟨(Series.disk_analytic (E α β) (allowed N) (t:=0) (by simp)).deriv,?_⟩
  ext n
  rw [taylor,coeff_mk,←iteratedDeriv_succ',Series.eichler_taylor (E α β) (allowed N),Series.coeff,
    embed,coeff_map,tail,coeff_mk,stream,coeff_mk,Int.coe_castRingHom]
  have hn:((n+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [Nat.factorial_succ,Nat.cast_mul]
  field_simp [Nat.factorial_ne_zero]


theorem cone_realized (N:ℕ) (hd:δ≠0) :
    Cone (C (α:ℂ)*(C (δ:ℂ))^2) (C (β:ℂ)*(C (δ:ℂ))^2)
      (embed ℂ (tail (stream α β N)))
      (taylor fun z=>(δ:ℂ)^2*F.Xreg (disk α β N) δ z) :=by
  let x:=taylor (F.Xreg (disk α β N) δ)
  let y:=taylor (F.Yreg (disk α β N) δ)
  let H:=embed ℂ (tail (stream α β N))
  have hx:Jet (F.Xreg (disk α β N) δ) x:=⟨F.X_analytic (disk α β N) hd,rfl⟩
  have hy:Jet (F.Yreg (disk α β N) δ) y:=⟨F.Y_analytic (disk α β N) hd,rfl⟩
  have hf:Jet (deriv (disk α β N).f) H:=actual_derivative α β N
  have hs:=F.cusp_system (disk α β N) hd
  have hq:=hy.sq.same ((hx.mul (hx.sub (Jet.parameter.sq.scale (α:ℂ)))).mul
      (hx.sub (Jet.parameter.sq.scale (β:ℂ)))) (hs.mono fun _ e=>e.1)
  have ht:=(hx.euler.sub (hx.scale 2)).same ((hf.scale (2*(δ:ℂ))).mul hy)
      (hs.mono fun _ e=>e.2)
  rw [map_ofNat,map_mul,map_ofNat] at ht
  have hD:ReciprocalSums.EllipticCurves.Loom.Jacobi.Germ.D ((C (δ:ℂ))^2*x)-2*((C (δ:ℂ))^2*x)=2*(C (δ:ℂ))^3*H*y:=by
    rw [D_mul,D_sq,D_C]
    linear_combination (C (δ:ℂ))^2*ht
  unfold Cone
  rw [(hx.scale ((δ:ℂ)^2)).eq,map_pow,hD]
  linear_combination 4*(C (δ:ℂ))^6*H^2*hq

lemma left_relation (α β:ℚ) (N:ℕ) :
    embed ℂ (4*C (leftScale α β N))=C (α:ℂ)*(C (amp α β N:ℂ))^2:=by
  rw [embed,map_mul,map_ofNat,map_C,Int.coe_castRingHom,←map_pow,←map_mul]
  have he:((4:ℂ)*((leftScale α β N:ℤ):ℂ))=(α:ℂ)*(amp α β N:ℂ)^2:=by
    unfold leftScale amp
    push_cast
    rw [Rat.cast_def]
    have hd:(α.den:ℂ)≠0:=Nat.cast_ne_zero.mpr α.den_ne_zero
    field_simp
    ring
  rw [←he,map_mul,map_ofNat]

lemma right_relation (α β:ℚ) (N:ℕ) :
    embed ℂ (4*C (rightScale α β N))=C (β:ℂ)*(C (amp α β N:ℂ))^2:=by
  rw [rightScale,left_relation,show amp β α N=amp α β N by unfold amp;ring]

theorem actual_integral (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (hN:0<N) (hs:Series.cover α β∣N) :
    AnalyticAt ℂ (regularX F N) 0 ∧
    ∃u:ℤ⟦X⟧,∀n:ℕ,iteratedDeriv n (regularX F N) 0=
      ((coeff n u:ℤ):ℂ)*(n.factorial:ℂ):=by
  have hd:=amp_ne α β hN
  have hδ:(amp α β N:ℂ)≠0:=by exact_mod_cast hd
  have ht:constantCoeff (taylor (regularX F N))=1:=by
    rw [taylor_zero,regularX,X_zero]
    field_simp
  have hc:=cone_realized F N hd
  rw [←right_relation α β N,←left_relation α β N] at hc
  obtain ⟨u,hu⟩:=integral_of_cone ha hb hab hs ht hc
  refine ⟨analyticAt_const.mul (F.X_analytic (disk α β N) hd),u,?_⟩
  intro n
  have he:=congrArg (coeff n) hu
  rw [taylor,coeff_mk,embed,coeff_map,Int.coe_castRingHom] at he
  have hnf:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr n.factorial_ne_zero
  dsimp only at he
  rw [←he]
  field_simp


theorem V_integral (ha:α≠0) (hb:β≠0) (hab:α≠β)
    (hN:0<N) (hs:Series.cover α β∣N) :
    AnalyticAt ℂ (V F N) 0 ∧
    ∃u:ℤ⟦X⟧,∀n:ℕ,iteratedDeriv n (V F N) 0=((coeff n u:ℤ):ℂ)*(n.factorial:ℂ):=by
  obtain ⟨hf,u,hu⟩:=actual_integral F ha hb hab hN hs
  have he:=V_germ F hN
  exact ⟨hf.congr he,u,fun n=>(he.iteratedDeriv_eq n).symm.trans (hu n)⟩

end ReciprocalSums.CrossPrime.Triad.ComplexFrame
