import ReciprocalSums.LevelStructures.CrossKTarget
import ReciprocalSums.CMForms.CMOrder

/-! Exact deletion and level change for the original three-root period map.
The normalization acts on the argument and never twists the rational curve. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.EllipticCurves.Center.Receiver.CM (tame)
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries (trim Allow allow_trim pointChange effective qt qt_small)
open scoped Classical MatrixGroups
namespace Series
open Finset
variable {N p : ℕ} {b : ℕ → ℤ} {t : ℂ}
theorem a_congr (m : WeierstrassCurve ℚ) (b c : ℕ → ℤ) (N n : ℕ)
    (he : ∀ p ∈ n.primeFactors, p ∣ N → b p=c p) :
    a m N b n=a m N c n := by
  by_cases hn : n=0
  · simp [hn,a_zero]
  simp only [a,ite_eq_right hn]
  refine Finset.prod_congr rfl fun p hp => ?_
  unfold factor
  by_cases h : p ∣ N
  · rw [he p hp h]
  · simp [h]

private theorem cut (m : WeierstrassCurve ℚ) (b : ℕ → ℤ) [Fact p.Prime] (hp : p ∣ N) (n : ℕ) :
    coeff m N (trim b [p]) n =
      coeff m N b n - ((b p:ℂ)/p) * (if p ∣ n then coeff m N b (n/p) else 0) := by
  by_cases hd : p∣n
  · obtain ⟨j,rfl⟩ := hd
    rw [ite_eq_left (dvd_mul_right p _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    unfold coeff
    rw [a_bad hp,a_bad hp]
    simp only [trim,List.mem_singleton,ite_true,zero_mul,Int.cast_zero,zero_div,
      Int.cast_mul,Nat.cast_mul,div_mul_div_comm,sub_self]
  rw [ite_eq_right hd,mul_zero,sub_zero]
  unfold coeff
  rw [a_congr m (trim b [p]) b N n]
  intro r hr _
  have h : r≠p := by
    intro he
    exact hd (he ▸ (Nat.mem_primeFactors.mp hr).2.1)
  simp [trim,h]

theorem disk_cut (m : WeierstrassCurve ℚ) (hb : Allow N b) [Fact p.Prime] (hp : p ∣ N)
    (ht : ‖t‖ < 1) :
    eichlerDisk m N (trim b [p]) t =
      eichlerDisk m N b t - ((b p:ℂ)/p)*eichlerDisk m N b (t^p) := by
  have h := (Fact.out : p.Prime).pos
  have hi : Function.Injective (fun i : ℕ => p*i) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left h he
  have hs : HasSum (fun n : ℕ => (if p∣n then coeff m N b (n/p) else 0)*t^n)
      (eichlerDisk m N b (t^p)) := by
    refine (hi.hasSum_iff (fun n hn => ?_)).mp ?_
    · have hn' : ¬p∣n := fun ⟨j,hj⟩ => hn ⟨j,hj.symm⟩
      rw [ite_eq_right hn',zero_mul]
    have hu : ‖t^p‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht h.ne'
    refine (absolutely m hb hu).hasSum.congr_fun (fun n => ?_)
    simp only [Function.comp_apply,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ h,pow_mul]
  refine (absolutely m (allow_trim hb [p]) ht).hasSum.unique ?_
  refine ((absolutely m hb ht).hasSum.sub (hs.mul_left ((b p:ℂ)/p))).congr_fun fun n => ?_
  simp only [cut m b hp n,sub_mul,mul_assoc]

theorem disk_twist (m : WeierstrassCurve ℚ) (hb : Allow N b) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
    eichlerDisk m N b t - eichlerDisk m N b (-t) =
      2*eichlerDisk m N (trim b [2]) t := by
  have ht' : ‖-t‖<1 := by simpa using ht
  refine ((absolutely m hb ht).hasSum.sub (absolutely m hb ht').hasSum).unique ?_
  refine ((absolutely m (allow_trim hb [2]) ht).hasSum.mul_left 2).congr_fun fun n => ?_
  rcases Nat.even_or_odd n with he|ho
  · rw [he.neg_pow,sub_self]
    obtain ⟨i,rfl⟩ := even_iff_two_dvd.mp he
    simp [coeff,a_bad h2,trim]
  · have hh : ¬ 2 ∣ n := mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr ho)
    rw [ho.neg_pow,cut m b h2 n,ite_eq_right hh]
    ring

variable {G : Type*} [AddCommGroup G]

private theorem two_trim (m : WeierstrassCurve ℚ) (b : ℕ → ℤ) (hz : N≠0) :
    eichlerDisk m N (trim b ((tame N).toList ++ [2])) =
      eichlerDisk m N 0 := by
  funext t
  apply tsum_congr
  intro n
  have hae : a m N (trim b ((tame N).toList ++ [2])) n=a m N 0 n := by
    apply a_congr
    intro p hp h
    have he : p ∈ (tame N).toList ++ [2] := by
      by_cases he : p=2
      · simp [he]
      have h' : p ∈ N.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hz⟩
      simp [tame,h',he]
    simp [trim,he]
  simp only [coeff,hae]

private theorem point_list (U : ℂ →+ G) (c : ℂ) (m : WeierstrassCurve ℚ)
    (hb : Allow N b) (h2 : 2 ∣ N) (ps : List ℕ) (hd : ps.Nodup)
    (hx : ∀ p ∈ ps, Nat.Prime p ∧ p ∣ N ∧ p ≠ 2) (ht : ‖t‖<1) :
    pointChange (fun s => U (c*eichlerDisk m N b s)) b ps t =
      U ((2*(ps.prod:ℂ)*c) * eichlerDisk m N (trim b (ps ++ [2])) t) := by
  induction ps generalizing t with
  | nil =>
    simp only [pointChange,List.prod_nil,List.nil_append,Nat.cast_one,mul_one]
    rw [←map_sub,←mul_sub,disk_twist m hb h2 ht]
    congr 1;ring
  | cons p ps ih =>
    obtain ⟨hp,hpN,hp2⟩ := hx p List.mem_cons_self
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have h (s : ℂ) (hs : ‖s‖ < 1) := ih (t:=s) hd (fun r hr => hx r (List.mem_cons_of_mem _ hr)) hs
    have hu : ‖t^p‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht hp.ne_zero
    let f := trim b (ps ++ [2])
    have he : trim b (p::ps ++ [2])=trim f [p] := by
      funext r
      by_cases hr : r=p <;> simp [trim,f,hr]
    have hfp : trim b (ps ++ [2]) p = b p := by simp [trim,hn,hp2]
    rw [pointChange,h _ ht,h _ hu,←map_nsmul,←map_zsmul,←map_sub,nsmul_eq_mul,zsmul_eq_mul,
      he,disk_cut m (allow_trim hb (ps ++ [2])) hpN ht,hfp,List.prod_cons,Nat.cast_mul]
    congr 1
    have hpn : (p:ℂ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp

theorem point_depleted (U : ℂ →+ G) (c : ℂ) (m : WeierstrassCurve ℚ)
    (hb : Allow N b) (hz : N ≠ 0) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
    pointChange (fun s => U (c*eichlerDisk m N b s)) b (tame N).toList t =
      U ((2*((tame N).toList.prod:ℂ)*c) * eichlerDisk m N 0 t) := by
  rw [←two_trim m b hz]
  refine point_list U c m hb h2 _ (Finset.nodup_toList _) ?_ ht
  intro r hr
  obtain ⟨hne,hd⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hr)
  obtain ⟨hp,hpN,_⟩ := Nat.mem_primeFactors.mp hd
  exact ⟨hp,hpN,hne⟩
theorem square_disk (m:WeierstrassCurve ℚ) (d:ℕ) (b:ℕ→ℤ) :
    eichlerDisk m (d^2) b=eichlerDisk m d b:=by
  funext t
  refine tsum_congr (fun n => ?_)
  have ha : a m (d^2) b n=a m d b n := by
    by_cases hn : n=0
    · simp [hn,a_zero]
    simp only [a,ite_eq_right hn]
    apply Finset.prod_congr rfl
    intro p hp
    have he : p∣d^2 ↔ p∣d :=
      ⟨(Nat.mem_primeFactors.mp hp).1.dvd_of_dvd_pow,fun h => dvd_pow h (by decide)⟩
    simp only [factor,he]
  simp only [coeff,ha]

end Series

namespace ComplexFrame
open UpperHalfPlane
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair (Level)
open Series (eichlerDisk eichler point_depleted square_disk)
variable {α β δ : ℚ} (D:ComplexFrame α β) {N d:ℕ} {b:ℕ→ℤ} {t:ℂ}

def diskAt (N:ℕ) (b:ℕ→ℤ) (δ:ℚ) (t:ℂ) :=
  ((δ:ℂ)/D.r)*eichlerDisk (E α β) N b t

theorem point_scaled (δ : ℚ)
    (hb : Allow N b) (hz : N ≠ 0) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
    pointChange (fun s => D.periodMap (D.diskAt N b δ s)) b (tame N).toList t =
      D.periodMap (D.diskAt N 0 (effective N δ) t) := by
  unfold diskAt
  rw [point_depleted _ _ (E α β) hb hz h2 ht]
  congr 1
  simp only [effective,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  ring

theorem modular_iff : D.Modular N b δ ↔
    Level N (fun t => D.periodMap (D.diskAt N b δ t)) := by
  simp only [Modular,←D.kernel,map_sub,sub_eq_zero]
  rfl
theorem scaled_identity (N k : ℕ) (δ : ℚ) (z : ℍ) :
    D.periodMap (arg α β (N^2) 0 ((((k:ℚ)*effective N δ:ℚ):ℂ)/D.r) z) =
    k • D.periodMap (D.diskAt N 0 (effective N δ) (qt z)) := by
  rw [←map_nsmul]
  congr 1
  simp only [arg,diskAt,eichler,qt,square_disk,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
  ring

theorem cleared_modular (hN : 1<N) (hd : 2∣N) (hb : Allow N b)
    (hp : D.Modular N b δ) (k : ℕ) :
    D.Modular (N^2) 0 ((k:ℚ)*effective N δ) := by
  intro γ hg z
  rw [←D.kernel,map_sub,sub_eq_zero,scaled_identity,scaled_identity]
  have hx := ((D.modular_iff).mp hp).delete hd b γ hg z
  rw [D.point_scaled δ hb (by omega) hd (qt_small (γ•z:ℍ).im_pos),
    D.point_scaled δ hb (by omega) hd (qt_small z.im_pos)] at hx
  rw [hx]

theorem normalize_any (hd:δ≠0) (hp:D.Modular N b δ) :
    ∃ δ':ℚ, δ'≠0 ∧ ‖(δ':ℚ_[2])‖≤1 ∧ D.Modular N b δ' := by
  refine ⟨(δ.num:ℚ),Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hd),?_,?_⟩
  · rw [Rat.cast_intCast]
    exact Padic.norm_int_le_one _
  intro γ hγ z
  have h₀ : (δ.num:ℚ)=δ.den*δ := by
    have he := (div_eq_iff (show (δ.den:ℚ)≠0 from Nat.cast_ne_zero.mpr δ.den_nz)).mp δ.num_div_den
    exact he.trans (mul_comm _ _)
  have h : ∀ w:ℍ, arg α β N b (((δ.num:ℚ):ℂ)/D.r) ↑w =
      δ.den • arg α β N b ((δ:ℂ)/D.r) ↑w := by
    intro w
    rw [h₀,nsmul_eq_mul,Rat.cast_mul,Rat.cast_natCast]
    unfold arg
    ring
  rw [h (γ•z),h z,←smul_sub]
  exact D.L.lattice.toAddSubgroup.nsmul_mem (hp γ hγ z) δ.den

theorem inflate (hp:D.Modular d b δ) :
    D.Modular (d^2) b δ:=by
  intro γ hγ z
  have hl:(d:ℤ)∣γ 1 0:=
    (show (d:ℤ)∣((d^2:ℕ):ℤ) by rw [Nat.cast_pow];exact dvd_pow_self _ (by decide : 2≠0)).trans hγ
  simpa only [arg,eichler,square_disk] using hp γ hl z

end ComplexFrame
end ReciprocalSums.CrossPrime.Triad
