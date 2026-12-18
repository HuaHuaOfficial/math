import DotsCMShadow

/-! CP327–328. Depletion before evaluating the analytic parameter, using
the same integral q-series at each step. Integer weights clear the odd
denominators; the first move really is the difference under t ↦ -t. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.QSeries
open Finset
open scoped Classical

variable {N p : ℕ} {b : ℕ → ℤ} {t : ℂ}

def trim (b : ℕ → ℤ) (s : List ℕ) : ℕ → ℤ := fun p => if p ∈ s then 0 else b p

theorem allow_trim (hb : Allow N b) (s : List ℕ) : Allow N (trim b s) := by
  intro p hp hn
  rw [trim]
  split
  · simp
  · exact hb p hp hn

theorem a_congr (m : ℚ) (b c : ℕ → ℤ) (N n : ℕ)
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

private theorem cut (m : ℚ) (b : ℕ → ℤ) [Fact p.Prime] (hp : p ∣ N) (n : ℕ) :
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

theorem disk_cut (m : ℚ) (hb : Allow N b) [Fact p.Prime] (hp : p ∣ N)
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

theorem disk_twist (m : ℚ) (hb : Allow N b) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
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

def pointChange (Y : ℂ → G) (b : ℕ → ℤ) : List ℕ → ℂ → G
  | [],t => Y t-Y (-t)
  | r::rs,t => r • pointChange Y b rs t - b r • pointChange Y b rs (t^r)

private theorem two_trim (m : ℚ) (b : ℕ → ℤ) (hz : N≠0) :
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

private theorem point_list (U : ℂ →+ G) (c : ℂ) (m : ℚ)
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

theorem point_depleted (U : ℂ →+ G) (c : ℂ) (m : ℚ)
    (hb : Allow N b) (hz : N ≠ 0) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
    pointChange (fun s => U (c*eichlerDisk m N b s)) b (tame N).toList t =
      U ((2*((tame N).toList.prod:ℂ)*c) * eichlerDisk m N 0 t) := by
  rw [←two_trim m b hz]
  refine point_list U c m hb h2 _ (Finset.nodup_toList _) ?_ ht
  intro r hr
  obtain ⟨hne,hd⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp hr)
  obtain ⟨hp,hpN,_⟩ := Nat.mem_primeFactors.mp hd
  exact ⟨hp,hpN,hne⟩

open Return.Landing AstraSelmer
open scoped Classical

variable {L : PeriodPair} {α β : ℂ} {K : ℕ} {m δ ε : ℚ}
    (D : DotsCM.Analytic.Mark L α β)

/-- The exact factor for an unscaled integral sum of elliptic points.
Negative and nonunit factors are permitted. -/
def effective (N : ℕ) (δ : ℚ) := 2*((tame N).toList.prod:ℚ)*δ

theorem effective_ne (N : ℕ) (hd : δ≠0) : effective N δ≠0 := by
  have hr : (tame N).toList.prod ≠ 0 := by
    rw [Ne, List.prod_eq_zero_iff]
    intro he
    exact (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_toList.mp he)).2).1.ne_zero rfl
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hr)) hd

theorem effective_int (N : ℕ) (hδ : ‖(δ:ℚ_[2])‖≤2) :
    ‖((effective N δ:ℚ):ℚ_[2])‖≤1 := by
  have hh : ‖((tame N).toList.prod:ℚ_[2])‖≤1 := by
    simpa only [Int.cast_natCast] using (Padic.norm_int_le_one (p:=2) ((tame N).toList.prod:ℤ))
  have hh' : ‖(2:ℚ_[2])‖=(2:ℝ)⁻¹ := by
    simpa using (Padic.norm_p (p:=2))
  rw [effective,Rat.cast_mul,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,norm_mul,norm_mul,hh']
  calc
    _ ≤ (2:ℝ)⁻¹*1*2 := by gcongr
    _ = 1 := by norm_num

theorem point_scaled (he : WP.lam L α β=(m:ℂ)) (δ : ℚ)
    (hb : Allow N b) (hz : N ≠ 0) (h2 : 2 ∣ N) (ht : ‖t‖<1) :
    pointChange (fun s => periodMap D he (variableAt D m N b δ s)) b (tame N).toList t =
      periodMap D he (variableAt D m N 0 (effective N δ) t) := by
  unfold variableAt
  rw [point_depleted _ _ m hb hz h2 ht]
  congr 1
  simp only [effective,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
  ring

theorem sample_shadow (he : WP.lam L α β=(m:ℂ)) (S : Sample K ε m)
    (hN : supports m N) (hz : N≠0) (hd : δ≠0) (hδ : ‖(δ:ℚ_[2])‖≤2) :
    ∃ (Q : PowerSeries ℚ) (W : PowerSeries ℤ_[2]),
      (∀ n : ℕ, DyadicJet.term (reading D m N 0 (effective N δ)) n =
          ((PowerSeries.coeff n Q:ℚ):ℂ) ∧
        ‖((PowerSeries.coeff n Q:ℚ):ℚ_[2]) - (a m N 0 n:ℚ_[2])‖<1) ∧
      PowerSeries.map (algebraMap ℚ ℚ_[2]) Q = PowerSeries.map (algebraMap ℤ_[2] ℚ_[2]) W ∧
      PowerSeries.map PadicInt.toZMod W = deprived N := by
  have hm : padicValRat 2 (1-m)=4 := by
    obtain ⟨R,M,k,d,p,q,Q,a,b,X,Y,U,V,W,plan,h,hy,hm,rfl⟩ := S
    exact (h.input plan hy hm).f.two
  have hn : 1-(m:ℚ_[2]) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast S.gates.2.1.ne.symm)
  rw [← Padic.valuation_ratCast,Rat.cast_sub,Rat.cast_one] at hm
  have hmo : ‖1-(m:ℚ_[2])‖<1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hn,hm]
    norm_num
  rw [← compare hN hz]
  exact DyadicJet.true_shadow D he hz (hN 2 Nat.prime_two (bad_even m))
    (effective_ne N hd) hmo (effective_int N hδ)

end DotsCurve.Center.Receiver.CM.QSeries
#print axioms DotsCurve.Center.Receiver.CM.QSeries.effective_int
#print axioms DotsCurve.Center.Receiver.CM.QSeries.point_scaled
#print axioms DotsCurve.Center.Receiver.CM.QSeries.sample_shadow
#print axioms DotsCurve.Center.Receiver.CM.QSeries.disk_cut
#print axioms DotsCurve.Center.Receiver.CM.QSeries.disk_twist
#print axioms DotsCurve.Center.Receiver.CM.QSeries.point_depleted
end