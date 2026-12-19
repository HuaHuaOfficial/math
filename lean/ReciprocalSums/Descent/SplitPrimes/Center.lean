import ReciprocalSums.Descent.SplitPrimes.Cycle
import ReciprocalSums.Diophantine.SubfieldKummer
import ReciprocalSums.Descent.SplitPrimes.FrobTrace

/-! Integral constant coefficients. We take the limit at each fixed
Kummer exponent first. This is not a generic-to-centre control theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
open Velu UpperHalfPlane Filter Return Return.Landing QSeries
open ReciprocalSums.TateModule (J_matrix)
open ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.TateImage ReciprocalSums.QuadraticOrders ReciprocalSums.EllipticCurves.Derivative
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical nonZeroDivisors ReciprocalSums.EllipticCurves.Center.System Topology TensorProduct

variable {χ:Quad ℚ} {m:ℚ}
variable {D:System} {P₀:D.A} {n:ℕ} {x:D.HSel χ}

theorem times (hx:D.HLevel χ P₀ n x) (b:ℤ) :
    D.HLevel χ (b • P₀) n (b • x) := by
  obtain ⟨R,f,hr,hf,rfl⟩ := hx
  refine ⟨b • R,b • f,?_,?_,?_⟩
  · rw [smul_comm,hr]
  · change b • f.val=_
    rw [hf,map_zsmul]
  rw [map_zsmul]

def constantLevel {I:Type} (χ:Quad ℚ) (L:Filter I) (Z:I→Geom m)
    (g:Tate ((ordinary m).HSel χ)) :=
  ∀ n:ℕ,∀ᶠ i in L,(ordinary m).HLevel χ (Z i) n (g (dyadicModuleEquiv (denominator n)))

variable {I:Type} {L:Filter I} {Z:I→Geom m} {g f₀:Tate ((ordinary m).HSel χ)}

theorem constantLevel.unique [L.NeBot] (hg:constantLevel χ L Z g)
    (hf:constantLevel χ L Z f₀) : g=f₀ := by
  apply tate_ext
  intro n
  obtain ⟨i,hi,hj⟩ := ((hg n).and (hf n)).exists
  exact hi.unique hj

theorem at_finite_level {T:Type} [AddCommGroup T] [Module ℤ_[2] T]
    (x:Tate T) (n:ℕ) {a:ℤ_[2]} {c:I→ℤ}
    (h:Tendsto (fun i=>(c i:ℤ_[2])) L (𝓝 a)) :
    ∀ᶠ i in L,c i • x (dyadicModuleEquiv (denominator n)) =
      (a • x) (dyadicModuleEquiv (denominator n)) := by
  let y:=x (dyadicModuleEquiv (denominator n))
  have hy : (2:ℤ_[2])^n • y=0 := by
    rw [show (2:ℤ_[2])^n=(((2:ℕ)^n:ℕ):ℤ_[2]) by norm_num,Nat.cast_smul_eq_nsmul]
    dsimp only [y]
    rw [←map_nsmul,←map_nsmul,denominator_killed,map_zero,map_zero]
  filter_upwards [Metric.tendsto_nhds.mp h (((2:ℕ):ℝ)^(-(n:ℤ))) (by positivity)] with i hi
  rw [dist_eq_norm] at hi
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).mp hi.le)
  rw [Nat.cast_ofNat] at hk
  change c i • y=a • y
  rw [←Int.cast_smul_eq_zsmul ℤ_[2],←sub_eq_zero,←sub_smul,hk,mul_comm,mul_smul,hy,smul_zero]

theorem constantLevel.from_traces {Q:Geom m} {a:ℤ_[2]} {c:I→ℤ}
    (hg:(ordinary m).HKummer χ Q g)
    (h:Tendsto (fun i=>(c i:ℤ_[2])) L (𝓝 a))
    (he:∀ᶠ i in L,Z i=c i • Q) :
    constantLevel χ L Z (a • g) := by
  intro n
  filter_upwards [at_finite_level g n h,he] with i hi hZ
  rw [hZ,←hi]
  exact times (hg n) (c i)

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] {p N q:ℕ} [NeZero N] [Fact p.Prime] {f:Form p N}
    {o:Oriented A f} {π:A→+*ZMod N} {S:DyadicAt p π}
    {R:Reps A N q} {M:Model} {V:ℂ→+Points (m:ℂ)} {c:ℂ} {b:ℕ→ℤ}
    {ιc:AA→+*ℂ} {hN:1<N}

omit [Ring.HasFiniteQuotients A] [CharZero A] [Algebra.IsQuadraticExtension ℤ A]
    [Module.Finite ℤ A] [NeZero N] [Fact p.Prime] in
theorem independent (o:Oriented A f) (π:A→+*ZMod N) {r:ℕ}
    (R:Reps A N q) (R':Reps A N r) (v:PairClass→Geom m) :
    oldTrace π o R v=oldTrace π o R' v := by
  unfold oldTrace
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg v
  exact point_eq π o (I:=R.rep i) (J:=R'.rep i) (R.hN i) (R'.hN i)
    ((R.at_class i).trans (R'.at_class i).symm)

theorem at_eventual_traces {τ:Γ ℚ} (hτ:χ τ≠1)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (R:Reps A N q) (w:ℤ)
    (r:I→ℕ) [∀i,Fact (r i).Prime] {a:ℤ_[2]}
    (ht:Tendsto (fun i=>(pointTrace m (r i):ℤ_[2])) L (𝓝 a))
    (hZ:∀ᶠ i in L,(r i).Coprime N ∧ ∃ (R':Reps A N (r i)) (P:Split A (r i)),
       Z i=w • newTrace π o R' P (read ιc M m)) :
    let Q : overQuadratic m χ := ⟨_,fixed o S ho hχ ιc R M m⟩
    ∃g:Tate ((ordinary m).HSel χ),(ordinary m).HKummer χ Q.val g ∧
      constantLevel χ L Z (((w:ℤ_[2])*(a-2)) • g) := by
  intro Q
  obtain ⟨g,hg,_⟩ := quadratic_kummer hτ hm hl Q
  refine ⟨g,hg,?_⟩
  let e:I→ℤ := fun i=>w*(pointTrace m (r i)-2)
  refine constantLevel.from_traces (c:=e) hg ?_ ?_
  · simpa only [e,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] using
      ((tendsto_const_nhds (x:=(w:ℤ_[2]))).mul (ht.sub_const 2))
  filter_upwards [hZ] with i hi
  obtain ⟨hc,R',P,h⟩ := hi
  rw [h,old_eigen o S ho hχ hm hl hp hs ιc hb hc,independent o π R' R]
  exact (mul_smul w (pointTrace m (r i)-2) Q.val).symm

theorem at_center {τ:Γ ℚ} (hτ:χ τ≠1)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hm:m≠0) (hl:m≠1) (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (R:Reps A N q) (w:ℤ)
    (r:I→ℕ) [∀i,Fact (r i).Prime] (P:∀i,Split A (r i)) (R':∀i,Reps A N (r i))
    (hc:∀ᶠ i in L,(r i).Coprime N) {a:ℤ_[2]}
    (ht:Tendsto (fun i=>(pointTrace m (r i):ℤ_[2])) L (𝓝 a)) :
    let Q : overQuadratic m χ := ⟨_,fixed o S ho hχ ιc R M m⟩
    ∃g:Tate ((ordinary m).HSel χ),(ordinary m).HKummer χ Q.val g ∧
      constantLevel χ L (fun i=>w • newTrace π o (R' i) (P i) (read ιc M m))
        (((w:ℤ_[2])*(a-2)) • g) := by
  refine at_eventual_traces hτ o S ho hχ hm hl hp hs ιc hb R w r ht ?_
  filter_upwards [hc] with i hi
  exact ⟨hi,R' i,P i,rfl⟩

theorem tensor_read {W:Type} [Field W] [Algebra ℤ_[2] W] [L.NeBot]
    {a:ℤ_[2]} (hg:constantLevel χ L Z (a • g))
    (hc:constantLevel χ L Z f₀) (u:W) :
    u • ((1:W) ⊗ₜ[ℤ_[2]] f₀) =
      (u*algebraMap ℤ_[2] W a) • ((1:W) ⊗ₜ[ℤ_[2]] g) := by
  rw [hc.unique hg,mul_smul,IsScalarTower.algebraMap_smul]
  exact congrArg (fun x=>u • x) (TensorProduct.tmul_smul (R:=ℤ_[2]) a (1:W) g)

/-- At the original conductor the scalar is the limiting *actual*
Tate trace, with no assumed matching of the analytic and algebraic traces.
The table and split line may vary all along the auxiliary net. -/
theorem matrix_center {K:ℕ} {ε:ℚ} (s:Sample K ε m)
    (hcomp:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) {τ₀:Γ ℚ} (hτ:χ τ₀≠1)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (R:Reps A N q) (w:ℤ)
    {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ} {τ:Γ ℚ}
    (hu:Tendsto r L atTop) (hr:∀ n,∀ᶠ i in L,r i≡1 [MOD (2^n)])
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (γ i))
    (hg:Tendsto (fun i=>J_matrix s (γ i)) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1)
    (hZ:∀ᶠ i in L,∃ (R':Reps A N (r i)) (P:Split A (r i)),
       Z i=w • newTrace π o R' P (read ιc M m)) :
    ∃(P:Points m) (g:Tate ((ordinary m).HSel χ)),
      ReciprocalSums.Selmer.base m P=oldTrace π o R (read ιc M m) ∧
      (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m P) g ∧
      constantLevel χ L Z (((w:ℤ_[2])*((J_matrix s τ).trace-2)) • g) := by
  have hz:∀ᶠ i in L,(r i).Coprime N := by
    filter_upwards [hu.eventually (eventually_gt_atTop N)] with i hi
    exact (Nat.Prime.coprime_iff_not_dvd (Fact.out:(r i).Prime)).mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hi)
  obtain ⟨g,hg₀,hg₁⟩ := at_eventual_traces hτ o S ho hχ s.gates.1.ne' s.gates.2.1.ne
    hp hs ιc hb R w r (TraceLift.limit s hu hr hf hg hd) (hz.and hZ)
  obtain ⟨P,hP⟩ := rational s hcomp o S ho hχ ιc R M
  exact ⟨P,g,hP,by rw [hP]; exact hg₀,hg₁⟩

theorem full_rows {K:ℕ} {ε:ℚ} (s:Sample K ε m)
    (hcomp:ReciprocalSums.Arithmetic.Twisted.Companion (1-m) m p) {τ₀:Γ ℚ} (hτ:χ τ₀≠1)
    (o:Oriented A f) (S:DyadicAt p π) (ho:p%8=7) (hχ:Cuts (-(p:ℚ)) χ)
    (hp:Param M m hN b V c) (hs:ClearAt M N p)
    (ιc:AA→+*ℂ) (hb:Allow N b) (R:Reps A N q) (w:ℤ)
    {r:I→ℕ} [∀i,Fact (r i).Prime] {γ:I→Γ ℚ} {τ:Γ ℚ}
    (hu:Tendsto r L atTop) (hr:∀ n,∀ᶠ i in L,r i≡1 [MOD (2^n)])
    (hf:∀ᶠ i in L,AbsoluteFrob (r i) (γ i))
    (hg:Tendsto (fun i=>J_matrix s (γ i)) L (𝓝 (J_matrix s τ)))
    (hd:(J_matrix s τ).det=1)
    (hcut:∀ᶠ i in L,χ (γ i)=1) :
    ∃(P:Points m) (g:Tate ((ordinary m).HSel χ)) (Z:I→Geom m),
      ReciprocalSums.Selmer.base m P=oldTrace π o R (read ιc M m) ∧
      (ordinary m).HKummer χ (ReciprocalSums.Selmer.base m P) g ∧
      constantLevel χ L Z (((w:ℤ_[2])*((J_matrix s τ).trace-2)) • g) ∧
      ∀ᶠ i in L, Nonempty (Split A (r i)) ∧
        ∃R':Reps A N (r i), R'.rep=R.rep ∧
          ∀(R'':Reps A N (r i)) (V':Split A (r i)),
            Z i=w • newTrace π o R'' V' (read ιc M m) := by
  let Z:I→Geom m:=fun i=>w • ((pointTrace m (r i)-2) • oldTrace π o R (read ιc M m))
  have hclean : ∀ᶠ i in L,∀j,Clean (R.rep j).val (r i) := by
    rw [Filter.eventually_all]
    intro j
    let J:=(R.rep j).val
    filter_upwards [hu.eventually (eventually_gt_atTop (Ideal.absNorm J))] with i hi
    have h : (r i).Coprime (Ideal.absNorm J) :=
      (Nat.Prime.coprime_iff_not_dvd (Fact.out:(r i).Prime)).mpr
        (Nat.not_dvd_of_pos_of_lt (Ideal.absNorm_pos_of_nonZeroDivisors (R.rep j)) hi)
    have ht:IsCoprime (Ideal.absNorm J:ℤ) (r i:ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using h.symm
    have ht' : IsCoprime (Ideal.absNorm J:A) (r i:A) := by simpa using ht.map (Int.castRingHom A)
    apply Ideal.isCoprime_iff_sup_eq.mpr
    apply top_unique
    exact ((Ideal.sup_eq_top_iff_isCoprime _ _).mpr ht').ge.trans
      (sup_le_sup_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.absNorm_mem J))) _)
  have hZ : ∀ᶠ i in L, Nonempty (Split A (r i)) ∧
        ∃R':Reps A N (r i), R'.rep=R.rep ∧
          ∀(R'':Reps A N (r i)) (V':Split A (r i)),
            Z i=w • newTrace π o R'' V' (read ιc M m) := by
    filter_upwards [hclean,hcut,hf,hu.eventually (eventually_gt_atTop (p+N+2))]
      with i hi hi' hfi hri
    have hco := (Nat.Prime.coprime_iff_not_dvd (Fact.out:(r i).Prime)).mpr
        (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (show N<r i by omega))
    refine ⟨Ray.split_at o hχ ⟨_,hi'⟩ hfi (by omega) (by omega),
      ⟨R.rep,R.at_class,R.hN,hi⟩,rfl,fun R'' V'=>?_⟩
    rw [old_eigen o S ho hχ s.gates.1.ne' s.gates.2.1.ne hp hs ιc hb hco,
      independent o π R'' R]
    <;> rfl
  have ha : ∀ᶠ i in L,∃(R':Reps A N (r i)) (P:Split A (r i)),
      Z i=w • newTrace π o R' P (read ιc M m) := by
    filter_upwards [hZ] with i hi
    obtain ⟨⟨P⟩,R',_,h⟩ := hi
    exact ⟨R',P,h R' P⟩
  obtain ⟨P,g,hP,h₀,h₁⟩ := matrix_center s hcomp hτ o S ho hχ hp hs ιc hb R w hu hr hf hg hd ha
  exact ⟨P,g,Z,hP,h₀,h₁,hZ⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Hilbert
