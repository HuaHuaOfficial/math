import DotsRamSlices

/-! A local replacement for abstract Witt coefficients. A coefficient
retains its entire orbit under unramified Frobenius, in the very same ℂ₂.
Saturation by two is proved, not put into the admissibility condition. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

def step (s:ℤ) : D →+* D where
  toFun x i := x (i+s)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def half (x:D) : D := fun i => x i/2
def delta (x:D) : D := fun i => (x (i+1)-x i^2)/2

@[simp] theorem step_apply (s:ℤ) (x:D) (i:ℤ) : step s x i=x (i+s) := rfl
theorem two_half (x:D) : 2 * half x=x := by
  ext i
  change 2 * (x i/2) = x i
  ring
theorem two_delta (x:D) : 2 * delta x=step 1 x - x^2 := by
  ext i
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,step_apply,delta]
  ring
theorem cancel_two {x y:D} (h : 2*x=2*y) : x=y := by
  ext i
  exact mul_left_cancel₀ (by norm_num : (2:K₂)≠0) (congrFun h i)

private def unitDisk : Subring D where
  carrier := {x | ∀ i, ‖x i‖≤1}
  zero_mem' := by change ∀ i:ℤ, ‖(0:K₂)‖≤1; simp
  one_mem' := by change ∀ i:ℤ, ‖(1:K₂)‖≤1; simp
  add_mem' := by
    intro x y hx hy i
    exact add_norm_le (hx i) (hy i)
  neg_mem' := by
    intro x hx i
    change ‖-x i‖≤1
    rw [norm_neg]; exact hx i
  mul_mem' := by
    intro x y hx hy i
    change ‖x i*y i‖≤1
    rw [norm_mul]
    exact mul_le_one₀ (hx i) (norm_nonneg _) (hy i)

private def nextDisk (L:Subring D) : Subring D where
  carrier := {x | x∈L ∧ delta x∈L}
  zero_mem' := by
    refine ⟨L.zero_mem,?_⟩
    rw [show delta 0=0 by ext i;simp [delta]]
    exact L.zero_mem
  one_mem' := by
    refine ⟨L.one_mem,?_⟩
    rw [show delta 1=0 by ext i;simp [delta]]
    exact L.zero_mem
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    refine ⟨L.add_mem hx hy,?_⟩
    rw [show delta (x+y)=delta x+delta y-x*y by
      ext i
      simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,delta]
      ring]
    exact L.sub_mem (L.add_mem dx dy) (L.mul_mem hx hy)
  neg_mem' := by
    rintro x ⟨hx,dx⟩
    refine ⟨L.neg_mem hx,?_⟩
    rw [show delta (-x) = -delta x - x^2 by
      ext i
      simp only [Pi.neg_apply,Pi.pow_apply,Pi.sub_apply,delta]
      ring]
    exact L.sub_mem (L.neg_mem dx) (L.pow_mem hx _)
  mul_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    refine ⟨L.mul_mem hx hy,?_⟩
    rw [show delta (x*y)=delta x*(y^2+2*delta y)+x^2*delta y by
      ext i; simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,delta];ring]
    exact L.add_mem (L.mul_mem dx (L.add_mem (L.pow_mem hy _)
      (L.mul_mem (ofNat_mem L 2) dy))) (L.mul_mem (L.pow_mem hx _) dy)

def stage : ℕ → Subring D
  | 0 => unitDisk
  | n+1 => nextDisk (stage n)

theorem zero_iff {x:D} : x∈stage 0 ↔ ∀i, ‖x i‖≤1 := Iff.rfl
theorem more {n:ℕ} {x:D} :
    x∈stage (n+1) ↔ x∈stage n ∧ delta x∈stage n := Iff.rfl

theorem shift_stage {x:D} (s:ℤ) {n:ℕ} (h:x∈stage n) : step s x∈stage n := by
  induction n generalizing x with
  | zero => exact zero_iff.mpr (fun i=>zero_iff.mp h (i+s))
  | succ n ih =>
    obtain ⟨hx,hd⟩ := more.mp h
    refine more.mpr ⟨ih hx,?_⟩
    rw [show delta (step s x) = step s (delta x) by
      ext i; simp only [step_apply,delta]; rw [add_right_comm i 1 s]]
    exact ih hd

theorem double_stage {x:D} {n:ℕ} (h:x∈stage n) : 2*x∈stage (n+1) := by
  refine more.mpr ⟨(stage n).mul_mem (ofNat_mem (stage n) 2) h,?_⟩
  rw [show delta (2*x)=step 1 x - 2*x^2 by
    ext i; simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,step_apply,delta];ring]
  exact (stage n).sub_mem (shift_stage _ h)
    ((stage n).mul_mem (ofNat_mem (stage n) 2) ((stage n).pow_mem h _))

theorem half_stage {x:D} (h:∀n,x∈stage n) (hb:∀i,‖x i‖≤1/2) (n:ℕ) :
    half x∈stage n := by
  induction n with
  | zero =>
    apply zero_iff.mpr
    intro i
    change ‖x i / 2‖≤1
    rw [norm_div,two_norm,div_le_iff₀ (by norm_num),one_mul]
    exact hb i
  | succ n ih =>
    have h₀ := (more.mp (h (n+2))).2
    have h₁ := double_stage ((stage n).pow_mem ih 2)
    have h₂ : step 1 (half x) = delta x + 2 * (half x)^2 := by
      ext i; simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,step_apply,delta,half]
      ring
    have h₃ := (stage (n+1)).add_mem h₀ h₁
    rw [←h₂] at h₃
    simpa only [show step (-1) (step 1 (half x)) = half x by
      ext i; simp only [step_apply]; rw [show i + -1 + 1=i by omega]] using shift_stage (-1) h₃

theorem inv_stage {x:D} (h:∀n,x∈stage n) (hb:∀i,‖x i‖=1) (n:ℕ) :
    x⁻¹∈stage n := by
  induction n with
  | zero =>
    apply zero_iff.mpr
    intro i
    change ‖(x i)⁻¹‖≤1
    rw [norm_inv,hb,inv_one]
  | succ n ih =>
    refine more.mpr ⟨ih,?_⟩
    have hx (i:ℤ) : x i≠0 := norm_ne_zero_iff.mp (by rw [hb];norm_num)
    rw [show delta (x⁻¹)= -delta x * step 1 (x⁻¹) * (x⁻¹)^2 by
      ext i; simp only [step_apply,delta,Pi.neg_apply,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply]
      field_simp [hx i,hx (i+1)];ring]
    exact (stage n).mul_mem ((stage n).mul_mem ((stage n).neg_mem (more.mp (h (n+1))).2)
      (shift_stage _ ih)) ((stage n).pow_mem ih _)

def Slow (x:D) : Prop :=
  ∀ ε:ℝ, 0<ε → ∃ d:ℤ, 0<d ∧ ∀ i j, i ≡ j [ZMOD d] → ‖x i - x j‖ ≤ ε

theorem slow_of_period {x:D} {d:ℤ} (hd:0<d)
    (hp:∀ i j, i ≡ j [ZMOD d] → x i=x j) : Slow x := by
  intro ε he
  exact ⟨d,hd,fun i j h=>by rw [hp i j h,sub_self,norm_zero];exact he.le⟩

theorem near_mul {a b c d:K₂} {ε:ℝ} (ha:‖a‖≤1) (hd:‖d‖≤1)
    (h₁:‖a-c‖≤ε) (h₂:‖b-d‖≤ε) : ‖a*b-c*d‖≤ε := by
  rw [show a*b-c*d=a*(b-d)+(a-c)*d by ring]
  apply add_norm_le
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h₂
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans h₁

def coeffs : Subring D where
  carrier := {x | Slow x ∧ ∀ n,x∈stage n}
  zero_mem' := ⟨slow_of_period (d:=1) one_pos (by intros;rfl),fun n=>(stage n).zero_mem⟩
  one_mem' := ⟨slow_of_period (d:=1) one_pos (by intros;rfl),fun n=>(stage n).one_mem⟩
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨?_,fun n=>(stage n).neg_mem (hx' n)⟩
    intro ε he
    obtain ⟨d,hd,h⟩ := hx ε he
    refine ⟨d,hd,?_⟩
    intro i j hij
    change ‖-x i - -x j‖≤ε
    rw [neg_sub_neg,norm_sub_rev]
    exact h i j hij
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨?_,fun n=>(stage n).add_mem (hx' n) (hy' n)⟩
    intro ε he
    obtain ⟨d,hd,h⟩ := hx ε he
    obtain ⟨e,he,g⟩ := hy ε he
    refine ⟨d*e,mul_pos hd he,?_⟩
    intro i j hij
    change ‖(x i+y i)-(x j+y j)‖≤ε
    rw [show (x i+y i)-(x j+y j)=(x i-x j)+(y i-y j) by ring]
    exact add_norm_le (h i j (hij.of_dvd (dvd_mul_right _ _)))
      (g i j (hij.of_dvd (dvd_mul_left _ _)))
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨?_,fun n=>(stage n).mul_mem (hx' n) (hy' n)⟩
    intro ε he
    obtain ⟨d,hd,h⟩ := hx ε he
    obtain ⟨e,he,g⟩ := hy ε he
    refine ⟨d*e,mul_pos hd he,?_⟩
    intro i j hij
    exact near_mul (zero_iff.mp (hx' 0) i) (zero_iff.mp (hy' 0) j)
      (h i j (hij.of_dvd (dvd_mul_right _ _))) (g i j (hij.of_dvd (dvd_mul_left _ _)))

theorem mem {x:D} : x∈coeffs ↔ Slow x ∧ ∀ n,x∈stage n := Iff.rfl
theorem bound {x:D} (h:x∈coeffs) : ∀ i, ‖x i‖≤1 := zero_iff.mp ((mem.mp h).2 0)
theorem shift {x:D} (s:ℤ) (h:x∈coeffs) : step s x∈coeffs := by
  refine mem.mpr ⟨?_,fun n=>shift_stage s ((mem.mp h).2 n)⟩
  intro ε he
  obtain ⟨d,hd,g⟩ := (mem.mp h).1 ε he
  exact ⟨d,hd,fun i j hij=>g _ _ (hij.add_right s)⟩

theorem halve {x:D} (h:x∈coeffs) (hb:∀i,‖x i‖≤1/2) : half x∈coeffs := by
  refine mem.mpr ⟨?_,half_stage (mem.mp h).2 hb⟩
  intro ε he
  obtain ⟨d,hd,g⟩ := (mem.mp h).1 (ε/2) (half_pos he)
  refine ⟨d,hd,?_⟩
  intro i j hij
  change ‖x i/2 - x j/2‖≤ ε
  rw [← sub_div,norm_div,two_norm,div_le_iff₀ (by norm_num)]
  rw [mul_one_div]
  exact g i j hij

theorem inverse {x:D} (h:x∈coeffs) (hb:∀i,‖x i‖=1) : x⁻¹∈coeffs := by
  refine mem.mpr ⟨?_,inv_stage (mem.mp h).2 hb⟩
  intro ε he
  obtain ⟨d,hd,g⟩ := (mem.mp h).1 ε he
  refine ⟨d,hd,?_⟩
  intro i j hij
  have hx (i:ℤ) : x i≠0 := norm_ne_zero_iff.mp (by rw [hb];norm_num)
  change ‖(x i)⁻¹ - (x j)⁻¹‖≤ ε
  rw [inv_sub_inv (hx i) (hx j),norm_div,norm_mul,hb,hb,mul_one,div_one,norm_sub_rev]
  exact g i j hij

theorem deriv {x:D} (h:x∈coeffs) : delta x∈coeffs := by
  have hd : ∀ i, ‖delta x i‖ ≤ 1 := zero_iff.mp (more.mp ((mem.mp h).2 1)).2
  have hh : delta x=half (step 1 x - x^2) := by
    ext i;simp [delta,half]
  rw [hh]
  apply halve (coeffs.sub_mem (shift _ h) (coeffs.pow_mem h _))
  intro i
  rw [←two_delta,Pi.mul_apply,Pi.ofNat_apply,norm_mul,two_norm]
  exact mul_le_of_le_one_right (by norm_num) (hd i)

theorem first {x:D} (h:x∈coeffs) (i:ℤ) :
    ‖x (i+1) - x i^2‖ ≤ 1/2 := by
  have hb := bound (deriv h) i
  change ‖(x (i+1)-x i^2)/2‖≤1 at hb
  rwa [norm_div,two_norm,div_le_iff₀ (by norm_num),one_mul] at hb

private theorem small_next {x:D} (h:x∈coeffs) (i:ℤ) :
    ‖x (i+1)‖ ≤ max (1/2) (‖x i‖^2) := by
  calc
    _ = ‖(x (i+1)-x i^2)+x i^2‖ := by rw [sub_add_cancel]
    _ ≤ _ := add_norm_le ((first h i).trans (le_max_left _ _))
      (by rw [norm_pow];exact le_max_right _ _)

theorem discrete {x:D} (h:x∈coeffs) {i:ℤ} (hx:‖x i‖<1) : ‖x i‖≤1/2 := by
  obtain ⟨d,hd,g⟩ := (mem.mp h).1 (1/2) (by norm_num)
  have ht : ∀ t:ℕ, ‖x (i+(t:ℤ)+1)‖ ≤ max (1/2) (‖x i‖^2) := by
    intro t
    induction t with
    | zero => simpa using small_next h i
    | succ t ih =>
      rw [Nat.cast_succ,← add_assoc]
      refine (small_next h _).trans (max_le (le_max_left _ _) ?_)
      rw [sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bound h _)).trans ih
  obtain ⟨t,ht'⟩ := Nat.exists_eq_succ_of_ne_zero (show d.toNat≠0 by omega)
  have hq : ‖x i-x (i+t+1)‖≤1/2 := g _ _ (Int.modEq_iff_dvd.mpr
    (by rw [show i+(t:ℤ)+1-i=d by omega]))
  by_contra! hbig
  have hlt : max (1/2) (‖x i‖^2)<‖x i‖ := max_lt hbig
    (by rw [sq]; exact mul_lt_of_lt_one_right (by linarith) hx)
  exact lt_irrefl _ (calc
    ‖x i‖ = ‖(x i-x (i+t+1)) + x (i+t+1)‖ := by rw [sub_add_cancel]
    _ ≤ _ := add_norm_le (hq.trans (le_max_left _ _)) (ht t)
    _ < _ := hlt)

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.discrete
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.halve
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.deriv
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.inverse

end


/-! Uniform limits in the unramified wire and lifting a periodic
residue string on *both* sides of index zero. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

def Near (B:ℝ) (x y:D) := ∀ i, ‖x i - y i‖≤B

theorem Near.symm {x y:D} {B:ℝ} (h:Near B x y) : Near B y x :=
  fun i=>by rw [norm_sub_rev]; exact h i
theorem Near.trans {x y z:D} {B:ℝ} (h:Near B x y) (e:Near B y z) : Near B x z := by
  intro i
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact add_norm_le (h i) (e i)
theorem Near.mono {x y:D} {B C:ℝ} (h:Near B x y) (e:B≤C) : Near C x y :=
  fun i=>(h i).trans e

def Cuts (x:ℕ→D) (y:D) := ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))

theorem Cuts.stage_mem {x:ℕ→D} {y:D} (h:Cuts x y) {t:ℕ} (he:∀ n,x n∈stage t) :
    y∈stage t := by
  induction t generalizing x y with
  | zero =>
    exact zero_iff.mpr (fun i=>le_of_tendsto (h i).norm
      (Eventually.of_forall (fun n=>zero_iff.mp (he n) i)))
  | succ t ih =>
    refine more.mpr ⟨ih h (fun n=>(more.mp (he n)).1),?_⟩
    exact ih (x:=fun n=>delta (x n)) (fun i=>
      (((h (i+1)).sub ((h i).pow 2)).div_const (2:K₂))) (fun n=>(more.mp (he n)).2)

theorem complete {x:ℕ→D} {a:ℕ}
    (h:∀ n, Near ((1/2:ℝ)^(n+a)) (x (n+1)) (x n)) :
    ∃ y, Cuts x y ∧ ∀ n, Near ((1/2:ℝ)^(n+a)) y (x n) := by
  have hx (i:ℤ) : ∃ z, Tendsto (fun n=>x n i) atTop (𝓝 z) := by
    apply cauchySeq_tendsto_of_complete
    refine cauchySeq_of_dist_le_of_summable (fun n => (1/2:ℝ)^n) (fun n => ?_)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    rw [dist_comm,dist_eq_norm]
    exact (h n i).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  choose y hy using hx
  refine ⟨y,hy,?_⟩
  intro n i
  apply le_of_tendsto ((hy i).sub_const (x n i)).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => rw [sub_self,norm_zero]; positivity
  | succ m hm ih =>
    rw [← sub_add_sub_cancel (x (m+1) i) (x m i) (x n i)]
    exact add_norm_le ((h m i).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))) ih

theorem integral_limit {x:ℕ→D} {y:D} {a:ℕ} (h:Cuts x y)
    (he:∀ n, Near ((1/2:ℝ)^(n+a)) y (x n)) (hx:∀ n,x n∈coeffs) :
    y∈coeffs := by
  refine mem.mpr ⟨?_,fun t=>h.stage_mem (fun n=>(mem.mp (hx n)).2 t)⟩
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1:ℝ)/2<1)
  have hle := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (by omega : n≤n+a)).trans hn.le
  obtain ⟨d,hd,he'⟩ := (mem.mp (hx n)).1 ε hε
  refine ⟨d,hd,?_⟩
  intro i j hij
  rw [←sub_add_sub_cancel (y i) (x n i) (y j),←sub_add_sub_cancel (x n i) (x n j) (y j)]
  exact add_norm_le ((he n i).trans hle)
    (add_norm_le (he' i j hij) ((he n).symm j |>.trans hle))

theorem closed {x:ℕ→D} {a:ℕ}
    (h:∀ n, Near ((1/2:ℝ)^(n+a)) (x (n+1)) (x n)) (hx:∀ n,x n∈coeffs) :
    ∃ y, y∈coeffs ∧ Cuts x y ∧ ∀ n, Near ((1/2:ℝ)^(n+a)) y (x n) := by
  obtain ⟨y,hy,e⟩ := complete h
  exact ⟨y,integral_limit hy e hx,hy,e⟩

theorem sq_gain {x y:K₂} {r:ℝ} (hr:r≤1/2) (hy:‖y‖≤1) (h:‖x-y‖≤r) :
    ‖x^2-y^2‖≤r*(1/2) := by
  have hu : ‖x+y‖≤1/2 := by
    rw [show x+y=x-y+2*y by ring]
    exact add_norm_le (h.trans hr)
      (by rw [norm_mul,two_norm];exact mul_le_of_le_one_right (by norm_num) hy)
  rw [sq_sub_sq,norm_mul]
  rw [mul_comm r]
  exact mul_le_mul hu h (norm_nonneg _) (by norm_num)

private def lift (x:D) : ℕ → D
  | 0 => x
  | n+1 => fun i=>lift x n (i-1)^2

theorem teich {x:D} (hx:Slow x) (hb:∀ i,‖x i‖≤1)
    (he:∀ i,‖x (i+1)-x i^2‖≤1/2) :
    ∃ y, y∈coeffs ∧ Near (1/2) y x ∧ step 1 y=y^2 := by
  have hl (n:ℕ) (i:ℤ) : ‖lift x n i‖ ≤ 1 := by
    induction n generalizing i with
    | zero => exact hb i
    | succ n ih =>
      rw [lift,norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (ih _)
  have hf : ∀ n, Near ((1/2:ℝ)^(n+1)) (lift x (n+1)) (lift x n) := by
    intro n
    induction n with
    | zero =>
      intro i
      simpa only [lift,zero_add,pow_one,sub_add_cancel] using
        (show ‖x (i-1)^2-x (i-1+1)‖≤1/2 by rw [norm_sub_rev];exact he _)
    | succ n ih =>
      intro i
      have hh := sq_gain (r:=(1/2:ℝ)^(n+1))
        (by
          rw [pow_succ']
          exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))) (hl n (i-1)) (ih (i-1))
      rw [pow_succ _ (n+1)]
      exact hh
  obtain ⟨y,hy,hn⟩ := complete hf
  have gy : step 1 y=y^2 := by
    ext i
    have h₀ := (hy (i+1)).comp (tendsto_add_atTop_nat 1)
    have h₁ := (hy i).pow 2
    have h₂ : Tendsto (fun n=>lift x (n+1) (i+1)) atTop (𝓝 ((y i)^2)) := by
      simpa only [lift,show i+1-1=i by omega] using h₁
    exact tendsto_nhds_unique h₀ h₂
  refine ⟨y,mem.mpr ⟨?_,?_⟩,by simpa only [lift,pow_one,zero_add] using hn 0,gy⟩
  · intro ε hε
    obtain ⟨d,hd,ha⟩ := hx ε hε
    refine ⟨d,hd,?_⟩
    intro i j hij
    apply le_of_tendsto ((hy i).sub (hy j)).norm
    refine Eventually.of_forall ?_
    intro n
    induction n generalizing i j with
    | zero => exact ha i j hij
    | succ n ih =>
      simp only [lift,sq]
      exact near_mul (hl _ _) (hl _ _) (ih _ _ (hij.sub_right 1)) (ih _ _ (hij.sub_right 1))
  · intro n
    induction n with
    | zero => exact zero_iff.mpr (fun i=>le_of_tendsto (hy i).norm
        (Eventually.of_forall (fun n=>hl n i)))
    | succ n ih =>
      refine more.mpr ⟨ih,?_⟩
      have hz : delta y=0 := cancel_two (by rw [two_delta,gy,sub_self,mul_zero])
      rw [hz]
      exact (stage n).zero_mem

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.closed
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.teich
