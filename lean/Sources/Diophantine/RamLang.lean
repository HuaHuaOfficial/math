import DotsRamWire

/-! No algebraic closure of an abstract coefficient ring is assumed.
One separates the two residual branches and uses the actual closure
ℂ₂ for a quadratic equation, with a bounded return period modulo 2. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

private theorem adjacent {x:D} (h:x∈coeffs) (i:ℤ) :
    ‖x i‖≤1/2 ↔ ‖x (i+1)‖≤1/2 := by
  constructor
  · intro hi
    rw [show x (i+1)=x (i+1)-x i^2+x i^2 by abel]
    refine add_norm_le (first h i) ?_
    rw [norm_pow,sq]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bound h i)).trans hi
  intro hi
  apply discrete h
  have hv : ‖x i^2‖≤1/2 := by
    rw [show x i^2 = x (i+1) - (x (i+1)-x i^2) by abel,sub_eq_add_neg]
    exact add_norm_le hi (by rw [norm_neg];exact first h i)
  rw [norm_pow] at hv
  nlinarith

theorem all_small {x:D} (h:x∈coeffs) {i:ℤ} (hi:‖x i‖<1) (j:ℤ) :
    ‖x j‖≤1/2 := by
  have hs (n:ℕ) (l:ℤ) : ‖x l‖≤1/2 ↔ ‖x (l+n)‖≤1/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,←add_assoc];exact ih.trans (adjacent h _)
  rcases le_total i j with h1|h1
  · have hh := (hs (j-i).toNat i).mp (discrete h hi)
    rwa [show i+↑(j-i).toNat=j by omega] at hh
  apply (hs (i-j).toNat j).mpr
  rw [show j+↑(i-j).toNat=i by omega]
  exact discrete h hi

theorem all_norm {x:D} (h:x∈coeffs) (i j:ℤ) : ‖x i‖=‖x j‖ := by
  have hf (i j:ℤ) : ‖x i‖≤‖x j‖ := by
    by_contra! hbad
    have hr (n:ℕ) (v:D) (hv:v∈coeffs) (hij:‖v j‖<‖v i‖) :
        ‖v i‖≤(1/2:ℝ)^n := by
      induction n generalizing v with
      | zero => rw [pow_zero];exact bound hv _
      | succ n ih =>
        have he := halve hv (all_small hv (hij.trans_le (bound hv i)))
        have ht := ih (half v) he (by
          simp only [half,norm_div,two_norm]
          exact (div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<1/2)).mpr hij)
        rwa [half,norm_div,two_norm,div_le_iff₀ (by norm_num),←pow_succ] at ht
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ((norm_nonneg _).trans_lt hbad)
      (by norm_num : (1:ℝ)/2<1)
    exact hn.not_ge (hr n x h hbad)
  exact le_antisymm (hf i j) (hf j i)

def Same (x y:K₂) := ‖x-y‖≤1/2

theorem Same.refl (x:K₂) : Same x x := by unfold Same;rw [sub_self,norm_zero];norm_num
theorem Same.symm {x y:K₂} (h:Same x y) : Same y x := by
  unfold Same;rw [norm_sub_rev];exact h
theorem Same.trans {x y z:K₂} (h:Same x y) (g:Same y z) : Same x z := by
  unfold Same;rw [←sub_add_sub_cancel x y z];exact add_norm_le h g
theorem Same.add {x y u v:K₂} (h:Same x y) (g:Same u v) : Same (x+u) (y+v) := by
  unfold Same;rw [show x+u-(y+v)=(x-y)+(u-v) by ring];exact add_norm_le h g
theorem Same.mul {x y u v:K₂} (h:Same x y) (g:Same u v) (hx:‖x‖≤1) (hv:‖v‖≤1) :
    Same (x*u) (y*v) := near_mul hx hv h g
theorem Same.sq {x y:K₂} (h:Same x y) (hx:‖x‖≤1) (hy:‖y‖≤1) :
    Same (x^2) (y^2) := by rw [_root_.sq,_root_.sq];exact h.mul h hx hy

private theorem square_sum {x y:K₂} (hx:‖x‖≤1) (hy:‖y‖≤1) :
    Same ((x+y)^2) (x^2+y^2) := by
  unfold Same
  rw [show (x+y)^2-(x^2+y^2)=2*(x*y) by ring,norm_mul,two_norm,norm_mul]
  exact mul_le_of_le_one_right (by norm_num) ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hy)

private theorem jump_exists {a b:K₂} (ha:‖a‖≤1) (hb:‖b‖≤1) :
    ∃ z:K₂, ‖z‖≤1 ∧ z^2=a*z+b ∧ (b=0 → z=a) := by
  by_cases he : b=0
  · exact ⟨a,ha,by rw [he,add_zero,sq],fun _=>rfl⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (a^2+4*b) (by decide : 0<2)
  let z := (a+w)/2
  have hz : z^2=a*z+b := by unfold z;linear_combination (1/4:K₂)*hw
  refine ⟨z,?_,hz,fun h=>(he h).elim⟩
  by_contra! hh
  have huv : ‖a*z+b‖≤‖z‖ := add_norm_le
    (by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) ha) (hb.trans hh.le)
  rw [←hz,norm_pow,sq] at huv
  exact huv.not_gt (lt_mul_of_one_lt_left (zero_lt_one.trans hh) hh)

private theorem either_jump {a b z x:K₂} (ha:‖a‖=1) (hz:‖z‖≤1)
    (he:z^2=a*z+b) (hx:Same (x^2) (a*x+b)) :
    Same x z ∨ Same x (z+a) := by
  have ht : ‖(x-z)*(x-(a-z))‖≤1/2 := by
    rw [show (x-z)*(x-(a-z))=x^2-(a*x+b) by linear_combination -he]
    exact hx
  have hh : ‖(x-z)-(x-(a-z))‖=1 := by
    have hh : ‖2*z‖<‖a‖ := by
      rw [norm_mul,two_norm,ha]
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤1/2) hz).trans_lt (by norm_num)
    have hn : ‖a‖ ≠ ‖-(2*z)‖ := by rw [norm_neg];exact hh.ne'
    rw [show x-z-(x-(a-z))=a+ -(2*z) by ring,norm_add_eq_max_of_norm_ne_norm hn,
      norm_neg,max_eq_left hh.le,ha]
  have hs : 1 ≤ max ‖x-z‖ ‖x-(a-z)‖ := le_trans hh.ge (sub_norm_le (le_max_left _ _) (le_max_right _ _))
  rw [norm_mul] at ht
  rcases le_max_iff.mp hs with h|h
  · have hv : Same x (a-z) := (le_mul_of_one_le_left (norm_nonneg _) h).trans ht
    right
    apply hv.trans
    unfold Same
    rw [show a-z-(z+a)= -(2*z) by ring,norm_neg,norm_mul,two_norm]
    exact mul_le_of_le_one_right (by norm_num) hz
  exact Or.inl ((le_mul_of_one_le_right (norm_nonneg _) h).trans ht)

private theorem orbit {a b:D} (ha:a∈coeffs) (hb:b∈coeffs) (hu:∀ i,‖a i‖=1) :
    ∃ (x:ℕ→K₂) (m:ℕ), 0 < m ∧ (∀ n, ‖x n‖≤1) ∧
      (∀ n,x (n+1)=(x n)^2) ∧ Same (x m) (x 0) ∧
      (∀ n,Same (x n^2) (a n*x n+b n)) ∧ (b=0 → x 0=a 0) ∧
      (∀ i j:ℤ, i≡j [ZMOD (m:ℤ)] → Same (a i) (a j) ∧ Same (b i) (b j)) := by
  obtain ⟨da,ha',ea⟩ := (mem.mp ha).1 (1/2) (by norm_num)
  obtain ⟨db,hb',eb⟩ := (mem.mp hb).1 (1/2) (by norm_num)
  let d := (da*db).toNat
  have hd₀ : 0<da*db := mul_pos ha' hb'
  have hd : 0 < d := by unfold d; omega
  have hc : (d:ℤ)=da*db := Int.toNat_of_nonneg hd₀.le
  have hper (i j:ℤ) (e:i≡j [ZMOD (d:ℤ)]) : Same (a i) (a j) ∧ Same (b i) (b j) := by
    rw [hc] at e
    exact ⟨ea i j (e.of_dvd (dvd_mul_right _ _)), eb i j (e.of_dvd (dvd_mul_left _ _))⟩
  obtain ⟨z,hz,he,hw⟩ := jump_exists (bound ha 0) (bound hb 0)
  let x := fun n:ℕ=>z^(2^n)
  have h0 : x 0=z := by simp [x]
  have hx (n:ℕ) : ‖x n‖≤1 := by unfold x;rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz
  have hs (n:ℕ) : x (n+1)=x n^2 := by unfold x;rw [pow_succ,pow_mul]
  have hq (n:ℕ) : Same (x n^2) (a n*x n + b n) := by
    induction n with
    | zero => rw [h0,Nat.cast_zero,he];exact Same.refl _
    | succ n ih =>
      have ht := (mul_le_of_le_one_left (norm_nonneg (x n)) (bound ha n)).trans (hx n)
      rw [← norm_mul] at ht
      rw [hs,Nat.cast_succ]
      refine ((ih.sq (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hx n))
        (add_norm_le ht (bound hb n))).trans (square_sum ht (bound hb n))).trans ?_
      rw [mul_pow]
      exact (((Same.symm (first ha n)).mul (Same.refl _)
        (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (bound ha _))
        (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hx n))).add (Same.symm (first hb n)))
  have hp := hper d 0 (by rw [Int.modEq_iff_dvd,zero_sub,Int.dvd_neg])
  have ht := (hq d).trans ((hp.1.mul (Same.refl (x d)) (bound ha _) (hx d)).add hp.2)
  refine ⟨x,d+d,by omega,hx,hs,?_,hq,fun h=>h0.trans (hw (by rw [h];rfl)),?_⟩
  · rcases either_jump (hu 0) hz he ht with hj|hj
    · have h (i:ℕ) : Same (x (d+i)) (x i) := by
        induction i with
        | zero => rw [add_zero,h0];exact hj
        | succ i ih => rw [←Nat.add_assoc,hs,hs];exact ih.sq (hx _) (hx _)
      rw [h0];exact (h d).trans hj
    have h (i:ℕ) : Same (x (d+i)) (x i+a i) := by
      induction i with
      | zero => rw [add_zero,h0,Nat.cast_zero];exact hj
      | succ i ih =>
        rw [← Nat.add_assoc,hs,hs,Nat.cast_succ]
        exact ((ih.sq (hx _) (add_norm_le (hx _) (bound ha _))).trans
          (square_sum (hx _) (bound ha _))).trans
          ((Same.refl _).add (Same.symm (first ha _)))
    rw [h0]
    refine ((h d).trans (hj.add hp.1)).trans ?_
    unfold Same
    rw [show z+a 0+a 0-z=2*a 0 by ring,norm_mul,two_norm,hu,mul_one]
  intro i j e
  exact hper i j (e.of_dvd (by rw [Nat.cast_add];exact dvd_add (dvd_refl _) (dvd_refl _)))

/-- Solve the semilinear Lang equation to one integral digit, with an
actual coefficient, not an element of the residue field supplied as an oracle. -/
theorem digit {a b:D} (ha:a∈coeffs) (hb:b∈coeffs) (hu:∀ i,‖a i‖=1) :
    ∃ y, y∈coeffs ∧ Near (1/2) (step 1 y) (a*y+b) ∧
      (b=0 → Same (y 0) (a 0)) := by
  obtain ⟨x,m,hm,hx,hs,he,hq,hw,hp⟩ := orbit ha hb hu
  have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
  let r := fun i:ℤ => (i%(m:ℤ)).toNat
  have hr (i:ℤ) : (r i:ℤ)=i%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')
  have h0 : r 0=0 := by simp [r]
  let t := fun i:ℤ=>x (r i)
  have hev (i j:ℤ) (e:i≡j [ZMOD (m:ℤ)]) : t i=t j := by
    unfold t r;rw [e.eq]
  have hnear (i:ℤ) : Same (t (i+1)) (t i^2) := by
    have hn : r i < m := by
      have hlt := Int.emod_lt_of_pos i hm'
      rw [←hr] at hlt;exact_mod_cast hlt
    have hh := (Int.mod_modEq i (m:ℤ)).symm.add_right 1
    rw [hev _ _ hh,← hr i]
    change Same (x (r ((r i:ℤ)+1))) (x (r i)^2)
    rw [←hs]
    by_cases h : r i+1 = m
    · rw [show (r i:ℤ)+1=(m:ℤ) by omega, h, show r m=0 by simp [r]]
      exact he.symm
    have hi : r ((r i:ℤ)+1) = r i+1 := by
      change (((r i:ℤ)+1)%(m:ℤ)).toNat = r i+1
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    rw [hi];exact Same.refl _
  obtain ⟨y,hy,hc,hf⟩ := teich (slow_of_period hm' hev) (fun i=>hx (r i)) hnear
  refine ⟨y,hy,?_,?_⟩
  · intro i
    have ha' := hp (r i) i (by rw [hr]; exact Int.mod_modEq i m)
    have ht : Same (t i^2) (a i*y i+b i) :=
      (hq (r i)).trans ((ha'.1.mul (Same.symm (hc i)) (bound ha _) (bound hy _)).add ha'.2)
    rw [hf,Pi.pow_apply,Pi.add_apply,Pi.mul_apply]
    exact ((Same.sq (hc i) (bound hy _) (hx (r i))).trans ht)
  intro h
  have ht : t 0=a 0 := by unfold t;rw [h0,hw h]
  rw [←ht]
  exact hc 0

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.all_norm
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.digit

end


/-! The Frobenius-difference operator is solved integrally. The higher
coefficient operator is treated by the same argument, but its reduction
is an ordinary unit. -/
set_option maxHeartbeats 1500000
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate.Wire
open scoped Classical Topology
open IsUltrametricDist Filter
local notation "K₂" => ℂ_[2]
local notation "D" => ℤ → K₂

def linear (a b x:D) := a*x+b*(step 1 x)
theorem slope {a b:D} (ha:a∈coeffs) (hb:b∈coeffs) {x y:D} {r:ℝ}
    (h:Near r x y) : Near r (linear a b x) (linear a b y) := by
  intro i
  change ‖a i*x i+b i*x (i+1)-(a i*y i+b i*y (i+1))‖≤r
  rw [show a i*x i+b i*x (i+1)-(a i*y i+b i*y (i+1)) =
    a i*(x i-y i)+b i*(x (i+1)-y (i+1)) by ring]
  exact add_norm_le
    (by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (bound ha i)).trans (h i))
    (by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) (bound hb i)).trans (h _))

theorem thin {x:D} (h:x∈coeffs) (n:ℕ) (i:ℤ) : ‖((2:D)^n*x) i‖≤(1/2:ℝ)^n := by
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.ofNat_apply,norm_mul,norm_pow,two_norm]
  exact mul_le_of_le_one_right (by positivity) (bound h i)

theorem solve {a b z:D} (ha:a∈coeffs) (hb:b∈coeffs) (hz:z∈coeffs)
    (P:D→D→Prop)
    (digit:∀ r:D,r∈coeffs → ∃ y:D, y∈coeffs ∧ Near (1/2) (linear a b y) r ∧ P r y) :
    ∃ x:D, x∈coeffs ∧ linear a b x=z ∧ ∃ y:D, Near (1/2) x y ∧ P z y := by
  have next : ∀ r:coeffs, ∃ y t:coeffs, P r.val y.val ∧
      r.val=linear a b y.val+2*t.val := by
    intro r
    obtain ⟨y,hy,he,hP⟩ := digit _ r.property
    have hl : linear a b y∈coeffs :=
      coeffs.add_mem (coeffs.mul_mem ha hy) (coeffs.mul_mem hb (shift _ hy))
    have hf := halve (coeffs.sub_mem r.property hl) he.symm
    exact ⟨⟨_,hy⟩,⟨_,hf⟩,hP,by change r.val = linear a b y + 2*half (r.val-linear a b y);rw [two_half];abel⟩
  choose bits carry hbits hcarry using next
  let u := fun n:ℕ=>carry^[n] (⟨z,hz⟩:coeffs)
  let Y := fun n:ℕ=>(bits (u n)).val
  let X := fun n:ℕ=>∑ j∈Finset.range n,(2:D)^j*Y j
  have hy (n:ℕ) : Y n∈coeffs := (bits (u n)).property
  have hx (n:ℕ) : X n∈coeffs := coeffs.sum_mem (fun j _=>
    coeffs.mul_mem (coeffs.pow_mem (ofNat_mem coeffs 2) _) (hy j))
  have stepX (n:ℕ) : X (n+1)=X n+2^n*Y n := Finset.sum_range_succ _ n
  have hf (n:ℕ) : Near ((1/2:ℝ)^(n+0)) (X (n+1)) (X n) := by
    intro i
    rw [stepX,Pi.add_apply,add_sub_cancel_left]
    exact thin (hy n) n i
  obtain ⟨x,hx',_,he⟩ := closed hf hx
  refine ⟨x,hx',?_,Y 0,?_,hbits (u 0)⟩
  · have tel (n:ℕ) : z=linear a b (X n)+2^n*(u n).val := by
      induction n with
      | zero => simp [X,u,linear]
      | succ n ih =>
        have hcn : (u n).val=linear a b (Y n)+2*(u (n+1)).val := by
          simpa only [Y,u,Function.iterate_succ_apply'] using hcarry (u n)
        rw [stepX,ih,hcn,pow_succ]
        simp only [linear,map_add,map_mul,map_pow,map_ofNat]
        ring
    ext i
    by_contra h
    have hh : 0<‖linear a b x i-z i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hh (by norm_num : (1:ℝ)/2<1)
    have ht : Near ((1/2:ℝ)^n) z (linear a b (X n)) := by
      intro j
      rw [tel n,Pi.add_apply,add_sub_cancel_left]
      exact thin (u n).property n j
    exact hn.not_ge ((slope ha hb (he n)).trans ht.symm i)
  simpa only [X,Finset.range_one,Finset.sum_singleton,pow_zero,one_mul,pow_one,Nat.add_zero]
    using he 1

theorem lang {a b:D} (ha:a∈coeffs) (hb:b∈coeffs) (hu:∀i,‖a i‖=1) :
    ∃ x:D, x∈coeffs ∧ step 1 x = a*x + b ∧ (b=0→‖x 0‖=1) := by
  let P := fun z y:D=>z=0→Same (y 0) (a 0)
  have hd (r:D) (hr:r∈coeffs) : ∃ y:D,y∈coeffs ∧ Near (1/2) (linear (-a) 1 y) r ∧ P r y := by
    obtain ⟨y,hy,ht,hp⟩ := digit ha hr hu
    refine ⟨y,hy,?_,hp⟩
    intro i
    rw [linear,one_mul,neg_mul,Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
    have h' := ht i
    rw [Pi.add_apply,Pi.mul_apply] at h'
    rw [show -(a i*y i)+step 1 y i-r i=step 1 y i-(a i*y i+r i) by ring]
    exact h'
  obtain ⟨x,hx,he,y,hy,hp⟩ := solve (coeffs.neg_mem ha) coeffs.one_mem hb P hd
  refine ⟨x,hx,?_,?_⟩
  · rw [linear,one_mul,neg_mul] at he
    rw [←he];abel
  intro h
  have h₀ := (Same.trans (hy 0) (hp h) : ‖x 0-a 0‖≤1/2)
  have h₁ : ‖x 0-a 0‖<‖a 0‖ := h₀.trans_lt (by rw [hu];norm_num)
  have h₂ := norm_add_eq_max_of_norm_ne_norm h₁.ne
  rwa [sub_add_cancel,max_eq_right h₁.le,hu] at h₂

theorem inhomogeneous {a b z:D} (ha:a∈coeffs) (hb:b∈coeffs)
    (hu:∀i,‖a i‖=1) (hv:∀i,‖b i‖≤1/2) (hz:z∈coeffs) :
    ∃ x:D, x∈coeffs ∧ linear a b x=z := by
  have hd (r:D) (hr:r∈coeffs) :
      ∃ y:D,y∈coeffs ∧ Near (1/2) (linear a b y) r ∧ True := by
    have hy := coeffs.mul_mem (inverse ha hu) hr
    refine ⟨_,hy,?_,trivial⟩
    intro i
    have hn : a i≠0 := norm_ne_zero_iff.mp (by rw [hu];norm_num)
    change ‖a i*((a i)⁻¹*r i)+b i*(a⁻¹*r) (i+1)-r i‖≤1/2
    rw [mul_inv_cancel_left₀ hn,add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (bound hy _)).trans (hv i)
  obtain ⟨x,hx,he,_⟩ := solve ha hb hz (fun _ _=>True) hd
  exact ⟨x,hx,he⟩

end DotsCurve.Center.Receiver.CM.Tate.Wire
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.all_norm
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.lang
#print axioms DotsCurve.Center.Receiver.CM.Tate.Wire.inhomogeneous
